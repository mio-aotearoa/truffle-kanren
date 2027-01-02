(define-library (minikanren)
  (import (scheme base)
          (only (r7rs %primitives)
                %mk-var %mk-scope %mk-var? %mk-walk %mk-deep-walk %mk-unify %mk-reify
                %mk-disequal %mk-disequality-residuals %mk-ground-not-equal?
                %mk-suspend %mk-pop-woken))
  (export run run* fresh conde == =/= var? walk unify reify
          delay-goal prune defrel/bank
          disj disj-conc disj-list conj conj-sce
          set? set empty-set set->list set-union set-intersection set-difference
          set-member? set-size set-empty? set-subset? set=?
          seto ino !ino disjo !disjo uniono union+o !uniono subseteqo subseto subtracto
          listo freeo lookupo)
  (begin
    ;; Search stream representation (faster-minikanren style, compatible with custom user goals):
    ;;   #f or '()               => empty stream (failure)
    ;;   (procedure? s)          => immature (suspended) thunk (lambda () stream)
    ;;   (pair? s)               => mature stream (state . rest-stream)
    ;;   otherwise (KanrenState) => singleton mature stream (zero cons allocation)
    (define (s-pull s)
      (if (procedure? s) (s-pull (s)) s))

    (define (s-null? s)
      (let ((s (s-pull s)))
        (or (not s) (null? s))))

    ;; Lazy mplus: f2 is a zero-argument thunk so unused conde branches are never evaluated.
    (define (mplus s1 f2)
      (cond
        ((or (not s1) (null? s1)) (f2))
        ((procedure? s1) (lambda () (mplus (f2) s1)))
        ((pair? s1)
         (let ((tail (cdr s1)))
           (if (or (not tail) (null? tail))
               (cons (car s1) f2)
               (cons (car s1)
                     (lambda ()
                       (mplus (f2) (if (procedure? tail) tail (lambda () tail))))))))
        (else
         (cons s1 f2))))

    (define (bind s g)
      (cond
        ((or (not s) (null? s)) #f)
        ((procedure? s) (lambda () (bind (s) g)))
        ((pair? s)
         (let ((tail (cdr s)))
           (if (or (not tail) (null? tail))
               (g (car s))
               (mplus (g (car s)) (lambda () (bind tail g))))))
        (else
         (g s))))

    ;; Fair n-ary interleaving (concurrentKanren's disj_conc, cooperatively): a round-robin
    ;; queue of branches, each branch forced only when its turn comes, so recursive goals stay
    ;; lazy and every branch gets one answer per round.
    (define (queue-empty) (cons '() '()))
    (define (queue-normalize q)
      (if (null? (car q)) (cons (reverse (cdr q)) '()) q))
    (define (queue-push q item) (cons (car q) (cons item (cdr q))))
    (define (queue-pop q)
      (let ((q (queue-normalize q)))
        (cons (car (car q)) (cons (cdr (car q)) (cdr q)))))

    (define (s-interleave-thunks branches)
      (let step ((queue (let loop ((xs branches) (q (queue-empty)))
                          (if (null? xs) q
                              (loop (cdr xs) (queue-push q (car xs)))))))
        (if (and (null? (car queue)) (null? (cdr queue)))
            '()
            (let* ((item+rest (queue-pop queue))
                   (item (car item+rest))
                   (rest (cdr item+rest))
                   (stream (s-pull (if (and (pair? item) (eq? (car item) 'pending))
                                       ((cdr item))
                                       item))))
              (cond
                ((or (not stream) (null? stream)) (step rest))
                ((pair? stream)
                 (let ((tail (cdr stream)))
                   (cons (car stream)
                         (lambda ()
                           (if (or (not tail) (null? tail))
                               (step rest)
                               (step (queue-push rest
                                                 (cons 'pending (lambda () tail)))))))))
                (else
                 (cons stream (lambda () (step rest)))))))))

    (define (s-take n s)
      (if (and n (= n 0))
          '()
          (let ((s (s-pull s)))
            (cond
              ((or (not s) (null? s)) '())
              ((pair? s)
               (let ((popped (%mk-pop-woken (car s))))
                 (if popped
                     (s-take n (mplus ((conj-all (car popped)) (cdr popped))
                                      (lambda () (cdr s))))
                     (if (and n (= n 1))
                         (list (car s))
                         (cons (car s) (s-take (and n (- n 1)) (cdr s)))))))
              (else
               (let ((popped (%mk-pop-woken s)))
                 (if popped
                     (s-take n ((conj-all (car popped)) (cdr popped)))
                     (list s))))))))

    ;; Public view of the core operations.
    (define (var? x) (%mk-var? x))
    (define (walk u s) (%mk-walk u s))
    ;; Public unify bumps scope so manual multi-branch callers stay purely persistent.
    (define (unify u v s) (%mk-unify u v (%mk-scope s)))
    ;; Set canonicalization happens inline inside %mk-reify when a set vector is present.
    (define (reify u s) (%mk-reify u s))

    (define (succeed s) (if (null? s) (cons s '()) s))

    ;; Per-context GlobalCell flag (guarded by a single Truffle Assumption): stays #f until
    ;; delay-goal actually suspends a goal, so GraalVM constant-folds all %mk-pop-woken checks
    ;; away in pure miniKanren programs.
    (define %mk-any-suspended #f)

    ;; On-demand laziness (Walrus '25 / Goals as Constraints '23): suspend goal until any
    ;; currently unbound variable reachable from watched-terms becomes bound. If all watched
    ;; terms are already ground, run goal immediately.
    (define (delay-goal watched-terms goal)
      (lambda (s)
        (let ((suspended (%mk-suspend watched-terms goal s)))
          (if suspended
              (begin
                (unless %mk-any-suspended (set! %mk-any-suspended #t))
                suspended)
              (goal s)))))

    ;; Goals are procedures over search states. Custom goals can inspect and extend a state
    ;; through walk and unify.
    (define (== u v)
      (lambda (s)
        (let ((s1 (%mk-unify u v s)))
          (if s1
              (if %mk-any-suspended
                  (let ((popped (%mk-pop-woken s1)))
                    (if popped
                        ((conj-all (car popped)) (cdr popped))
                        s1))
                  s1)
              #f))))

    ;; Tree disequality. The solver rejects circular terms and set objects, including
    ;; those reached by walking a variable in a pending constraint.
    ;; (run* (x y) (=/= (cons x y) '(1 . 2))) => ((_.0 _.1 (=/= ((_.0 1) (_.1 2)))))
    ;; Each residual group lists bindings that cannot all hold together.
    (define (=/= u v)
      (lambda (s) (%mk-disequal u v s)))

    (define (disj g1 g2)
      (lambda (s)
        (let ((s (%mk-scope s)))
          (mplus (g1 s) (lambda () (g2 s))))))

    (define (disj-list gs)
      (lambda (s)
        (let ((s (%mk-scope s)))
          (s-interleave-thunks
           (map (lambda (g) (cons 'pending (lambda () (g s)))) gs)))))

    (define-syntax disj-conc
      (syntax-rules ()
        ((disj-conc g ...)
         (disj-list (list g ...)))))

    (define (conj g1 g2)
      (lambda (s) (bind (g1 s) g2)))

    ;; Short-circuit conjunction (concurrentKanren's conj_sce): if g2 has no answer from s at
    ;; all, fail before running g1, so a diverging g1 cannot hide a failing g2. Deep answers of
    ;; g2 are not checked; its first answer is enough to know the conjunction may succeed.
    (define (conj-sce g1 g2)
      (lambda (s)
        (let ((s (%mk-scope s)))
          (if (s-null? (g2 s))
              #f
              (bind (g1 s) g2)))))

    (define (conj-all gs)
      (if (null? gs)
          succeed
          (if (null? (cdr gs))
              (car gs)
              (conj (car gs) (conj-all (cdr gs))))))

    ;; State-threading goal compiler for fresh and conde (strictly O(N) linear macro expansion
    ;; with monomorphic DirectCallNode call sites for GraalVM Truffle inlining): avoids closure
    ;; allocation, singleton cons allocation, and eager evaluation of later goals when == or =/=
    ;; fails, waking any suspended goals at the end of each == / =/= run.
    (define (wake-only s)
      (if %mk-any-suspended
          (let ((popped (%mk-pop-woken s)))
            (if popped
                ((conj-all (car popped)) (cdr popped))
                s))
          s))

    (define-syntax run-goals
      (syntax-rules (== =/= fresh)
        ((run-goals s) (wake-only s))
        ((run-goals s (== u v))
         (let ((s1 (%mk-unify u v s)))
           (if s1 (if %mk-any-suspended (wake-only s1) s1) #f)))
        ((run-goals s (== u v) g2 g3 ...)
         (let ((s1 (%mk-unify u v s)))
           (if s1 (run-goals s1 g2 g3 ...) #f)))
        ((run-goals s (=/= u v))
         (let ((s1 (%mk-disequal u v s)))
           (if s1 (if %mk-any-suspended (wake-only s1) s1) #f)))
        ((run-goals s (=/= u v) g2 g3 ...)
         (let ((s1 (%mk-disequal u v s)))
           (if s1 (run-goals s1 g2 g3 ...) #f)))
        ((run-goals s (fresh (x ...) g1 g2 ...))
         (let ((x (%mk-var s)) ...)
           (run-goals s g1 g2 ...)))
        ((run-goals s g)
         (let ((goal g))
           (if %mk-any-suspended
               (let ((popped (%mk-pop-woken s)))
                 (if popped
                     (bind ((conj-all (car popped)) (cdr popped)) goal)
                     (goal s)))
               (goal s))))
        ((run-goals s g1 g2 g3 ...)
         (let ((goal g1))
           (let ((st (if %mk-any-suspended
                         (let ((popped (%mk-pop-woken s)))
                           (if popped
                               (bind ((conj-all (car popped)) (cdr popped)) goal)
                               (goal s)))
                         (goal s))))
             (if (or (not st) (null? st))
                 #f
                 (let ((k (lambda (s1) (run-goals s1 g2 g3 ...))))
                   (cond
                     ((procedure? st) (lambda () (bind (st) k)))
                     ((pair? st)
                      (let ((tail (cdr st)))
                        (if (or (not tail) (null? tail))
                            (k (car st))
                            (mplus (k (car st)) (lambda () (bind tail k))))))
                     (else (k st))))))))))

    ;; Linear-expansion lazy mplus* with monomorphic (f2) call site so GraalVM inlines and
    ;; escape-analyzes failing branches (zero closure allocation on #f) while staying lazy on hits.
    (define-syntax mplus*
      (syntax-rules ()
        ((mplus* e) e)
        ((mplus* e1 e2 ...)
         (let ((s1 e1)
               (f2 (lambda () (mplus* e2 ...))))
           (cond
             ((or (not s1) (null? s1)) (f2))
             ((procedure? s1) (lambda () (mplus (f2) s1)))
             ((pair? s1)
              (let ((tail (cdr s1)))
                (if (or (not tail) (null? tail))
                    (cons (car s1) f2)
                    (cons (car s1)
                          (lambda ()
                            (mplus (f2) (if (procedure? tail) tail (lambda () tail))))))))
             (else (cons s1 f2)))))))

    (define-syntax fresh
      (syntax-rules ()
        ((fresh () g) g)
        ((fresh () g1 g2 ...)
         (lambda (s) (run-goals s g1 g2 ...)))
        ((fresh (x ...) g1 g2 ...)
         (lambda (s)
           (let ((x (%mk-var s)) ...)
             (run-goals s g1 g2 ...))))))

    (define-syntax conde
      (syntax-rules ()
        ((conde)
         (lambda (s) #f))
        ((conde (g1 g2 ...))
         (lambda (s) (lambda () (run-goals s g1 g2 ...))))
        ((conde (g1 g2 ...) (h1 h2 ...) ...)
         (lambda (s)
           (lambda ()
             (let ((s (%mk-scope s)))
               (mplus* (run-goals s g1 g2 ...)
                       (run-goals s h1 h2 ...) ...)))))))

    ;; Observational deduplication and bottom-up memoization (Kudasov '26, arXiv:2607.25373).
    (define (s-prune key-fn stream)
      (let loop ((s stream) (seen '()))
        (let ((s (s-pull s)))
          (cond
            ((or (not s) (null? s)) '())
            ((pair? s)
             (let* ((st (car s))
                    (k (key-fn st)))
               (if (member k seen)
                   (loop (cdr s) seen)
                   (cons st (lambda () (loop (cdr s) (cons k seen)))))))
            (else
             (let ((k (key-fn s)))
               (if (member k seen) '() s)))))))

    (define (prune key-fn goal)
      (lambda (s)
        (s-prune key-fn (goal s))))

    (define (reified-var-symbol? x)
      (and (symbol? x)
           (let ((s (symbol->string x)))
             (and (>= (string-length s) 3)
                  (char=? (string-ref s 0) #\_)
                  (char=? (string-ref s 1) #\.)
                  (let loop ((i 2))
                    (or (= i (string-length s))
                        (and (char>=? (string-ref s i) #\0)
                             (char<=? (string-ref s i) #\9)
                             (loop (+ i 1)))))))))

    (define (instantiate-template term)
      (let ((vars '()))
        (let walk-term ((t term))
          (cond
            ((reified-var-symbol? t)
             (let ((hit (assq t vars)))
               (if hit
                   (cdr hit)
                   (let ((v (%mk-var)))
                     (set! vars (cons (cons t v) vars))
                     v))))
            ((pair? t) (cons (walk-term (car t)) (walk-term (cdr t))))
            ((vector? t) (list->vector (map walk-term (vector->list t))))
            (else t)))))

    ;; Lazily memoizes a relation's canonical, key-pruned answer stream and replays it
    ;; at every call site by unifying fresh instances of each cached tuple.
    (define (make-banked-relation arity key-fn body-fn)
      (let ((cache #f))
        (define (ensure-cache!)
          (unless cache
            ;; Install the lazy entry thunk before invoking body-fn so recursive relations can
            ;; reference the bank without re-entering initialization.
            (set! cache
                  (lambda ()
                    (let* ((vars (let loop ((n arity) (acc '()))
                                   (if (= n 0) acc (loop (- n 1) (cons (%mk-var) acc)))))
                           (raw ((apply body-fn vars) (%mk-scope '())))
                           (pruned (s-prune (lambda (st) (key-fn (reify vars st))) raw)))
                      (letrec ((wrap
                                (lambda (stream)
                                  (let ((stream (s-pull stream)))
                                    (cond
                                      ((or (not stream) (null? stream)) '())
                                      ((pair? stream)
                                       (let ((node (cons (reify vars (car stream)) #f))
                                             (tail (cdr stream)))
                                         (set-cdr! node (lambda ()
                                                          (let ((next (wrap tail)))
                                                            (set-cdr! node next)
                                                            next)))
                                         node))
                                      (else
                                       (cons (reify vars stream) '())))))))
                        (let ((first (wrap pruned)))
                          (set! cache first)
                          first)))))))
        (define (replay-node node args)
          (lambda (s)
            (let ((entry (if (procedure? node) (node) node)))
              (if (null? entry)
                  #f
                  (let ((s (%mk-scope s)))
                    (mplus ((== args (instantiate-template (car entry))) s)
                           (lambda () ((replay-node (cdr entry) args) s))))))))
        (lambda args
          (ensure-cache!)
          (replay-node cache args))))

    (define-syntax defrel/bank
      (syntax-rules ()
        ((defrel/bank (name arg ...) key-fn g ...)
         (define name
           (make-banked-relation
            (length '(arg ...))
            key-fn
            (lambda (arg ...)
              (fresh () g ...)))))))

    ;; Fused tail-recursive stream consumption + reification (constant stack, zero intermediate
    ;; state list, fast 1-var and 2-var paths).
    (define (answers n vars goal)
      (let* ((single (and (pair? vars) (null? (cdr vars))))
             (pair2 (and (not single) (pair? vars) (pair? (cdr vars)) (null? (cddr vars))))
             (v0 (and (pair? vars) (car vars)))
             (v1 (and pair2 (cadr vars))))
        (define (reify-answer s)
          (let ((residuals (%mk-disequality-residuals vars s)))
            (if (null? residuals)
                (cond
                  (single (list (%mk-reify v0 s)))
                  (pair2 (list (%mk-reify v0 s) (%mk-reify v1 s)))
                  (else (map (lambda (v) (%mk-reify v s)) vars)))
                ;; Reify the answers and their constraints under the same variable names.
                (%mk-reify (append vars (list (cons '=/= residuals))) s))))
        (let loop ((rem n) (stream (goal (%mk-scope '()))) (acc '()))
          (if (and rem (= rem 0))
              (reverse acc)
              (let ((s (s-pull stream)))
                (cond
                  ((or (not s) (null? s)) (reverse acc))
                  ((pair? s)
                   (let ((popped (and %mk-any-suspended (%mk-pop-woken (car s)))))
                     (if popped
                         (loop rem
                               (mplus ((conj-all (car popped)) (cdr popped))
                                      (lambda () (cdr s)))
                               acc)
                         (let ((next-acc (cons (reify-answer (car s)) acc)))
                           (if (and rem (= rem 1))
                               (reverse next-acc)
                               (loop (and rem (- rem 1)) (cdr s) next-acc))))))
                  (else
                   (let ((popped (and %mk-any-suspended (%mk-pop-woken s))))
                     (if popped
                         (loop rem ((conj-all (car popped)) (cdr popped)) acc)
                         (reverse (cons (reify-answer s) acc)))))))))))

    (define (check-count who n)
      (if (not (or (not n) (and (exact-integer? n) (>= n 0))))
          (error who "not a non-negative exact integer" n)))

    (define-syntax run
      (syntax-rules ()
        ((run n (v ...) g1 g2 ...)
         (let ((v (%mk-var)) ...)
           (begin
             (check-count 'run n)
             (answers n (list v ...) (fresh () g1 g2 ...)))))
        ((run n (v ...))
         (let ((v (%mk-var)) ...)
           (begin
             (check-count 'run n)
             (answers n (list v ...) succeed))))))

    (define-syntax run*
      (syntax-rules ()
        ((run* (v ...) g1 g2 ...)
         (let ((v (%mk-var)) ...)
           (answers #f (list v ...) (fresh () g1 g2 ...))))
        ((run* (v ...))
         (let ((v (%mk-var)) ...)
           (answers #f (list v ...) succeed)))))

    ;; -----------------------------------------------------------------------
    ;; Sets and association lists (set-Kanren's data structures, in R7RS vectors)
    ;; -----------------------------------------------------------------------

    ;; A set is #(set elements) or #(set elements tail), where tail is another set; #(set) is
    ;; the empty set. These are ordinary R7RS vectors; the engine's unification compares set
    ;; objects extensionally (contents, not order or duplicates) and reify canonicalizes them.
    (define (set-object? x)
      (and (vector? x) (>= (vector-length x) 1) (eq? (vector-ref x 0) 'set)))

    (define (set? x) (set-object? x))

    (define (set-raw-elements st)
      (cond
        ((not (vector? st)) '())
        ((= (vector-length st) 1) '())
        (else
         (let ((elems (let ((e (vector-ref st 1))) (if (list? e) e '())))
               (tail (if (>= (vector-length st) 3) (vector-ref st 2) '())))
           (append elems
                   (cond ((set-object? tail) (set-raw-elements tail))
                         ((null? tail) '())
                         (else '())))))))

    (define (set-member? x st)
      (let loop ((xs (set->list st)))
        (cond ((null? xs) #f)
              ((set-element-equal? x (car xs)) #t)
              (else (loop (cdr xs))))))

    (define (set->list st)
      (let loop ((xs (set-raw-elements st)) (acc '()))
        (cond ((null? xs) (reverse acc))
              ((member-set (car xs) acc) (loop (cdr xs) acc))
              (else (loop (cdr xs) (cons (car xs) acc))))))

    (define (member-set x xs)
      (cond ((null? xs) #f)
            ((set-element-equal? x (car xs)) #t)
            (else (member-set x (cdr xs)))))

    (define (set-element-equal? a b)
      (cond
        ((and (set-object? a) (set-object? b))
         (let ((la (set->list a)) (lb (set->list b)))
           (and (= (length la) (length lb))
                (let loop ((xs la))
                  (or (null? xs)
                      (and (member-set (car xs) lb) (loop (cdr xs))))))))
        (else (equal? a b))))

    (define (make-set-list elems)
      (let loop ((xs elems) (acc '()))
        (cond ((null? xs) (vector 'set (reverse acc)))
              ((member-set (car xs) acc) (loop (cdr xs) acc))
              (else (loop (cdr xs) (cons (car xs) acc))))))

    (define (set . args)
      (let loop ((xs args) (acc '()))
        (cond ((null? xs) (make-set-list acc))
              ((set-object? (car xs))
               (loop (cdr xs) (append acc (set->list (car xs)))))
              (else (loop (cdr xs) (append acc (list (car xs))))))))

    (define empty-set (vector 'set '()))

    (define (set-union a b)
      (make-set-list (append (set->list a) (set->list b))))

    (define (set-intersection a b)
      (let loop ((xs (set->list a)) (acc '()))
        (cond ((null? xs) (make-set-list acc))
              ((set-member? (car xs) b) (loop (cdr xs) (cons (car xs) acc)))
              (else (loop (cdr xs) acc)))))

    (define (set-difference a b)
      (let loop ((xs (set->list a)) (acc '()))
        (cond ((null? xs) (make-set-list acc))
              ((set-member? (car xs) b) (loop (cdr xs) acc))
              (else (loop (cdr xs) (cons (car xs) acc))))))

    (define (set-size s) (length (set->list s)))
    (define (set-empty? s) (null? (set->list s)))

    (define (set-subset? a b)
      (let loop ((xs (set->list a)))
        (cond ((null? xs) #t)
              ((set-member? (car xs) b) (loop (cdr xs)))
              (else #f))))

    (define (set=? a b)
      (and (set-object? a) (set-object? b)
           (set-subset? a b) (set-subset? b a)))

    ;; Deep walk for the constraint goals that inspect values.
    (define (minikanren-deep-walk term s)
      (%mk-deep-walk term s))

    (define (goal-not-equal a b)
      ;; Suspends if either term is still an unbound variable; enforces extensional set
      ;; disequality for sets and Java-accelerated ground disequality otherwise.
      (letrec ((check
                (lambda (s)
                  (let ((va (minikanren-deep-walk a s)) (vb (minikanren-deep-walk b s)))
                    (cond
                      ((or (var? va) (var? vb))
                       ((delay-goal (list va vb) check) s))
                      ((if (or (set-object? va) (set-object? vb))
                           (not (set-element-equal? va vb))
                           (%mk-ground-not-equal? va vb s))
                       (succeed s))
                      (else #f))))))
        check))

    ;; Type constraint: suspends while x is an unbound variable and enforces set? once bound.
    (define (seto x)
      (letrec ((check
                (lambda (s)
                  (let ((v (walk x s)))
                    (cond
                      ((set-object? v) (succeed s))
                      ((var? v) ((delay-goal (list v) check) s))
                      (else #f))))))
        check))

    ;; Membership: disjunction over a finite set's elements; suspends if the set is unbound.
    (define (ino el st)
      (letrec ((check
                (lambda (s)
                  (let ((v (minikanren-deep-walk st s)))
                    (cond
                      ((set-object? v)
                       ((disj-list (map (lambda (e) (== el e)) (set->list v))) s))
                      ((var? v) ((delay-goal (list v) check) s))
                      (else #f))))))
        check))

    (define (!ino el st)
      (letrec ((check
                (lambda (s)
                  (let ((v (minikanren-deep-walk st s)) (e (minikanren-deep-walk el s)))
                    (cond
                      ((and (not (var? v)) (not (set-object? v))) #f)
                      ((or (var? v) (var? e))
                       ((delay-goal (list v e) check) s))
                      ((not (set-member? e v))
                       (succeed s))
                      (else #f))))))
        check))

    (define (disjo a b)
      (letrec ((check
                (lambda (s)
                  (let ((va (minikanren-deep-walk a s)) (vb (minikanren-deep-walk b s)))
                    (cond
                      ((or (and (not (var? va)) (not (set-object? va)))
                           (and (not (var? vb)) (not (set-object? vb))))
                       #f)
                      ((or (var? va) (var? vb))
                       ((delay-goal (list va vb) check) s))
                      ((let loop ((xs (set->list va)))
                         (or (null? xs)
                             (and (not (set-member? (car xs) vb)) (loop (cdr xs)))))
                       (succeed s))
                      (else #f))))))
        check))

    (define (!disjo a b)
      (letrec ((check
                (lambda (s)
                  (let ((va (minikanren-deep-walk a s)) (vb (minikanren-deep-walk b s)))
                    (cond
                      ((or (and (not (var? va)) (not (set-object? va)))
                           (and (not (var? vb)) (not (set-object? vb))))
                       #f)
                      ((or (var? va) (var? vb))
                       ((delay-goal (list va vb) check) s))
                      ((let loop ((xs (set->list va)))
                         (and (pair? xs)
                              (or (set-member? (car xs) vb) (loop (cdr xs)))))
                       (succeed s))
                      (else #f))))))
        check))

    (define (uniono a b c)
      (letrec ((check
                (lambda (s)
                  (let ((va (minikanren-deep-walk a s))
                        (vb (minikanren-deep-walk b s))
                        (vc (minikanren-deep-walk c s)))
                    (cond
                      ((or (and (not (var? va)) (not (set-object? va)))
                           (and (not (var? vb)) (not (set-object? vb)))
                           (and (not (var? vc)) (not (set-object? vc))))
                       #f)
                      ((and (set-object? va) (set-object? vb) (set-object? vc))
                       (if (set=? (set-union va vb) vc) (succeed s) #f))
                      ((and (set-object? va) (set-object? vb) (var? vc))
                       ((== c (set-union va vb)) s))
                      ((and (set-object? va) (set-object? vc) (var? vb))
                       (if (set-subset? va vc) ((== b (set-difference vc va)) s) #f))
                      ((and (set-object? vb) (set-object? vc) (var? va))
                       (if (set-subset? vb vc) ((== a (set-difference vc vb)) s) #f))
                      (else ((delay-goal (list va vb vc) check) s)))))))
        check))

    (define (union+o a b c)
      (conj (uniono a b c) (disjo a b)))

    (define (!uniono a b c)
      (letrec ((check
                (lambda (s)
                  (let ((va (minikanren-deep-walk a s))
                        (vb (minikanren-deep-walk b s))
                        (vc (minikanren-deep-walk c s)))
                    (cond
                      ((or (and (not (var? va)) (not (set-object? va)))
                           (and (not (var? vb)) (not (set-object? vb)))
                           (and (not (var? vc)) (not (set-object? vc))))
                       #f)
                      ((or (var? va) (var? vb) (var? vc))
                       ((delay-goal (list va vb vc) check) s))
                      ((not (set=? (set-union va vb) vc))
                       (succeed s))
                      (else #f))))))
        check))

    (define (subseteqo b p)
      (letrec ((check
                (lambda (s)
                  (let ((vb (minikanren-deep-walk b s)) (vp (minikanren-deep-walk p s)))
                    (cond
                      ((or (and (not (var? vb)) (not (set-object? vb)))
                           (and (not (var? vp)) (not (set-object? vp))))
                       #f)
                      ((or (var? vb) (var? vp))
                       ((delay-goal (list vb vp) check) s))
                      ((set-subset? vb vp)
                       (succeed s))
                      (else #f))))))
        check))

    (define (subseto b p)
      (letrec ((check
                (lambda (s)
                  (let ((vb (minikanren-deep-walk b s)) (vp (minikanren-deep-walk p s)))
                    (cond
                      ((or (and (not (var? vb)) (not (set-object? vb)))
                           (and (not (var? vp)) (not (set-object? vp))))
                       #f)
                      ((or (var? vb) (var? vp))
                       ((delay-goal (list vb vp) check) s))
                      ((and (set-subset? vb vp) (not (set=? vb vp)))
                       (succeed s))
                      (else #f))))))
        check))

    (define (subtracto l o w)
      (letrec ((check
                (lambda (s)
                  (let ((vl (minikanren-deep-walk l s))
                        (vo (minikanren-deep-walk o s))
                        (vw (minikanren-deep-walk w s)))
                    (cond
                      ((or (and (not (var? vl)) (not (set-object? vl)))
                           (and (not (var? vo)) (not (set-object? vo)))
                           (and (not (var? vw)) (not (set-object? vw))))
                       #f)
                      ((and (set-object? vl) (set-object? vo) (set-object? vw))
                       (if (set=? (set-difference vl vo) vw) (succeed s) #f))
                      ((and (set-object? vl) (set-object? vo) (var? vw))
                       ((== w (set-difference vl vo)) s))
                      (else ((delay-goal (list vl vo vw) check) s)))))))
        check))

    ;; Association-list constraints (paper's listo, freeo, lookupo).
    (define (listo l)
      (conde
        ((== l '()))
        ((fresh (a d) (== l (cons a d)) (listo d)))))

    (define (lookupo key alist val)
      (fresh (entry rest)
        (== alist (cons entry rest))
        (conde
          ((== entry (cons key val)))
          ((fresh (k0 v0)
             (== entry (cons k0 v0))
             (goal-not-equal k0 key)
             (lookupo key rest val))))))

    (define (freeo key alist)
      (conde
        ((== alist '()))
        ((fresh (entry rest k0 v0)
           (== alist (cons entry rest))
           (== entry (cons k0 v0))
           (goal-not-equal k0 key)
           (freeo key rest)))))))
