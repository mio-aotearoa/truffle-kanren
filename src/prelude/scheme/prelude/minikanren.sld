(define-library (minikanren)
  (import (scheme base)
          (only (r7rs %primitives)
                %mk-var %mk-var? %mk-walk %mk-deep-walk %mk-unify %mk-reify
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
    ;; A stream is '(), or a pair (state . thunk) whose thunk makes the rest of the stream.
    (define (s-null? s) (null? s))
    (define (s-car s) (car s))
    (define (s-cdr s) ((cdr s)))
    (define (s-cons x thunk) (cons x thunk))

    ;; Interleaves two streams: one answer from s1, then one from (s2-thunk), and so on, so an
    ;; infinite branch cannot starve its sibling.
    (define (s-interleave s1 s2-thunk)
      (if (s-null? s1)
          (s2-thunk)
          (s-cons (s-car s1)
                  (lambda () (s-interleave (s2-thunk) (lambda () (s-cdr s1)))))))

    ;; Fair n-ary interleaving (concurrentKanren's disj_conc, cooperatively): a round-robin
    ;; queue of branches, each branch forced only when its turn comes, so recursive goals stay
    ;; lazy and every branch gets one answer per round.
    ;; A two-list queue avoids copying every waiting branch on each round.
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
                   (stream (if (and (pair? item) (eq? (car item) 'pending))
                               ((cdr item)) item)))
              (if (s-null? stream)
                  (step rest)
                  (s-cons (s-car stream)
                          (lambda ()
                            (step (queue-push rest
                                              (cons 'pending (cdr stream)))))))))))

    (define (s-take n s)
      (if (or (and n (= n 0)) (s-null? s))
          '()
          (let ((head (s-car s)))
            (if (and n (= n 1))
                (list head)
                (cons head (s-take (and n (- n 1)) (s-cdr s)))))))

    ;; Public view of the core operations.
    (define (var? x) (%mk-var? x))
    (define (walk u s) (%mk-walk u s))

    ;; Set objects unify extensionally; other terms use the engine primitive.
    (define (unify u v s)
      (let ((wu (walk u s)) (wv (walk v s)))
        (cond
          ((and (set-object? wu) (set-object? wv))
           (if (set=? (minikanren-deep-walk wu s) (minikanren-deep-walk wv s)) s #f))
          ((and (set-object? wu) (not (var? wv))) #f)
          ((and (set-object? wv) (not (var? wu))) #f)
          (else (%mk-unify u v s)))))

    ;; Reified sets are canonical: flattened, deduplicated, one proper vector form.
    (define (reify u s)
      (canonicalize-sets (%mk-reify u s)))

    (define (succeed s) (s-cons s (lambda () '())))

    ;; Run any suspended goals woken by the latest unification, chaining as woken goals
    ;; unify additional variables.
    (define (wake-suspended s)
      (let ((popped (%mk-pop-woken s)))
        (if popped
            ((conj-all (car popped)) (cdr popped))
            (succeed s))))

    ;; On-demand laziness (Walrus '25 / Goals as Constraints '23): suspend goal until any
    ;; currently unbound variable reachable from watched-terms becomes bound. If all watched
    ;; terms are already ground, run goal immediately.
    (define (delay-goal watched-terms goal)
      (lambda (s)
        (let ((suspended (%mk-suspend watched-terms goal s)))
          (if suspended
              (succeed suspended)
              (goal s)))))

    ;; Goals are procedures over search states. Custom goals can inspect and extend a state
    ;; through walk and unify.
    (define (== u v)
      (lambda (s)
        (let ((s (unify u v s)))
          (if s (wake-suspended s) '()))))

    ;; Tree disequality. The solver rejects circular terms and set objects, including
    ;; those reached by walking a variable in a pending constraint.
    ;; (run* (x y) (=/= (cons x y) '(1 . 2))) => ((_.0 _.1 (=/= ((_.0 1) (_.1 2)))))
    ;; Each residual group lists bindings that cannot all hold together.
    (define (=/= u v)
      (lambda (s)
        (let ((s (%mk-disequal u v s)))
          (if s (succeed s) '()))))

    (define (disj g1 g2)
      (lambda (s) (s-interleave (g1 s) (lambda () (g2 s)))))

    (define (disj-list gs)
      (lambda (s)
        (s-interleave-thunks
         (map (lambda (g) (cons 'pending (lambda () (g s)))) gs))))

    (define-syntax disj-conc
      (syntax-rules ()
        ((disj-conc g ...)
         (disj-list (list g ...)))))

    (define (bind s g)
      (if (s-null? s)
          '()
          (s-interleave (g (s-car s))
                        (lambda () (bind (s-cdr s) g)))))

    (define (conj g1 g2)
      (lambda (s) (bind (g1 s) g2)))

    ;; Short-circuit conjunction (concurrentKanren's conj_sce): if g2 has no answer from s at
    ;; all, fail before running g1, so a diverging g1 cannot hide a failing g2. Deep answers of
    ;; g2 are not checked; its first answer is enough to know the conjunction may succeed.
    (define (conj-sce g1 g2)
      (lambda (s)
        (if (s-null? (g2 s))
            '()
            (bind (g1 s) g2))))

    (define (conj-all gs)
      (if (null? gs)
          succeed
          (if (null? (cdr gs))
              (car gs)
              (conj (car gs) (conj-all (cdr gs))))))

    (define (call/fresh f)
      (lambda (s) ((f (%mk-var)) s)))

    (define-syntax fresh
      (syntax-rules ()
        ((fresh () g ...)
         (conj-all (list g ...)))
        ((fresh (x . xs) g ...)
         (call/fresh (lambda (x) (fresh xs g ...))))))

    (define-syntax conde
      (syntax-rules ()
        ((conde)
         (lambda (s) '()))
        ((conde (g ...))
         (lambda (s) ((conj-all (list g ...)) s)))
        ((conde (g ...) more ...)
         (disj-conc (lambda (s) ((conj-all (list g ...)) s))
                    (lambda (s) ((conde more ...) s))))))

    ;; Observational deduplication and bottom-up memoization (Kudasov '26, arXiv:2607.25373).
    (define (s-prune key-fn stream)
      (let loop ((s stream) (seen '()))
        (if (s-null? s)
            '()
            (let* ((st (s-car s))
                   (k (key-fn st)))
              (if (member k seen)
                  (loop (s-cdr s) seen)
                  (s-cons st (lambda () (loop (s-cdr s) (cons k seen)))))))))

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
                           (raw ((apply body-fn vars) '()))
                           (pruned (s-prune (lambda (st) (key-fn (reify vars st))) raw)))
                      (letrec ((wrap
                                (lambda (stream)
                                  (if (s-null? stream)
                                      '()
                                      (let ((node (cons (reify vars (s-car stream)) #f))
                                            (tail-thunk (cdr stream)))
                                        (set-cdr! node (lambda ()
                                                         (let ((next (wrap (tail-thunk))))
                                                           (set-cdr! node next)
                                                           next)))
                                        node)))))
                        (let ((first (wrap pruned)))
                          (set! cache first)
                          first)))))))
        (define (replay-node node args)
          (lambda (s)
            (let ((entry (if (procedure? node) (node) node)))
              (if (null? entry)
                  '()
                  (let ((next-stream (lambda () ((replay-node (cdr entry) args) s))))
                    (s-interleave ((== args (instantiate-template (car entry))) s)
                                  next-stream))))))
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
              (conj-all (list g ...))))))))

    (define (answers n vars goal)
      (map (lambda (s)
             (let ((residuals (%mk-disequality-residuals vars s)))
               (if (null? residuals)
                   (map (lambda (v) (reify v s)) vars)
                   ;; Reify the answers and their constraints under the same variable names.
                   (reify (append vars (list (cons '=/= residuals))) s))))
           (s-take n (bind (goal '()) wake-suspended))))

    (define (check-count who n)
      (if (not (or (not n) (and (exact-integer? n) (>= n 0))))
          (error who "not a non-negative exact integer" n)))

    (define-syntax run
      (syntax-rules ()
        ((run n (v ...) g ...)
         (let ((v (%mk-var)) ...)
           (begin
             (check-count 'run n)
             (answers n (list v ...) (conj-all (list g ...))))))))

    (define-syntax run*
      (syntax-rules ()
        ((run* (v ...) g ...)
         (let ((v (%mk-var)) ...)
           (answers #f (list v ...) (conj-all (list g ...)))))))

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

    ;; Canonical form used by reify: rebuild every set object through set->list.
    (define (canonicalize-sets v)
      (cond
        ((pair? v) (cons (canonicalize-sets (car v)) (canonicalize-sets (cdr v))))
        ((vector? v)
         (if (set-object? v)
             (make-set-list (map canonicalize-sets (set->list v)))
             (list->vector (map canonicalize-sets (vector->list v)))))
        (else v)))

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
                      (else '()))))))
        check))

    ;; Type constraint: suspends while x is an unbound variable and enforces set? once bound.
    (define (seto x)
      (letrec ((check
                (lambda (s)
                  (let ((v (walk x s)))
                    (cond
                      ((set-object? v) (succeed s))
                      ((var? v) ((delay-goal (list v) check) s))
                      (else '()))))))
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
                      (else '()))))))
        check))

    (define (!ino el st)
      (letrec ((check
                (lambda (s)
                  (let ((v (minikanren-deep-walk st s)) (e (minikanren-deep-walk el s)))
                    (cond
                      ((and (not (var? v)) (not (set-object? v))) '())
                      ((or (var? v) (var? e))
                       ((delay-goal (list v e) check) s))
                      ((not (set-member? e v))
                       (succeed s))
                      (else '()))))))
        check))

    (define (disjo a b)
      (letrec ((check
                (lambda (s)
                  (let ((va (minikanren-deep-walk a s)) (vb (minikanren-deep-walk b s)))
                    (cond
                      ((or (and (not (var? va)) (not (set-object? va)))
                           (and (not (var? vb)) (not (set-object? vb))))
                       '())
                      ((or (var? va) (var? vb))
                       ((delay-goal (list va vb) check) s))
                      ((let loop ((xs (set->list va)))
                         (or (null? xs)
                             (and (not (set-member? (car xs) vb)) (loop (cdr xs)))))
                       (succeed s))
                      (else '()))))))
        check))

    (define (!disjo a b)
      (letrec ((check
                (lambda (s)
                  (let ((va (minikanren-deep-walk a s)) (vb (minikanren-deep-walk b s)))
                    (cond
                      ((or (and (not (var? va)) (not (set-object? va)))
                           (and (not (var? vb)) (not (set-object? vb))))
                       '())
                      ((or (var? va) (var? vb))
                       ((delay-goal (list va vb) check) s))
                      ((let loop ((xs (set->list va)))
                         (and (pair? xs)
                              (or (set-member? (car xs) vb) (loop (cdr xs)))))
                       (succeed s))
                      (else '()))))))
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
                       '())
                      ((and (set-object? va) (set-object? vb) (set-object? vc))
                       (if (set=? (set-union va vb) vc) (succeed s) '()))
                      ((and (set-object? va) (set-object? vb) (var? vc))
                       ((== c (set-union va vb)) s))
                      ((and (set-object? va) (set-object? vc) (var? vb))
                       (if (set-subset? va vc) ((== b (set-difference vc va)) s) '()))
                      ((and (set-object? vb) (set-object? vc) (var? va))
                       (if (set-subset? vb vc) ((== a (set-difference vc vb)) s) '()))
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
                       '())
                      ((or (var? va) (var? vb) (var? vc))
                       ((delay-goal (list va vb vc) check) s))
                      ((not (set=? (set-union va vb) vc))
                       (succeed s))
                      (else '()))))))
        check))

    (define (subseteqo b p)
      (letrec ((check
                (lambda (s)
                  (let ((vb (minikanren-deep-walk b s)) (vp (minikanren-deep-walk p s)))
                    (cond
                      ((or (and (not (var? vb)) (not (set-object? vb)))
                           (and (not (var? vp)) (not (set-object? vp))))
                       '())
                      ((or (var? vb) (var? vp))
                       ((delay-goal (list vb vp) check) s))
                      ((set-subset? vb vp)
                       (succeed s))
                      (else '()))))))
        check))

    (define (subseto b p)
      (letrec ((check
                (lambda (s)
                  (let ((vb (minikanren-deep-walk b s)) (vp (minikanren-deep-walk p s)))
                    (cond
                      ((or (and (not (var? vb)) (not (set-object? vb)))
                           (and (not (var? vp)) (not (set-object? vp))))
                       '())
                      ((or (var? vb) (var? vp))
                       ((delay-goal (list vb vp) check) s))
                      ((and (set-subset? vb vp) (not (set=? vb vp)))
                       (succeed s))
                      (else '()))))))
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
                       '())
                      ((and (set-object? vl) (set-object? vo) (set-object? vw))
                       (if (set=? (set-difference vl vo) vw) (succeed s) '()))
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
