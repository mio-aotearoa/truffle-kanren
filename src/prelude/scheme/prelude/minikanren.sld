(define-library (minikanren)
  (import (scheme base)
          (only (r7rs %primitives)
                %mk-var %mk-var? %mk-walk %mk-deep-walk %mk-unify %mk-reify
                %mk-disequal %mk-disequality-residuals %mk-ground-not-equal?))
  (export run run* fresh conde == =/= var? walk unify reify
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

    ;; Goals are procedures over search states. Custom goals can inspect and extend a state
    ;; through walk and unify.
    (define (== u v)
      (lambda (s)
        (let ((s (unify u v s)))
          (if s (succeed s) '()))))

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

    (define (answers n vars goal)
      (map (lambda (s)
             (let ((residuals (%mk-disequality-residuals vars s)))
               (if (null? residuals)
                   (map (lambda (v) (reify v s)) vars)
                   ;; Reify the answers and their constraints under the same variable names.
                   (reify (append vars (list (cons '=/= residuals))) s))))
           (s-take n (goal '()))))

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
      ;; This is the existing ground disequality predicate. cKanren's delayed disequality store
      ;; would retain prohibited substitutions for later propagation; the Java primitive below
      ;; accelerates this ground case while set terms keep their extensional equality here.
      (lambda (s)
        (let ((va (minikanren-deep-walk a s)) (vb (minikanren-deep-walk b s)))
          (if (and (not (var? va)) (not (var? vb))
                   (if (or (set-object? va) (set-object? vb))
                       (not (set-element-equal? va vb))
                       (%mk-ground-not-equal? va vb s)))
              (succeed s)
              '()))))

    ;; Type constraint: a variable is allowed, a set object passes, anything else fails.
    (define (seto x)
      (lambda (s)
        (let ((v (walk x s)))
          (if (or (var? v) (set-object? v)) (succeed s) '()))))

    ;; Membership: disjunction over a finite, ground set's elements.
    (define (ino el st)
      (lambda (s)
        (let ((v (minikanren-deep-walk st s)))
          (if (set-object? v)
              ((disj-list (map (lambda (e) (== el e)) (set->list v))) s)
              '()))))

    (define (!ino el st)
      (lambda (s)
        (let ((v (minikanren-deep-walk st s)) (e (minikanren-deep-walk el s)))
          (if (and (set-object? v) (not (var? e)) (not (set-member? e v)))
              (succeed s)
              '()))))

    (define (disjo a b)
      (lambda (s)
        (let ((va (minikanren-deep-walk a s)) (vb (minikanren-deep-walk b s)))
          (if (and (set-object? va) (set-object? vb)
                   (let loop ((xs (set->list va)))
                     (or (null? xs)
                         (and (not (set-member? (car xs) vb)) (loop (cdr xs))))))
              (succeed s)
              '()))))

    (define (!disjo a b)
      (lambda (s)
        (let ((va (minikanren-deep-walk a s)) (vb (minikanren-deep-walk b s)))
          (if (and (set-object? va) (set-object? vb)
                   (let loop ((xs (set->list va)))
                     (and (pair? xs)
                          (or (set-member? (car xs) vb) (loop (cdr xs))))))
              (succeed s)
              '()))))

    (define (uniono a b c)
      (lambda (s)
        (let ((va (minikanren-deep-walk a s))
              (vb (minikanren-deep-walk b s))
              (vc (minikanren-deep-walk c s)))
          (cond
            ((and (set-object? va) (set-object? vb) (set-object? vc))
             (if (set=? (set-union va vb) vc) (succeed s) '()))
            ((and (set-object? va) (set-object? vb) (var? vc))
             ((== c (set-union va vb)) s))
            ((and (set-object? va) (set-object? vc) (var? vb) (set-subset? va vc))
             ((== b (set-difference vc va)) s))
            ((and (set-object? vb) (set-object? vc) (var? va) (set-subset? vb vc))
             ((== a (set-difference vc vb)) s))
            (else '())))))

    (define (union+o a b c)
      (conj (uniono a b c) (disjo a b)))

    (define (!uniono a b c)
      (lambda (s)
        (let ((va (minikanren-deep-walk a s))
              (vb (minikanren-deep-walk b s))
              (vc (minikanren-deep-walk c s)))
          (if (and (set-object? va) (set-object? vb) (set-object? vc)
                   (not (set=? (set-union va vb) vc)))
              (succeed s)
              '()))))

    (define (subseteqo b p)
      (lambda (s)
        (let ((vb (minikanren-deep-walk b s)) (vp (minikanren-deep-walk p s)))
          (if (and (set-object? vb) (set-object? vp) (set-subset? vb vp))
              (succeed s)
              '()))))

    (define (subseto b p)
      (lambda (s)
        (let ((vb (minikanren-deep-walk b s)) (vp (minikanren-deep-walk p s)))
          (if (and (set-object? vb) (set-object? vp)
                   (set-subset? vb vp) (not (set=? vb vp)))
              (succeed s)
              '()))))

    (define (subtracto l o w)
      (lambda (s)
        (let ((vl (minikanren-deep-walk l s))
              (vo (minikanren-deep-walk o s))
              (vw (minikanren-deep-walk w s)))
          (cond
            ((and (set-object? vl) (set-object? vo) (set-object? vw))
             (if (set=? (set-difference vl vo) vw) (succeed s) '()))
            ((and (set-object? vl) (set-object? vo) (var? vw))
             ((== w (set-difference vl vo)) s))
            (else '())))))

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
