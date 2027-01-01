(define-library (minikanren)
  (import (scheme base)
          (only (r7rs %primitives)
                %mk-var %mk-var? %mk-walk %mk-unify %mk-reify))
  (export run run* fresh conde == var? walk unify reify)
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
    (define (unify u v s) (%mk-unify u v s))
    (define (reify u s) (%mk-reify u s))

    (define (succeed s) (s-cons s (lambda () '())))

    ;; Goals are procedures over substitutions.
    (define (== u v)
      (lambda (s)
        (let ((s (unify u v s)))
          (if s (succeed s) '()))))

    (define (disj g1 g2)
      (lambda (s) (s-interleave (g1 s) (lambda () (g2 s)))))

    (define (bind s g)
      (if (s-null? s)
          '()
          (s-interleave (g (s-car s))
                        (lambda () (bind (s-cdr s) g)))))

    (define (conj g1 g2)
      (lambda (s) (bind (g1 s) g2)))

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
         (disj (lambda (s) ((conj-all (list g ...)) s))
               (lambda (s) ((conde more ...) s))))))

    (define (answers n vars goal)
      (map (lambda (s)
             (map (lambda (v) (reify v s)) vars))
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
           (answers #f (list v ...) (conj-all (list g ...)))))))))
