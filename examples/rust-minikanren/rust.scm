;; A relational interpreter for a small, deliberately explicit Rust subset.
;;
;; The input is an AST so the relation can run backward without depending on a Rust parser.
;; Supported forms are:
;;   (int N), (bool B), (var NAME), (add A B), (sub A B), (mul A B),
;;   (eq A B), (lt A B), (if C T F), (let NAME RHS BODY),
;;   (block EXPRS), (tuple EXPRS), (index TUPLE INDEX),
;;   (fn PARAMS BODY), (call FN ARGS), (ref EXPR), (deref EXPR),
;;   (match EXPR (pattern BODY) ...), where patterns are (int N), (bool B),
;;   (tuple PATTERNS), or (wildcard).
;;
;; This is an interpreter for expression-level Rust syntax. It models immutable let
;; bindings, references as explicit values, closures, tuples, and match selection. Rust's
;; borrow checker, traits, macros, modules, and unsafe operations are outside this subset.

(import (scheme base)
        (scheme write)
        (minikanren))

(define (rust-lookup name env value)
  (cond
    ((null? env) (lambda (s) '()))
    ((eq? name (caar env)) (== value (cdar env)))
    (else (rust-lookup name (cdr env) value))))

(define (rust-extend name value env)
  (cons (cons name value) env))

(define (rust-eval-list exprs env values)
  (cond
    ((null? exprs) (== values '()))
    (else
     (fresh (value rest)
       (rust-eval (car exprs) env value)
       (rust-eval-list (cdr exprs) env rest)
       (== values (cons value rest))))))

(define (rust-eval-block exprs env value)
  (cond
    ((null? exprs) (== value 'unit))
    ((null? (cdr exprs)) (rust-eval (car exprs) env value))
    (else
     (fresh (ignored)
       (rust-eval (car exprs) env ignored)
       (rust-eval-block (cdr exprs) env value)))))

(define (rust-number-goal op left right result)
  (lambda (s)
    (let ((a (walk left s)) (b (walk right s)))
      (if (and (integer? a) (integer? b))
          (let ((value (case op
                         ((add) (+ a b))
                         ((sub) (- a b))
                         ((mul) (* a b))
                         (else #f))))
            (if (eq? value #f)
                '()
                (let ((s2 (unify result value s)))
                  (if s2 (list s2) '()))))
          '()))))

(define (rust-compare-goal op left right result)
  (lambda (s)
    (let ((a (walk left s)) (b (walk right s)))
      (if (and (integer? a) (integer? b))
          (let ((value (case op
                         ((eq) (= a b))
                         ((lt) (< a b))
                         (else #f))))
            (if (eq? value #f)
                '()
                (let ((s2 (unify result value s)))
                  (if s2 (list s2) '()))))
          '()))))

(define (rust-if-goal condition then else value env)
  (lambda (s)
    (let ((c (walk condition s)))
      (cond
        ((eq? c #t) ((rust-eval then env value) s))
        ((eq? c #f) ((rust-eval else env value) s))
        (else '())))))

(define (rust-match-pattern pattern value)
  (cond
    ((and (pair? pattern) (eq? (car pattern) 'wildcard))
     (lambda (s) (list s)))
    ((and (pair? pattern) (eq? (car pattern) 'int))
     (== value (cadr pattern)))
    ((and (pair? pattern) (eq? (car pattern) 'bool))
     (== value (cadr pattern)))
    ((and (pair? pattern) (eq? (car pattern) 'tuple))
     (fresh (elements)
       (== value (cons 'tuple elements))
       (rust-pattern-list (cdr pattern) elements)))
    (else (lambda (s) '()))))

(define (rust-pattern-list patterns value)
  (cond
    ((null? patterns) (== value '()))
    (else
     (fresh (head tail)
       (== value (cons head tail))
       (rust-match-pattern (car patterns) head)
       (rust-pattern-list (cdr patterns) tail)))))

(define (rust-match-cases value cases result env)
  (if (null? cases)
      (lambda (s) '())
      (let ((pattern (car (car cases)))
            (body (cadr (car cases))))
        (disj (conj (rust-match-pattern pattern value)
                    (rust-eval body env result))
              (rust-match-cases value (cdr cases) result env)))))

(define (rust-apply fn args result)
  (lambda (s)
    (let ((f (walk fn s)))
      (if (and (pair? f) (eq? (car f) 'closure))
          (let ((params (cadr f))
                (body (caddr f))
                (env (cadddr f)))
            ((rust-bind-parameters params args env body result) s))
          '()))))

(define (rust-bind-parameters params args env body result)
  (if (null? params)
      (if (null? args) (rust-eval body env result) (lambda (s) '()))
      (if (null? args)
          (lambda (s) '())
          (rust-bind-parameters (cdr params) (cdr args)
                                (rust-extend (car params) (car args) env)
                                body result))))

(define (rust-eval expr env value)
  (conde
    ((fresh (n) (== expr (list 'int n)) (== value n)))
    ((fresh (b) (== expr (list 'bool b)) (== value b)))
    ((fresh (name) (== expr (list 'var name)) (rust-lookup name env value)))
    ((fresh (a b av bv)
       (== expr (list 'add a b))
       (rust-eval a env av)
       (rust-eval b env bv)
       (rust-number-goal 'add av bv value)))
    ((fresh (a b av bv)
       (== expr (list 'sub a b))
       (rust-eval a env av)
       (rust-eval b env bv)
       (rust-number-goal 'sub av bv value)))
    ((fresh (a b av bv)
       (== expr (list 'mul a b))
       (rust-eval a env av)
       (rust-eval b env bv)
       (rust-number-goal 'mul av bv value)))
    ((fresh (a b av bv)
       (== expr (list 'eq a b))
       (rust-eval a env av)
       (rust-eval b env bv)
       (rust-compare-goal 'eq av bv value)))
    ((fresh (a b av bv)
       (== expr (list 'lt a b))
       (rust-eval a env av)
       (rust-eval b env bv)
       (rust-compare-goal 'lt av bv value)))
    ((fresh (c t f cv)
       (== expr (list 'if c t f))
       (rust-eval c env cv)
       (rust-if-goal cv t f value env)))
    ((fresh (name rhs body rv)
       (== expr (list 'let name rhs body))
       (rust-eval rhs env rv)
       (rust-eval body (rust-extend name rv env) value)))
    ((fresh (exprs)
       (== expr (list 'block exprs))
       (rust-eval-block exprs env value)))
    ((fresh (exprs values)
       (== expr (list 'tuple exprs))
       (rust-eval-list exprs env values)
       (== value (cons 'tuple values))))
    ((fresh (tuple index tv iv)
       (== expr (list 'index tuple index))
       (rust-eval tuple env tv)
       (rust-eval index env iv)
       (rust-index tv iv value)))
    ((fresh (params body)
       (== expr (list 'fn params body))
       (== value (list 'closure params body env))))
    ((fresh (fn args fv av)
       (== expr (list 'call fn args))
       (rust-eval fn env fv)
       (rust-eval-list args env av)
       (rust-apply fv av value)))
    ((fresh (inner iv)
       (== expr (list 'ref inner))
       (rust-eval inner env iv)
       (== value (list 'ref iv))))
    ((fresh (inner iv)
       (== expr (list 'deref inner))
       (rust-eval inner env iv)
       (rust-deref iv value)))
    ((fresh (inner iv cases)
       (== expr (list 'match inner cases))
       (rust-eval inner env iv)
       (rust-match-cases iv cases value env)))))

(define (rust-index tuple index value)
  (lambda (s)
    (let ((t (walk tuple s)) (i (walk index s)))
      (if (and (pair? t) (eq? (car t) 'tuple) (integer? i)
               (>= i 0) (< i (length (cdr t))))
          (let ((s2 (unify value (list-ref (cdr t) i) s)))
            (if s2 (list s2) '()))
          '()))))

(define (rust-deref value result)
  (lambda (s)
    (let ((v (walk value s)))
      (if (and (pair? v) (eq? (car v) 'ref))
          (let ((s2 (unify result (cadr v) s)))
            (if s2 (list s2) '()))
          '()))))

(define (rust-run ast)
  (let ((answers (run 1 (result) (rust-eval ast '() result))))
    (if (null? answers) #f (car (car answers)))))

;; Demo: let bindings, closure calls, tuples, references and match.
(define rust-demo
  '(block
     ((let twice
           (fn (x) (mul (var x) (int 2)))
           (let answer
               (call (var twice) ((add (int 19) (int 2))))
               (let pair (tuple ((var answer) (int 5)))
                 (deref (ref (index (var pair) (int 0))))))))))

(display "rust miniKanren result: ")
(write (rust-run rust-demo))
(newline)
