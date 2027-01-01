;; A small JavaScript/Bun interpreter in Scheme with the miniKanren engine.
;;
;;   tokenize -> parse -> relational evaluator (miniKanren goals)
;;
;; The evaluator is a relation over (state, output):
;;   (ev expr env store out val store1 out1)
;;   (exec-stmt stmt env store out res env1 store1 out1)
;; `env` maps names to locations, `store` maps locations to values, and `out`
;; collects console.log lines. It is not a toy evaluator that calls a Scheme
;; expression evaluator: each JavaScript form is a conde clause over the AST,
;; and walking/unification come from (minikanren). The search uses run 1.

(import (scheme base)
        (scheme char)
        (scheme write)
        (minikanren))

;; ---------------------------------------------------------------------------
;; Tokenizer
;; ---------------------------------------------------------------------------

(define (js-tokenize source)
  (define cs (string->list source))
  (define (ws? c) (memv c '(#\space #\newline #\return #\tab)))
  (define (digit? c) (and (char>=? c #\0) (char<=? c #\9)))
  (define (ident-start? c)
    (or (char-alphabetic? c) (char=? c #\_) (char=? c #\$)))
  (define (ident-part? c) (or (ident-start? c) (char-numeric? c)))
  (define (scan-id cs)
    (let loop ((cs cs) (acc '()))
      (if (and (pair? cs) (ident-part? (car cs)))
          (loop (cdr cs) (cons (car cs) acc))
          (cons (string->symbol (list->string (reverse acc))) cs))))
  (define (scan-number cs)
    (let loop ((cs cs) (acc '()) (dot? #f))
      (if (and (pair? cs)
               (or (digit? (car cs))
                   (and (char=? (car cs) #\.) (not dot?) (pair? (cdr cs)) (digit? (cadr cs)))))
          (loop (cdr cs) (cons (car cs) acc)
                (or dot? (char=? (car cs) #\.)))
          (let ((n (string->number (list->string (reverse acc)))))
            (if n (cons (list 'num n) cs) (error "bad number" acc))))))
  (define (scan-string cs)
    (let loop ((cs cs) (acc '()))
      (cond
        ((null? cs) (error "unterminated string"))
        ((char=? (car cs) #\")
         (cons (list 'str (list->string (reverse acc))) (cdr cs)))
        ((char=? (car cs) #\\)
         (let ((c (cadr cs)))
           (let ((real (case c
                         ((#\n) #\newline)
                         ((#\t) #\tab)
                         ((#\r) #\return)
                         (else c))))
             (loop (cddr cs) (cons real acc)))))
        (else (loop (cdr cs) (cons (car cs) acc))))))
  (define (starts? cs chars)
    (let loop ((cs cs) (chars chars))
      (cond
        ((null? chars) #t)
        ((null? cs) #f)
        ((char=? (car cs) (car chars)) (loop (cdr cs) (cdr chars)))
        (else #f))))
  (define ops
    '(("===" seq) ("!==" sneq) ("=>" arrow) ("<=" le) (">=" ge)
      ("==" eeq) ("!=" neq) ("&&" and) ("||" or)
      ("+" plus) ("-" minus) ("*" star) ("/" slash) ("%" percent)
      ("<" lt) (">" gt) ("=" assign) ("!" bang)
      ("(" lparen) (")" rparen) ("{" lbrace) ("}" rbrace)
      ("[" lbracket) ("]" rbracket) (";" semi) ("," comma)
      ("." dot) (":" colon)))
  (define (scan-op cs)
    (let loop ((ops ops))
      (if (null? ops)
          (error "unexpected character" (car cs))
          (let ((chars (string->list (caar ops))))
            (if (starts? cs chars)
                (cons (car (cdar ops)) (list-tail cs (length chars)))
                (loop (cdr ops)))))))
  (define (skip-comment cs)
    ;; cs starts at the first '/' of // or /*
    (if (starts? cs (string->list "//"))
        (let loop ((cs (cddr cs)))
          (cond ((null? cs) '())
                ((char=? (car cs) #\newline) (cdr cs))
                (else (loop (cdr cs)))))
        (let loop ((cs (cddr cs)))
          (cond ((null? cs) (error "unterminated comment"))
                ((starts? cs (string->list "*/")) (cddr cs))
                (else (loop (cdr cs)))))))
  (define (comment-start? cs)
    (and (pair? cs) (char=? (car cs) #\/)
         (pair? (cdr cs))
         (or (char=? (cadr cs) #\/) (char=? (cadr cs) #\*))))
  (define (loop cs acc)
    (cond
      ((null? cs) (reverse (cons 'eof acc)))
      ((ws? (car cs)) (loop (cdr cs) acc))
      ((comment-start? cs) (loop (skip-comment cs) acc))
      ((char=? (car cs) #\")
       (let ((r (scan-string (cdr cs))))
         (loop (cdr r) (cons (car r) acc))))
      ((digit? (car cs))
       (let ((r (scan-number cs)))
         (loop (cdr r) (cons (car r) acc))))
      ((ident-start? (car cs))
       (let ((r (scan-id cs)))
         (loop (cdr r) (cons (car r) acc))))
      (else
       (let ((r (scan-op cs)))
         (loop (cdr r) (cons (car r) acc))))))
  (loop cs '()))

;; ---------------------------------------------------------------------------
;; Parser: tokens -> AST
;; ---------------------------------------------------------------------------

(define (js-parse toks)
  (define (parse-program toks)
    (let loop ((toks toks) (stmts '()))
      (if (eq? (car toks) 'eof)
          (reverse stmts)
          (let ((r (parse-stmt toks)))
            (loop (cdr r) (cons (car r) stmts))))))
  (define (expect toks t)
    (if (eq? (car toks) t)
        (cdr toks)
        (error "parse: expected" t "got" (car toks))))
  (define (parse-stmt toks)
    (let ((t (car toks)))
      (cond
        ((eq? t 'var) (parse-decl 'var (cdr toks)))
        ((eq? t 'let) (parse-decl 'let (cdr toks)))
        ((eq? t 'const) (parse-decl 'const (cdr toks)))
        ((eq? t 'function) (parse-func-decl (cdr toks)))
        ((eq? t 'if) (parse-if (cdr toks)))
        ((eq? t 'while) (parse-while (cdr toks)))
        ((eq? t 'return) (parse-return (cdr toks)))
        ((eq? t 'lbrace) (parse-block toks))
        ((eq? t 'semi) (cons (list 'empty) (cdr toks)))
        (else
         (let* ((r (parse-expr toks))
                (rest (expect (cdr r) 'semi)))
           (cons (list 'expr-stmt (car r)) rest))))))
  (define (parse-decl kind toks)
    (let* ((name (car toks))
           (rest (cdr toks)))
      (if (eq? (car rest) 'assign)
          (let* ((r (parse-expr (cdr rest)))
                 (rest2 (expect (cdr r) 'semi)))
            (cons (list 'decl kind name (car r)) rest2))
          (cons (list 'decl kind name #f) (expect rest 'semi)))))
  (define (parse-params toks)
    (let loop ((toks toks) (ps '()))
      (cond
        ((eq? (car toks) 'rparen) (cons (reverse ps) toks))
        ((eq? (car (cdr toks)) 'comma)
         (loop (cdr (cdr toks)) (cons (car toks) ps)))
        (else (loop (cdr toks) (cons (car toks) ps))))))
  (define (parse-block toks)                   ; toks starts at lbrace
    (let loop ((toks (cdr toks)) (stmts '()))
      (if (eq? (car toks) 'rbrace)
          (cons (list 'block (reverse stmts)) (cdr toks))
          (let ((r (parse-stmt toks)))
            (loop (cdr r) (cons (car r) stmts))))))
  (define (parse-func-decl toks)               ; toks after 'function'
    (let* ((name (car toks))
           (rest (expect (cdr toks) 'lparen))
           (pr (parse-params rest))
           (rest2 (expect (cdr pr) 'rparen))
           (br (parse-block rest2)))
      (cons (list 'func-decl name (car pr) (cadr (car br))) (cdr br))))
  (define (parse-func-expr toks)               ; toks after 'function'
    (let* ((first (car toks))
           (name (if (eq? first 'lparen) #f first))
           (rest (if name (cdr toks) toks))
           (rest1 (expect rest 'lparen))
           (pr (parse-params rest1))
           (rest2 (expect (cdr pr) 'rparen))
           (br (parse-block rest2)))
      (cons (list 'func name (car pr) (cadr (car br))) (cdr br))))
  (define (parse-if toks)                      ; toks starts at lparen
    (let* ((r1 (parse-expr (cdr toks)))
           (rest (expect (cdr r1) 'rparen))
           (r2 (parse-stmt rest))
           (rest2 (cdr r2)))
      (if (eq? (car rest2) 'else)
          (let ((r3 (parse-stmt (cdr rest2))))
            (cons (list 'if (car r1) (car r2) (car r3)) (cdr r3)))
          (cons (list 'if (car r1) (car r2) #f) rest2))))
  (define (parse-while toks)                   ; toks starts at lparen
    (let* ((r1 (parse-expr (cdr toks)))
           (rest (expect (cdr r1) 'rparen))
           (r2 (parse-stmt rest)))
      (cons (list 'while (car r1) (car r2)) (cdr r2))))
  (define (parse-return toks)
    (if (eq? (car toks) 'semi)
        (cons (list 'return #f) (cdr toks))
        (let* ((r (parse-expr toks))
               (rest (expect (cdr r) 'semi)))
          (cons (list 'return (car r)) rest))))
  (define (parse-expr toks) (parse-assign toks))
  (define (parse-assign toks)
    (let* ((r (parse-or toks))
           (e (car r))
           (rest (cdr r)))
      (if (eq? (car rest) 'assign)
          (let ((r2 (parse-assign (cdr rest))))
            (cond
              ((and (pair? e) (eq? (car e) 'id))
               (cons (list 'assign (cadr e) (car r2)) (cdr r2)))
              ((and (pair? e) (eq? (car e) 'member))
               (cons (list 'assign-member (cadr e) (car (cddr e)) (car r2)) (cdr r2)))
              (else (error "invalid assignment target" e))))
          r)))
  (define (parse-binlevel ops next toks)
    (let ((r (next toks)))
      (let loop ((e (car r)) (rest (cdr r)))
        (if (memq (car rest) ops)
            (let* ((op (car rest))
                   (r2 (next (cdr rest))))
              (loop (list 'binop op e (car r2)) (cdr r2)))
            (cons e rest)))))
  (define (parse-or toks) (parse-binlevel '(or) parse-and toks))
  (define (parse-and toks) (parse-binlevel '(and) parse-equality toks))
  (define (parse-equality toks) (parse-binlevel '(seq sneq eeq neq) parse-rel toks))
  (define (parse-rel toks) (parse-binlevel '(lt gt le ge) parse-add toks))
  (define (parse-add toks) (parse-binlevel '(plus minus) parse-mul toks))
  (define (parse-mul toks) (parse-binlevel '(star slash percent) parse-unary toks))
  (define (parse-unary toks)
    (if (memq (car toks) '(minus bang))
        (let ((r (parse-unary (cdr toks))))
          (cons (list 'unop (car toks) (car r)) (cdr r)))
        (parse-postfix toks)))
  (define (parse-postfix toks)
    (let ((r (parse-primary toks)))
      (let loop ((e (car r)) (rest (cdr r)))
        (cond
          ((eq? (car rest) 'dot)
           (let* ((name (car (cdr rest)))
                  (rest2 (cdr (cdr rest))))
             (loop (list 'member e (list 'str (symbol->string name))) rest2)))
          ((eq? (car rest) 'lbracket)
           (let* ((r2 (parse-expr (cdr rest)))
                  (rest2 (expect (cdr r2) 'rbracket)))
             (loop (list 'member e (car r2)) rest2)))
          ((eq? (car rest) 'lparen)
           (let* ((r2 (parse-expr-list (cdr rest) 'rparen))
                  (rest2 (expect (cdr r2) 'rparen)))
             (loop (list 'call e (car r2)) rest2)))
          (else (cons e rest))))))
  (define (parse-expr-list toks end)
    (if (eq? (car toks) end)
        (cons '() toks)
        (let loop ((toks toks) (items '()))
          (let ((r (parse-expr toks)))
            (if (eq? (car (cdr r)) 'comma)
                (loop (cdr (cdr r)) (cons (car r) items))
                (cons (reverse (cons (car r) items)) (cdr r)))))))
  (define (matching-rparen toks)               ; toks starts at lparen
    (let loop ((ts (cdr toks)) (depth 1) (acc '()))
      (cond
        ((null? ts) (error "unbalanced parens"))
        ((eq? (car ts) 'lparen) (loop (cdr ts) (+ depth 1) (cons (car ts) acc)))
        ((eq? (car ts) 'rparen)
         (if (= depth 1)
             (cons (reverse acc) (cdr ts))
             (loop (cdr ts) (- depth 1) (cons (car ts) acc))))
        (else (loop (cdr ts) depth (cons (car ts) acc))))))
  ;; A parameter id is any symbol token that is not punctuation or a keyword.
  (define (valid-param-name? t)
    (and (symbol? t)
         (not (memq t '(lparen rparen lbrace rbrace lbracket rbracket semi comma dot colon
                        arrow assign plus minus star slash percent lt gt le ge seq sneq eeq neq
                        and or bang var let const function if else while return true false null)))))
  (define (param-names inner)
    (let loop ((ts inner) (ps '()) (expect-id? #t))
      (cond
        ((null? ts) (if expect-id? #f (reverse ps)))
        (expect-id?
         (if (valid-param-name? (car ts))
             (loop (cdr ts) (cons (car ts) ps) #f)
             #f))
        (else
         (if (eq? (car ts) 'comma)
             (loop (cdr ts) ps #t)
             #f)))))
  (define (parse-object toks)                  ; toks starts at lbrace
    (let loop ((ts (cdr toks)) (pairs '()))
      (if (eq? (car ts) 'rbrace)
          (cons (list 'object (reverse pairs)) (cdr ts))
          (let* ((kt (car ts))
                 (key (cond ((and (pair? kt) (eq? (car kt) 'str)) (cadr kt))
                            ((symbol? kt) (symbol->string kt))
                            (else (error "bad object key" kt))))
                 (ts2 (expect (cdr ts) 'colon))
                 (r (parse-expr ts2))
                 (ts3 (cdr r))
                 (pairs2 (cons (cons key (car r)) pairs)))
            (if (eq? (car ts3) 'comma)
                (loop (cdr ts3) pairs2)
                (cons (list 'object (reverse pairs2)) (expect ts3 'rbrace)))))))
  (define (parse-primary toks)
    (let ((t (car toks)))
      (cond
        ((and (pair? t) (eq? (car t) 'num))
         (cons (list 'num (cadr t)) (cdr toks)))
        ((and (pair? t) (eq? (car t) 'str))
         (cons (list 'str (cadr t)) (cdr toks)))
        ((eq? t 'true) (cons (list 'bool #t) (cdr toks)))
        ((eq? t 'false) (cons (list 'bool #f) (cdr toks)))
        ((eq? t 'null) (cons (list 'null) (cdr toks)))
        ((eq? t 'function) (parse-func-expr (cdr toks)))
        ((eq? t 'lparen)
         (let* ((m (matching-rparen toks))
                (inner (car m))
                (rest (cdr m)))
           (if (and (eq? (car rest) 'arrow)
                    (let ((ps (param-names inner))) ps))
               (let* ((ps (param-names inner))
                      (r (parse-expr (cdr rest))))
                 (cons (list 'func #f ps (list (list 'return (car r)))) (cdr r)))
               (let* ((r (parse-expr (cdr toks)))
                      (rest2 (expect (cdr r) 'rparen)))
                 (cons (car r) rest2)))))
        ((eq? t 'lbracket)
         (let ((r (parse-expr-list (cdr toks) 'rbracket)))
           (cons (list 'array (car r)) (expect (cdr r) 'rbracket))))
        ((eq? t 'lbrace) (parse-object toks))
        (else
         ;; identifier, or single-parameter arrow x => expr
         (if (eq? (car (cdr toks)) 'arrow)
             (let ((r (parse-expr (cdr (cdr toks)))))
               (cons (list 'func #f (list t) (list (list 'return (car r)))) (cdr r)))
             (cons (list 'id t) (cdr toks)))))))
  (parse-program toks))

;; ---------------------------------------------------------------------------
;; miniKanren goals: walked helpers
;; ---------------------------------------------------------------------------

(define (mk-succeed s) (cons s (lambda () '())))
(define (mk-fail) '())

;; Deep walk: resolves the substitution inside a term. Used only for values
;; whose shape the goal itself inspects (console.log output, comparisons).
(define (deep-walk term s)
  (let ((v (walk term s)))
    (cond
      ((var? v) v)
      ((pair? v) (cons (deep-walk (car v) s) (deep-walk (cdr v) s)))
      (else v))))

(define (unify-result out value s)
  (let ((s2 (unify out value s)))
    (if s2 (mk-succeed s2) (mk-fail))))

(define (js-truthy? v)
  (cond
    ((eq? v #f) #f)
    ((eq? v 'null) #f)
    ((eq? v 'undefined) #f)
    ((and (number? v) (= v 0)) #f)
    ((and (string? v) (string=? v "")) #f)
    (else #t)))

(define (js-equal? a b)
  (cond
    ((and (number? a) (number? b)) (= a b))
    ((and (string? a) (string? b)) (string=? a b))
    ((and (boolean? a) (boolean? b)) (eq? a b))
    ((and (symbol? a) (symbol? b)) (eq? a b))
    (else (equal? a b))))

(define (goal-if cv then-thunk else-thunk)
  (lambda (s)
    (let ((v (walk cv s)))
      (if (js-truthy? v) ((then-thunk) s) ((else-thunk) s)))))

(define (apply-binop op a b)
  (cond
    ((eq? op 'plus)
     (cond
       ((and (number? a) (number? b)) (+ a b))
       ((string? a) (string-append a (if (string? b) b (number->string b))))
       ((string? b) (string-append (number->string a) b))
       (else 'js-fail)))
    ((eq? op 'minus) (if (and (number? a) (number? b)) (- a b) 'js-fail))
    ((eq? op 'star) (if (and (number? a) (number? b)) (* a b) 'js-fail))
    ((eq? op 'slash)
     (if (and (number? a) (number? b) (not (= b 0))) (/ a b) 'js-fail))
    ((eq? op 'percent)
     (if (and (number? a) (number? b) (exact-integer? a) (exact-integer? b) (not (= b 0)))
         (remainder a b)
         'js-fail))
    ((eq? op 'lt) (if (and (number? a) (number? b)) (< a b) 'js-fail))
    ((eq? op 'gt) (if (and (number? a) (number? b)) (> a b) 'js-fail))
    ((eq? op 'le) (if (and (number? a) (number? b)) (<= a b) 'js-fail))
    ((eq? op 'ge) (if (and (number? a) (number? b)) (>= a b) 'js-fail))
    ((eq? op 'seq) (js-equal? a b))
    ((eq? op 'sneq) (not (js-equal? a b)))
    ((eq? op 'eeq) (js-equal? a b))
    ((eq? op 'neq) (not (js-equal? a b)))
    (else 'js-fail)))

(define (goal-binop op va vb val)
  (lambda (s)
    (let ((o (walk op s))
          (a (walk va s))
          (b (walk vb s)))
      (if (or (var? o) (var? a) (var? b))
          (mk-fail)
          (let ((r (apply-binop o a b)))
            (if (eq? r 'js-fail) (mk-fail) (unify-result val r s)))))))

(define (goal-unop op va val)
  (lambda (s)
    (let ((o (walk op s)) (a (walk va s)))
      (cond
        ((eq? o 'minus) (if (number? a) (unify-result val (- a) s) (mk-fail)))
        ((eq? o 'bang) (unify-result val (if (js-truthy? a) #f #t) s))
        (else (mk-fail))))))

;; cons-based relations: no deep walk, all through unification.

(define (env-lookup name env loc)
  (fresh (binding rest)
    (== env (cons binding rest))
    (conde
      ((== binding (cons name loc)))
      ((env-lookup name rest loc)))))

(define (store-get store loc val)
  (fresh (entry rest)
    (== store (cons entry rest))
    (conde
      ((== entry (cons loc val)))
      ((store-get rest loc val)))))

(define (store-set store loc val store1)
  (fresh (entry rest)
    (== store (cons entry rest))
    (conde
      ((fresh (old)
         (== entry (cons loc old))
         (== store1 (cons (cons loc val) rest))))
      ((fresh (rest1)
         (store-set rest loc val rest1)
         (== store1 (cons entry rest1)))))))

(define (store-alloc store loc val store1)
  (== store1 (cons (cons loc val) store)))

(define (goal-add1 a b)
  (lambda (s)
    (let ((v (walk a s)))
      (if (number? v) (unify-result b (+ v 1) s) (mk-fail)))))

(define (store-length store n)
  (conde
    ((== store '()) (== n 0))
    ((fresh (entry rest n1)
       (== store (cons entry rest))
       (store-length rest n1)
       (goal-add1 n1 n)))))

(define (nth-rel lst i val)
  (if (= i 0)
      (fresh (head tail) (== lst (cons head tail)) (== val head))
      (fresh (head tail)
        (== lst (cons head tail))
        (nth-rel tail (- i 1) val))))

(define (nth-goal lst idx val)
  (lambda (s)
    (let ((i (walk idx s)))
      (if (number? i) ((nth-rel lst i val) s) (mk-fail)))))

(define (assoc-get-rel alist key val)
  (fresh (entry rest)
    (== alist (cons entry rest))
    (conde
      ((== entry (cons key val)))
      ((assoc-get-rel rest key val)))))

(define (set-nth-rel elems i val elems1)
  (if (= i 0)
      (fresh (head tail)
        (== elems (cons head tail))
        (== elems1 (cons val tail)))
      (fresh (head tail tail1)
        (== elems (cons head tail))
        (set-nth-rel tail (- i 1) val tail1)
        (== elems1 (cons head tail1)))))

(define (set-nth-goal elems idx val elems1)
  (lambda (s)
    (let ((i (walk idx s)))
      (if (number? i) ((set-nth-rel elems i val elems1) s) (mk-fail)))))

(define (assoc-set-rel alist key val newalist)
  (conde
    ((== alist '())
     (== newalist (cons (cons key val) '())))
    ((fresh (entry rest)
       (== alist (cons entry rest))
       (conde
         ((fresh (old)
            (== entry (cons key old))
            (== newalist (cons (cons key val) rest))))
         ((fresh (rest1)
            (assoc-set-rel rest key val rest1)
            (== newalist (cons entry rest1)))))))))

(define (member-get-goal objv keyv val store)
  (lambda (s)
    (let ((o (walk objv s)))
      (cond
        ((and (pair? o) (eq? (car o) 'array))
         ((fresh (elems idx)
            (store-get store (cdr o) elems)
            (== keyv idx)
            (nth-goal elems idx val))
          s))
        ((and (pair? o) (eq? (car o) 'object))
         ((fresh (alist)
            (store-get store (cdr o) alist)
            (assoc-get-rel alist keyv val))
          s))
        ((and (pair? o) (eq? (car o) 'builtin) (eq? (cdr o) 'console))
         (let ((k (walk keyv s)))
           (if (and (string? k) (string=? k "log"))
               (unify-result val (cons 'builtin 'log) s)
               (mk-fail))))
        ((and (pair? o) (eq? (car o) 'builtin) (eq? (cdr o) 'Bun))
         (let ((k (walk keyv s)))
           (cond
             ((and (string? k) (string=? k "version"))
              (unify-result val "miniKanren-bun" s))
             (else (mk-fail)))))
        (else (mk-fail))))))

(define (member-set-goal objv keyv vv store newstore)
  (lambda (s)
    (let ((o (walk objv s)))
      (cond
        ((and (pair? o) (eq? (car o) 'array))
         ((fresh (elems elems1 idx)
            (store-get store (cdr o) elems)
            (== keyv idx)
            (set-nth-goal elems idx vv elems1)
            (store-set store (cdr o) elems1 newstore))
          s))
        ((and (pair? o) (eq? (car o) 'object))
         ((fresh (alist alist1)
            (store-get store (cdr o) alist)
            (assoc-set-rel alist keyv vv alist1)
            (store-set store (cdr o) alist1 newstore))
          s))
        (else (mk-fail))))))

;; ---------------------------------------------------------------------------
;; The evaluator, as miniKanren relations
;; ---------------------------------------------------------------------------

(define (ev expr env store out val store1 out1)
  (conde
    ;; literals
    ((fresh (n) (== expr (list 'num n)) (== val n) (== store1 store) (== out1 out)))
    ((fresh (s) (== expr (list 'str s)) (== val s) (== store1 store) (== out1 out)))
    ((fresh (b) (== expr (list 'bool b)) (== val b) (== store1 store) (== out1 out)))
    ((== expr (list 'null)) (== val 'null) (== store1 store) (== out1 out))
    ;; variables
    ((fresh (name loc)
       (== expr (list 'id name))
       (env-lookup name env loc)
       (store-get store loc val)
       (== store1 store) (== out1 out)))
    ;; arithmetic and comparison
    ((fresh (op a b va vb mid midout)
       (== expr (list 'binop op a b))
       (ev a env store out va mid midout)
       (ev b env mid midout vb store1 out1)
       (goal-binop op va vb val)))
    ;; short-circuit && and ||
    ((fresh (a b va mid midout)
       (== expr (list 'binop 'and a b))
       (ev a env store out va mid midout)
       (goal-if va
         (lambda ()
           (fresh (vb) (ev b env mid midout vb store1 out1) (== val vb)))
         (lambda ()
           (fresh () (== val va) (== store1 mid) (== out1 midout))))))
    ((fresh (a b va mid midout)
       (== expr (list 'binop 'or a b))
       (ev a env store out va mid midout)
       (goal-if va
         (lambda ()
           (fresh () (== val va) (== store1 mid) (== out1 midout)))
         (lambda ()
           (fresh (vb) (ev b env mid midout vb store1 out1) (== val vb))))))
    ;; unary
    ((fresh (op a va mid midout)
       (== expr (list 'unop op a))
       (ev a env store out va mid midout)
       (== store1 mid) (== out1 midout)
       (goal-unop op va val)))
    ;; assignment
    ((fresh (name e v loc mid midout)
       (== expr (list 'assign name e))
       (ev e env store out v mid midout)
       (env-lookup name env loc)
       (store-set mid loc v store1)
       (== out1 midout)
       (== val v)))
    ((fresh (obj key e objv keyv v mid1 outm1 mid2 outm2 mid3 outm3)
       (== expr (list 'assign-member obj key e))
       (ev obj env store out objv mid1 outm1)
       (ev key env mid1 outm1 keyv mid2 outm2)
       (ev e env mid2 outm2 v mid3 outm3)
       (member-set-goal objv keyv v mid3 store1)
       (== out1 outm3)
       (== val v)))
    ;; member access
    ((fresh (obj key objv keyv mid midout)
       (== expr (list 'member obj key))
       (ev obj env store out objv mid midout)
       (ev key env mid midout keyv store1 out1)
       (member-get-goal objv keyv val store1)))
    ;; array and object literals
    ((fresh (elems vals loc mid midout)
       (== expr (list 'array elems))
       (ev-list elems env store out vals mid midout)
       (store-length mid loc)
       (store-alloc mid loc vals store1)
       (== val (cons 'array loc))
       (== out1 midout)))
    ((fresh (pairs vals loc mid midout)
       (== expr (list 'object pairs))
       (ev-object pairs env store out vals mid midout)
       (store-length mid loc)
       (store-alloc mid loc vals store1)
       (== val (cons 'object loc))
       (== out1 midout)))
    ;; function expression
    ((fresh (name params body loc env2 closure)
       (== expr (list 'func name params body))
       (== out1 out)
       (conde
         ((== name #f)
          (== closure (list 'closure name params body env))
          (== val closure)
          (== store1 store))
         ((store-length store loc)
          (== env2 (cons (cons name loc) env))
          (== closure (list 'closure name params body env2))
          (store-alloc store loc closure store1)
          (== val closure)))))
    ;; call
    ((fresh (fnf argsast fnv argsv mid midout mid2 midout2)
       (== expr (list 'call fnf argsast))
       (ev fnf env store out fnv mid midout)
       (ev-list argsast env mid midout argsv mid2 midout2)
       (goal-apply fnv argsv env mid2 midout2 val store1 out1)))))

(define (ev-list asts env store out vals store1 out1)
  (conde
    ((== asts '()) (== vals '()) (== store1 store) (== out1 out))
    ((fresh (a as v vs mid midout)
       (== asts (cons a as))
       (ev a env store out v mid midout)
       (ev-list as env mid midout vs store1 out1)
       (== vals (cons v vs))))))

(define (ev-object pairs env store out vals store1 out1)
  (conde
    ((== pairs '()) (== vals '()) (== store1 store) (== out1 out))
    ((fresh (pair rest key e v vs mid midout)
       (== pairs (cons pair rest))
       (== pair (cons key e))
       (ev e env store out v mid midout)
       (ev-object rest env mid midout vs store1 out1)
       (== vals (cons (cons key v) vs))))))

(define (format-js-value v)
  (cond
    ((number? v) (number->string v))
    ((string? v) v)
    ((boolean? v) (if v "true" "false"))
    ((eq? v 'null) "null")
    ((eq? v 'undefined) "undefined")
    ((and (pair? v) (eq? (car v) 'array)) "[array]")
    ((and (pair? v) (eq? (car v) 'object)) "[object]")
    ((and (pair? v) (eq? (car v) 'closure)) "[function]")
    ((symbol? v) (symbol->string v))
    (else "?")))

(define (join-values vals)
  (if (null? vals)
      ""
      (let loop ((vs (cdr vals)) (acc (format-js-value (car vals))))
        (if (null? vs)
            acc
            (loop (cdr vs) (string-append acc " " (format-js-value (car vs))))))))

(define (goal-log args out out1)
  (lambda (s)
    (let ((vals (deep-walk args s))
          (outs (deep-walk out s)))
      (let ((line (join-values vals)))
        (let ((s2 (unify out1 (append outs (list line)) s)))
          (if s2 (mk-succeed s2) (mk-fail)))))))

(define (call-closure params args defenv store out body val store1 out1)
  (fresh (env1 storeA res env2 storeB)
    (bind-params params args defenv store env1 storeA)
    (exec-stmts body env1 storeA out res env2 storeB out1)
    (closure-result res val)
    (== store1 storeB)))

(define (closure-result res val)
  (conde
    ((== res 'done) (== val 'undefined))
    ((fresh (v) (== res (cons 'return v)) (== val v)))))

(define (bind-params params args env store env1 store1)
  (conde
    ((== params '()) (== args '()) (== env1 env) (== store1 store))
    ((fresh (p ps a as loc envA storeA)
       (== params (cons p ps))
       (== args (cons a as))
       (store-length store loc)
       (store-alloc store loc a storeA)
       (env-extend env p loc envA)
       (bind-params ps as envA storeA env1 store1)))))

(define (env-extend env name loc env1)
  (== env1 (cons (cons name loc) env)))

(define (goal-apply fnv argsv env store out val store1 out1)
  (lambda (s)
    (let ((f (walk fnv s)))
      (cond
        ((and (pair? f) (eq? (car f) 'closure))
         (let ((params (list-ref f 2))
               (body (list-ref f 3))
               (defenv (list-ref f 4)))
           ((call-closure params argsv defenv store out body val store1 out1) s)))
        ((and (pair? f) (eq? (car f) 'builtin))
         (let ((name (cdr f)))
           ((conde
              ((== name 'log)
               (goal-log argsv out out1)
               (== val 'undefined)
               (== store1 store)))
            s)))
        (else (mk-fail))))))

(define (exec-stmt stmt env store out res env1 store1 out1)
  (conde
    ;; var / let / const
    ((fresh (kind name init v loc mid midout env2 store2)
       (== stmt (list 'decl kind name init))
       (eval-initializer init env store out v mid midout)
       (store-length mid loc)
       (store-alloc mid loc v store2)
       (== env2 (cons (cons name loc) env))
       (== res 'done) (== env1 env2) (== store1 store2) (== out1 midout)))
    ;; function declaration
    ((fresh (name params body loc env2 store2 closure)
       (== stmt (list 'func-decl name params body))
       (store-length store loc)
       (== env2 (cons (cons name loc) env))
       (== closure (list 'closure name params body env2))
       (store-alloc store loc closure store2)
       (== res 'done) (== env1 env2) (== store1 store2) (== out1 out)))
    ;; expression statement
    ((fresh (e v mid midout)
       (== stmt (list 'expr-stmt e))
       (ev e env store out v mid midout)
       (== res 'done) (== env1 env) (== store1 mid) (== out1 midout)))
    ;; empty statement
    ((== stmt (list 'empty))
     (== res 'done) (== env1 env) (== store1 store) (== out1 out))
    ;; block
    ((fresh (stmts)
       (== stmt (list 'block stmts))
       (exec-stmts stmts env store out res env1 store1 out1)))
    ;; if
    ((fresh (c t e cv mid midout)
       (== stmt (list 'if c t e))
       (ev c env store out cv mid midout)
       (goal-if cv
         (lambda () (exec-stmt t env mid midout res env1 store1 out1))
         (lambda ()
           (conde
             ((== e #f) (== res 'done) (== env1 env) (== store1 mid) (== out1 midout))
             ((exec-stmt e env mid midout res env1 store1 out1)))))))
    ;; while
    ((fresh (c body cv mid midout)
       (== stmt (list 'while c body))
       (ev c env store out cv mid midout)
       (goal-if cv
         (lambda ()
           (fresh (bres benv bstore bout)
             (exec-stmt body env mid midout bres benv bstore bout)
             (conde
               ((== bres 'done)
                (exec-stmt stmt benv bstore bout res env1 store1 out1))
               ((fresh (rv)
                  (== bres (cons 'return rv))
                  (== res bres) (== env1 benv) (== store1 bstore) (== out1 bout))))))
         (lambda ()
           (fresh () (== res 'done) (== env1 env) (== store1 mid) (== out1 midout))))))
    ;; return
    ((fresh (e v mid midout)
       (== stmt (list 'return e))
       (eval-initializer e env store out v mid midout)
       (== res (cons 'return v)) (== env1 env) (== store1 mid) (== out1 midout)))))

(define (eval-initializer init env store out v store1 out1)
  (conde
    ((== init #f) (== v 'undefined) (== store1 store) (== out1 out))
    ((ev init env store out v store1 out1))))

(define (exec-stmts stmts env store out res env1 store1 out1)
  (conde
    ((== stmts '()) (== res 'done) (== env1 env) (== store1 store) (== out1 out))
    ((fresh (s ss r envA storeA outA)
       (== stmts (cons s ss))
       (exec-stmt s env store out r envA storeA outA)
       (conde
         ((== r 'done)
          (exec-stmts ss envA storeA outA res env1 store1 out1))
         ((fresh (v)
            (== r (cons 'return v))
            (== res r) (== env1 envA) (== store1 storeA) (== out1 outA))))))))

;; ---------------------------------------------------------------------------
;; Top level
;; ---------------------------------------------------------------------------

(define initial-env (list (cons 'console 0) (cons 'Bun 1)))
(define initial-store (list (cons 0 (cons 'builtin 'console))
                            (cons 1 (cons 'builtin 'Bun))))

(define (run-js source)
  (let ((ast (js-parse (js-tokenize source))))
    (let ((answers
           (run 1 (out)
             (fresh (res env1 store1)
               (exec-stmts ast initial-env initial-store '()
                           res env1 store1 out)))))
      (if (null? answers)
          (error "js: no answer")
          (car (car answers))))))

;; Bun is interpreted as a JavaScript host object inside the relational evaluator. This keeps the
;; engine self-contained: no external Bun process or JavaScript runtime is invoked.
(define run-bun run-js)

(define (display-js-result lines)
  (for-each (lambda (line) (display line) (newline)) lines))

(define (run-demo title source)
  (display "--- ") (display title) (display " ---") (newline)
  (display-js-result (run-js source)))

(run-demo "arithmetic and strings"
  "var x = 6;
   x = x * 7;
   console.log(\"x =\", x);
   console.log(1 + 2 * 3, \"hi\" + \"!\");")

(run-demo "factorial"
  "function fact(n) {
     if (n <= 1) { return 1; }
     return n * fact(n - 1);
   }
   console.log(fact(6));")

(run-demo "fib with a loop"
  "function fib(n) {
     var a = 0;
     var b = 1;
     var i = 0;
     while (i < n) {
       var t = a + b;
       a = b;
       b = t;
       i = i + 1;
     }
     return a;
   }
   console.log(fib(10));")

(run-demo "arrays and objects"
  "var a = [10, 20, 30];
   a[1] = 99;
   console.log(a[0] + a[1] + a[2]);
   var o = {name: \"ada\", n: 1};
   o.n = o.n + 4;
   console.log(o.name, o.n);
   var f = (x) => x * x;
   console.log(f(9));")

(run-demo "Bun host object"
  "console.log(Bun.version);")
