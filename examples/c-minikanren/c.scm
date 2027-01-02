(import (scheme base)
        (scheme cxr)
        (scheme char)
        (scheme write)
        (scheme file)
        (scheme process-context)
        (srfi 151)
        (minikanren))

;; ============================================================================
;; Relational C (GNU C11 / Linux Kernel C) Interpreter on (minikanren)
;; ============================================================================
;;
;; Parses and relationally executes real Linux kernel C code both forward and
;; in reverse, leveraging truffle-kanren's transparent R7RS define-record-type
;; terms (MiniKanrenPrimitives SRecord unification & reification) and
;; suspended-goal constraints (delay-goal).

;; ----------------------------------------------------------------------------
;; Transparent R7RS Record Types (first-class Truffle StaticObjects & miniKanren terms)
;; ----------------------------------------------------------------------------

;; Parsed translation unit, function, and global declarations
(define-record-type <c-program>
  (make-c-program structs unions enums globals functions)
  c-program?
  (structs c-program-structs)
  (unions c-program-unions)
  (enums c-program-enums)
  (globals c-program-globals)
  (functions c-program-functions))

(define-record-type <c-func>
  (make-c-func name ret-type params body)
  c-func?
  (name c-func-name)
  (ret-type c-func-ret-type)
  (params c-func-params)
  (body c-func-body))

(define-record-type <c-global>
  (make-c-global name type init)
  c-global?
  (name c-global-name)
  (type c-global-type)
  (init c-global-init))

;; C Types (transparent records: O(1) field access and direct miniKanren unification)
(define-record-type <c-type-void>
  (make-c-type-void)
  c-type-void?)

(define-record-type <c-type-int>
  (make-c-type-int bits signed?)
  c-type-int?
  (bits c-type-int-bits)
  (signed? c-type-int-signed?))

(define-record-type <c-type-ptr>
  (make-c-type-ptr target)
  c-type-ptr?
  (target c-type-ptr-target))

(define-record-type <c-type-array>
  (make-c-type-array elem len)
  c-type-array?
  (elem c-type-array-elem)
  (len c-type-array-len))

(define-record-type <c-type-struct>
  (make-c-type-struct tag)
  c-type-struct?
  (tag c-type-struct-tag))

(define-record-type <c-type-union>
  (make-c-type-union tag)
  c-type-union?
  (tag c-type-union-tag))

(define-record-type <c-type-enum>
  (make-c-type-enum tag)
  c-type-enum?
  (tag c-type-enum-tag))

;; Runtime Values (transparent in miniKanren ==, =/=, occurs, and reify!)
(define-record-type <c-ptr>
  (make-c-ptr addr elem-type)
  c-ptr?
  (addr c-ptr-addr)
  (elem-type c-ptr-type))

(define-record-type <c-struct-ref>
  (make-c-struct-ref addr type)
  c-struct-ref?
  (addr c-struct-ref-addr)
  (type c-struct-ref-type))

(define-record-type <c-fn-ref>
  (make-c-fn-ref name)
  c-fn-ref?
  (name c-fn-ref-name))

;; Persistent Flat Slot-Addressed Store
(define-record-type <c-store>
  (make-c-store next mem prov)
  c-store?
  (next c-store-next)
  (mem c-store-mem)
  (prov c-store-prov))

;; Control-Flow Signals
(define-record-type <c-return>
  (make-c-return val)
  c-return?
  (val c-return-val))

(define-record-type <c-goto>
  (make-c-goto label)
  c-goto?
  (label c-goto-label))

;; Bit-Slice Provenance Records (for exact O(1) reverse bitfield reconstruction)
(define-record-type <c-prov-shr>
  (make-c-prov-shr base shift)
  c-prov-shr?
  (base c-prov-shr-base)
  (shift c-prov-shr-shift))

(define-record-type <c-prov-and-slice>
  (make-c-prov-and-slice base shift mask)
  c-prov-and-slice?
  (base c-prov-and-slice-base)
  (shift c-prov-and-slice-shift)
  (mask c-prov-and-slice-mask))

(define-record-type <c-prov-shl-slice>
  (make-c-prov-shl-slice base shift)
  c-prov-shl-slice?
  (base c-prov-shl-slice-base)
  (shift c-prov-shl-slice-shift))

;; Struct field layout descriptor
(define-record-type <c-field-info>
  (make-c-field-info slot-offset byte-offset type)
  c-field-info?
  (slot-offset c-field-slot-offset)
  (byte-offset c-field-byte-offset)
  (type c-field-type))

;; Reusable common type instances
(define c-ty-void (make-c-type-void))
(define c-ty-bool (make-c-type-int 1 #f))
(define c-ty-u8   (make-c-type-int 8 #f))
(define c-ty-s8   (make-c-type-int 8 #t))
(define c-ty-u16  (make-c-type-int 16 #f))
(define c-ty-s16  (make-c-type-int 16 #t))
(define c-ty-u32  (make-c-type-int 32 #f))
(define c-ty-s32  (make-c-type-int 32 #t))
(define c-ty-u64  (make-c-type-int 64 #f))
(define c-ty-s64  (make-c-type-int 64 #t))

;; ----------------------------------------------------------------------------
;; Basic list & string utilities
;; ----------------------------------------------------------------------------

(define (c-filter pred xs)
  (let loop ((xs xs) (acc '()))
    (cond
      ((null? xs) (reverse acc))
      ((pred (car xs)) (loop (cdr xs) (cons (car xs) acc)))
      (else (loop (cdr xs) acc)))))

(define (c-index-of pred xs)
  (let loop ((xs xs) (i 0))
    (cond
      ((null? xs) #f)
      ((pred (car xs)) i)
      (else (loop (cdr xs) (+ i 1))))))

(define (c-string-trim s)
  (let* ((n (string-length s))
         (start (let loop ((i 0))
                  (if (and (< i n) (char-whitespace? (string-ref s i)))
                      (loop (+ i 1))
                      i)))
         (end (let loop ((i n))
                (if (and (> i start) (char-whitespace? (string-ref s (- i 1))))
                    (loop (- i 1))
                    i))))
    (substring s start end)))

(define (c-string-prefix? prefix s)
  (let ((pn (string-length prefix)) (sn (string-length s)))
    (and (<= pn sn) (string=? prefix (substring s 0 pn)))))

(define (c-string-split-lines s)
  (let ((n (string-length s)))
    (let loop ((i 0) (start 0) (acc '()))
      (cond
        ((= i n)
         (reverse (cons (substring s start n) acc)))
        ((char=? (string-ref s i) #\newline)
         (let ((end (if (and (> i start) (char=? (string-ref s (- i 1)) #\return))
                        (- i 1)
                        i)))
           (loop (+ i 1) (+ i 1) (cons (substring s start end) acc))))
        (else (loop (+ i 1) start acc))))))

(define (c-string-join strs sep)
  (if (null? strs)
      ""
      (let loop ((rest (cdr strs)) (acc (car strs)))
        (if (null? rest)
            acc
            (loop (cdr rest) (string-append acc sep (car rest)))))))

(define (c-ident-start? ch)
  (or (char-alphabetic? ch) (char=? ch #\_)))

(define (c-ident-part? ch)
  (or (char-alphabetic? ch) (char-numeric? ch) (char=? ch #\_)))

(define (c-hex-digit ch)
  (cond
    ((and (char>=? ch #\0) (char<=? ch #\9)) (- (char->integer ch) (char->integer #\0)))
    ((and (char>=? ch #\a) (char<=? ch #\f)) (+ 10 (- (char->integer ch) (char->integer #\a))))
    ((and (char>=? ch #\A) (char<=? ch #\F)) (+ 10 (- (char->integer ch) (char->integer #\A))))
    (else #f)))

;; ----------------------------------------------------------------------------
;; Preprocessor: comments, line continuations, #define/#undef/#if/#ifdef
;; ----------------------------------------------------------------------------

(define (c-join-line-continuations s)
  (let ((n (string-length s))
        (out (open-output-string)))
    (let loop ((i 0))
      (cond
        ((>= i n) (get-output-string out))
        ((and (char=? (string-ref s i) #\\)
              (< (+ i 1) n)
              (char=? (string-ref s (+ i 1)) #\newline))
         (loop (+ i 2)))
        ((and (char=? (string-ref s i) #\\)
              (< (+ i 2) n)
              (char=? (string-ref s (+ i 1)) #\return)
              (char=? (string-ref s (+ i 2)) #\newline))
         (loop (+ i 3)))
        (else
         (write-char (string-ref s i) out)
         (loop (+ i 1)))))))

(define (c-strip-comments s)
  (let ((n (string-length s))
        (out (open-output-string)))
    (let loop ((i 0))
      (cond
        ((>= i n) (get-output-string out))
        ((char=? (string-ref s i) #\")
         (write-char #\" out)
         (let sloop ((j (+ i 1)))
           (cond
             ((>= j n) (loop j))
             ((and (char=? (string-ref s j) #\\) (< (+ j 1) n))
              (write-char #\\ out)
              (write-char (string-ref s (+ j 1)) out)
              (sloop (+ j 2)))
             ((char=? (string-ref s j) #\")
              (write-char #\" out)
              (loop (+ j 1)))
             (else
              (write-char (string-ref s j) out)
              (sloop (+ j 1))))))
        ((char=? (string-ref s i) #\')
         (write-char #\' out)
         (let cloop ((j (+ i 1)))
           (cond
             ((>= j n) (loop j))
             ((and (char=? (string-ref s j) #\\) (< (+ j 1) n))
              (write-char #\\ out)
              (write-char (string-ref s (+ j 1)) out)
              (cloop (+ j 2)))
             ((char=? (string-ref s j) #\')
              (write-char #\' out)
              (loop (+ j 1)))
             (else
              (write-char (string-ref s j) out)
              (cloop (+ j 1))))))
        ((and (char=? (string-ref s i) #\/)
              (< (+ i 1) n)
              (char=? (string-ref s (+ i 1)) #\/))
         (let skip ((j (+ i 2)))
           (if (or (>= j n) (char=? (string-ref s j) #\newline))
               (loop j)
               (skip (+ j 1)))))
        ((and (char=? (string-ref s i) #\/)
              (< (+ i 1) n)
              (char=? (string-ref s (+ i 1)) #\*))
         (write-char #\space out)
         (let skip ((j (+ i 2)))
           (cond
             ((>= j n) (loop j))
             ((and (char=? (string-ref s j) #\*)
                   (< (+ j 1) n)
                   (char=? (string-ref s (+ j 1)) #\/))
              (loop (+ j 2)))
             ((char=? (string-ref s j) #\newline)
              (write-char #\newline out)
              (skip (+ j 1)))
             (else (skip (+ j 1))))))
        (else
         (write-char (string-ref s i) out)
         (loop (+ i 1)))))))

(define c-default-macros
  (list
   (cons "NULL" (cons 'obj "0"))
   (cons "true" (cons 'obj "1"))
   (cons "false" (cons 'obj "0"))
   (cons "likely" (cons 'fn (cons '("x") "(x)")))
   (cons "unlikely" (cons 'fn (cons '("x") "(x)")))
   (cons "READ_ONCE" (cons 'fn (cons '("x") "(x)")))
   (cons "WRITE_ONCE" (cons 'fn (cons '("x" "v") "((x) = (v))")))
   (cons "barrier" (cons 'fn (cons '() "((void)0)")))))

(define (c-parse-macro-params str)
  (let ((trimmed (c-string-trim str)))
    (if (string=? trimmed "")
        '()
        (let ((n (string-length trimmed)))
          (let loop ((i 0) (start 0) (acc '()))
            (cond
              ((= i n)
               (reverse (cons (c-string-trim (substring trimmed start n)) acc)))
              ((char=? (string-ref trimmed i) #\,)
               (loop (+ i 1) (+ i 1) (cons (c-string-trim (substring trimmed start i)) acc)))
              (else (loop (+ i 1) start acc))))))))

(define (c-read-macro-call-args s open-idx)
  (let ((n (string-length s)))
    (let loop ((i (+ open-idx 1)) (depth 1) (start (+ open-idx 1)) (acc '()))
      (cond
        ((>= i n) #f)
        ((char=? (string-ref s i) #\")
         (let sloop ((j (+ i 1)))
           (cond
             ((>= j n) #f)
             ((and (char=? (string-ref s j) #\\) (< (+ j 1) n)) (sloop (+ j 2)))
             ((char=? (string-ref s j) #\") (loop (+ j 1) depth start acc))
             (else (sloop (+ j 1))))))
        ((char=? (string-ref s i) #\')
         (let cloop ((j (+ i 1)))
           (cond
             ((>= j n) #f)
             ((and (char=? (string-ref s j) #\\) (< (+ j 1) n)) (cloop (+ j 2)))
             ((char=? (string-ref s j) #\') (loop (+ j 1) depth start acc))
             (else (cloop (+ j 1))))))
        ((char=? (string-ref s i) #\()
         (loop (+ i 1) (+ depth 1) start acc))
        ((char=? (string-ref s i) #\))
         (if (= depth 1)
             (let ((last (c-string-trim (substring s start i))))
               (cons (if (and (null? acc) (string=? last ""))
                         '()
                         (reverse (cons last acc)))
                     (+ i 1)))
             (loop (+ i 1) (- depth 1) start acc)))
        ((and (= depth 1) (char=? (string-ref s i) #\,))
         (loop (+ i 1) depth (+ i 1) (cons (c-string-trim (substring s start i)) acc)))
        (else (loop (+ i 1) depth start acc))))))

(define (c-subst-macro-body body params args)
  (let ((bindings (let loop ((ps params) (as args) (acc '()))
                    (if (or (null? ps) (null? as))
                        acc
                        (loop (cdr ps) (cdr as) (cons (cons (car ps) (car as)) acc)))))
        (n (string-length body))
        (out (open-output-string)))
    (let loop ((i 0))
      (cond
        ((>= i n) (get-output-string out))
        ((char=? (string-ref body i) #\")
         (write-char #\" out)
         (let sloop ((j (+ i 1)))
           (cond
             ((>= j n) (loop j))
             ((and (char=? (string-ref body j) #\\) (< (+ j 1) n))
              (write-char #\\ out)
              (write-char (string-ref body (+ j 1)) out)
              (sloop (+ j 2)))
             ((char=? (string-ref body j) #\")
              (write-char #\" out)
              (loop (+ j 1)))
             (else
              (write-char (string-ref body j) out)
              (sloop (+ j 1))))))
        ((char=? (string-ref body i) #\')
         (write-char #\' out)
         (let cloop ((j (+ i 1)))
           (cond
             ((>= j n) (loop j))
             ((and (char=? (string-ref body j) #\\) (< (+ j 1) n))
              (write-char #\\ out)
              (write-char (string-ref body (+ j 1)) out)
              (cloop (+ j 2)))
             ((char=? (string-ref body j) #\')
              (write-char #\' out)
              (loop (+ j 1)))
             (else
              (write-char (string-ref body j) out)
              (cloop (+ j 1))))))
        ((c-ident-start? (string-ref body i))
         (let iloop ((j (+ i 1)))
           (if (and (< j n) (c-ident-part? (string-ref body j)))
               (iloop (+ j 1))
               (let* ((name (substring body i j))
                      (hit (assoc name bindings)))
                 (display (if hit (cdr hit) name) out)
                 (loop j)))))
        (else
         (write-char (string-ref body i) out)
         (loop (+ i 1)))))))

(define (c-expand-macros-once line macros disabled)
  (let ((n (string-length line))
        (out (open-output-string))
        (changed #f))
    (let loop ((i 0))
      (cond
        ((>= i n) (cons (get-output-string out) changed))
        ((char=? (string-ref line i) #\")
         (write-char #\" out)
         (let sloop ((j (+ i 1)))
           (cond
             ((>= j n) (loop j))
             ((and (char=? (string-ref line j) #\\) (< (+ j 1) n))
              (write-char #\\ out)
              (write-char (string-ref line (+ j 1)) out)
              (sloop (+ j 2)))
             ((char=? (string-ref line j) #\")
              (write-char #\" out)
              (loop (+ j 1)))
             (else
              (write-char (string-ref line j) out)
              (sloop (+ j 1))))))
        ((char=? (string-ref line i) #\')
         (write-char #\' out)
         (let cloop ((j (+ i 1)))
           (cond
             ((>= j n) (loop j))
             ((and (char=? (string-ref line j) #\\) (< (+ j 1) n))
              (write-char #\\ out)
              (write-char (string-ref line (+ j 1)) out)
              (cloop (+ j 2)))
             ((char=? (string-ref line j) #\')
              (write-char #\' out)
              (loop (+ j 1)))
             (else
              (write-char (string-ref line j) out)
              (cloop (+ j 1))))))
        ((c-ident-start? (string-ref line i))
         (let iloop ((j (+ i 1)))
           (if (and (< j n) (c-ident-part? (string-ref line j)))
               (iloop (+ j 1))
               (let* ((name (substring line i j))
                      (entry (and (not (member name disabled)) (assoc name macros))))
                 (cond
                   ((not entry)
                    (display name out)
                    (loop j))
                   ((eq? (cadr entry) 'obj)
                    (set! changed #t)
                    (display (cddr entry) out)
                    (loop j))
                   ((eq? (cadr entry) 'fn)
                    (let skip ((k j))
                      (if (and (< k n) (char-whitespace? (string-ref line k)))
                          (skip (+ k 1))
                          (if (and (< k n) (char=? (string-ref line k) #\())
                              (let ((parsed (c-read-macro-call-args line k)))
                                (if parsed
                                    (let* ((params (car (cddr entry)))
                                           (body (cdr (cddr entry)))
                                           (args (car parsed))
                                           (next (cdr parsed))
                                           (expanded (c-subst-macro-body body params args)))
                                      (set! changed #t)
                                      (display expanded out)
                                      (loop next))
                                    (begin (display name out) (loop j))))
                              (begin (display name out) (loop j))))))
                   (else (display name out) (loop j)))))))
        (else
         (write-char (string-ref line i) out)
         (loop (+ i 1)))))))

(define (c-expand-macros line macros)
  (let loop ((cur line) (iters 0))
    (if (>= iters 16)
        cur
        (let ((res (c-expand-macros-once cur macros '())))
          (if (cdr res)
              (loop (car res) (+ iters 1))
              (car res))))))

(define (c-pp-eval-if expr macros)
  (let ((trimmed (c-string-trim expr)))
    (cond
      ((c-string-prefix? "defined(" trimmed)
       (let* ((end (let loop ((i 8))
                     (if (or (>= i (string-length trimmed))
                             (char=? (string-ref trimmed i) #\)))
                         i (loop (+ i 1)))))
              (name (c-string-trim (substring trimmed 8 end))))
         (if (assoc name macros) #t #f)))
      ((c-string-prefix? "!defined(" trimmed)
       (not (c-pp-eval-if (substring trimmed 1 (string-length trimmed)) macros)))
      (else
       (let* ((expanded (c-string-trim (c-expand-macros trimmed macros)))
              (num (string->number expanded)))
         (and num (not (= num 0))))))))

(define (c-preprocess source)
  (let* ((clean (c-strip-comments (c-join-line-continuations source)))
         (lines (c-string-split-lines clean)))
    (let loop ((lines lines) (macros c-default-macros) (cond-stack '()) (out '()))
      (define (active?)
        (let check ((st cond-stack))
          (or (null? st) (and (caar st) (check (cdr st))))))
      (if (null? lines)
          (c-string-join (reverse out) "\n")
          (let* ((line (car lines))
                 (trimmed (c-string-trim line)))
            (if (and (> (string-length trimmed) 0)
                     (char=? (string-ref trimmed 0) #\#))
                (let* ((rest (c-string-trim (substring trimmed 1 (string-length trimmed))))
                       (sp (let find ((i 0))
                             (if (or (>= i (string-length rest))
                                     (char-whitespace? (string-ref rest i)))
                                 i (find (+ i 1)))))
                       (dir (substring rest 0 sp))
                       (arg (c-string-trim (substring rest sp (string-length rest)))))
                  (cond
                    ((string=? dir "ifdef")
                     (let ((hit (and (active?) (if (assoc arg macros) #t #f))))
                       (loop (cdr lines) macros (cons (cons hit hit) cond-stack) out)))
                    ((string=? dir "ifndef")
                     (let ((hit (and (active?) (not (assoc arg macros)))))
                       (loop (cdr lines) macros (cons (cons hit hit) cond-stack) out)))
                    ((string=? dir "if")
                     (let ((hit (and (active?) (c-pp-eval-if arg macros))))
                       (loop (cdr lines) macros (cons (cons hit hit) cond-stack) out)))
                    ((string=? dir "elif")
                     (let* ((top (car cond-stack))
                            (parent-active (let check ((st (cdr cond-stack)))
                                             (or (null? st) (and (caar st) (check (cdr st))))))
                            (already-done (cdr top))
                            (hit (and parent-active (not already-done) (c-pp-eval-if arg macros))))
                       (loop (cdr lines) macros
                             (cons (cons hit (or already-done hit)) (cdr cond-stack)) out)))
                    ((string=? dir "else")
                     (let* ((top (car cond-stack))
                            (parent-active (let check ((st (cdr cond-stack)))
                                             (or (null? st) (and (caar st) (check (cdr st))))))
                            (already-done (cdr top))
                            (hit (and parent-active (not already-done))))
                       (loop (cdr lines) macros
                             (cons (cons hit #t) (cdr cond-stack)) out)))
                    ((string=? dir "endif")
                     (loop (cdr lines) macros
                           (if (null? cond-stack) '() (cdr cond-stack)) out))
                    ((not (active?))
                     (loop (cdr lines) macros cond-stack out))
                    ((string=? dir "undef")
                     (loop (cdr lines)
                           (c-filter (lambda (m) (not (string=? (car m) arg))) macros)
                           cond-stack out))
                    ((string=? dir "define")
                     (let* ((an (string-length arg))
                            (end-name (let find ((i 0))
                                        (if (and (< i an) (c-ident-part? (string-ref arg i)))
                                            (find (+ i 1)) i)))
                            (mname (substring arg 0 end-name)))
                       (if (and (< end-name an) (char=? (string-ref arg end-name) #\())
                           (let* ((close (let find ((i (+ end-name 1)))
                                           (if (or (>= i an) (char=? (string-ref arg i) #\)))
                                               i (find (+ i 1)))))
                                  (params (c-parse-macro-params (substring arg (+ end-name 1) close)))
                                  (body (if (< (+ close 1) an)
                                            (c-string-trim (substring arg (+ close 1) an))
                                            "")))
                             (loop (cdr lines)
                                   (cons (cons mname (cons 'fn (cons params body)))
                                         (c-filter (lambda (m) (not (string=? (car m) mname))) macros))
                                   cond-stack out))
                           (let ((body (if (< end-name an)
                                           (c-string-trim (substring arg end-name an))
                                           "1")))
                             (loop (cdr lines)
                                   (cons (cons mname (cons 'obj body))
                                         (c-filter (lambda (m) (not (string=? (car m) mname))) macros))
                                   cond-stack out)))))
                    (else
                     (loop (cdr lines) macros cond-stack out))))
                (if (active?)
                    (loop (cdr lines) macros cond-stack (cons (c-expand-macros line macros) out))
                    (loop (cdr lines) macros cond-stack out))))))))

;; ----------------------------------------------------------------------------
;; Lexer
;; ----------------------------------------------------------------------------

(define c-keywords
  '("void" "bool" "_Bool" "char" "short" "int" "long" "signed" "unsigned"
    "static" "inline" "__inline" "__inline__" "__always_inline" "noinline"
    "const" "volatile" "extern" "register" "restrict" "auto"
    "typedef" "struct" "union" "enum" "sizeof" "offsetof" "container_of"
    "if" "else" "while" "do" "for" "switch" "case" "default"
    "break" "continue" "return" "goto"
    "__attribute__" "__user" "__kernel" "__iomem" "__init" "__exit"
    "__must_check" "__force" "__bitwise" "__packed" "__aligned"
    "asmlinkage" "noinstr"))

(define (c-parse-int-literal s start)
  (let ((n (string-length s)))
    (define (skip-suffix i)
      (if (and (< i n)
               (memv (char-downcase (string-ref s i)) '(#\u #\l)))
          (skip-suffix (+ i 1))
          i))
    (cond
      ((and (< (+ start 1) n)
            (char=? (string-ref s start) #\0)
            (memv (string-ref s (+ start 1)) '(#\x #\X)))
       (let loop ((i (+ start 2)) (acc 0))
         (let ((d (and (< i n) (c-hex-digit (string-ref s i)))))
           (if d
               (loop (+ i 1) (+ (* acc 16) d))
               (cons acc (skip-suffix i))))))
      ((and (< (+ start 1) n)
            (char=? (string-ref s start) #\0)
            (memv (string-ref s (+ start 1)) '(#\b #\B)))
       (let loop ((i (+ start 2)) (acc 0))
         (if (and (< i n) (memv (string-ref s i) '(#\0 #\1)))
             (loop (+ i 1) (+ (* acc 2) (if (char=? (string-ref s i) #\1) 1 0)))
             (cons acc (skip-suffix i)))))
      ((and (char=? (string-ref s start) #\0)
            (< (+ start 1) n)
            (char>=? (string-ref s (+ start 1)) #\0)
            (char<=? (string-ref s (+ start 1)) #\7))
       (let loop ((i (+ start 1)) (acc 0))
         (if (and (< i n)
                  (char>=? (string-ref s i) #\0)
                  (char<=? (string-ref s i) #\7))
             (loop (+ i 1) (+ (* acc 8) (- (char->integer (string-ref s i)) (char->integer #\0))))
             (cons acc (skip-suffix i)))))
      (else
       (let loop ((i start) (acc 0))
         (if (and (< i n) (char-numeric? (string-ref s i)))
             (loop (+ i 1) (+ (* acc 10) (- (char->integer (string-ref s i)) (char->integer #\0))))
             (cons acc (skip-suffix i))))))))

(define (c-read-escape s i)
  (let ((ch (string-ref s i)))
    (case ch
      ((#\n) (cons #\newline (+ i 1)))
      ((#\r) (cons #\return (+ i 1)))
      ((#\t) (cons #\tab (+ i 1)))
      ((#\0) (cons (integer->char 0) (+ i 1)))
      ((#\\) (cons #\\ (+ i 1)))
      ((#\") (cons #\" (+ i 1)))
      ((#\') (cons #\' (+ i 1)))
      ((#\x)
       (let ((d1 (and (< (+ i 1) (string-length s)) (c-hex-digit (string-ref s (+ i 1)))))
             (d2 (and (< (+ i 2) (string-length s)) (c-hex-digit (string-ref s (+ i 2))))))
         (cond
           ((and d1 d2) (cons (integer->char (+ (* d1 16) d2)) (+ i 3)))
           (d1 (cons (integer->char d1) (+ i 2)))
           (else (cons #\x (+ i 1))))))
      (else (cons ch (+ i 1))))))

(define (c-tokenize source)
  (let* ((s (c-preprocess source))
         (n (string-length s)))
    (let loop ((i 0) (tokens '()))
      (cond
        ((>= i n) (reverse (cons (cons 'eof #f) tokens)))
        ((char-whitespace? (string-ref s i)) (loop (+ i 1) tokens))
        ((char-numeric? (string-ref s i))
         (let ((res (c-parse-int-literal s i)))
           (loop (cdr res) (cons (cons 'int (car res)) tokens))))
        ((char=? (string-ref s i) #\')
         (let* ((next (if (and (< (+ i 1) n) (char=? (string-ref s (+ i 1)) #\\))
                          (c-read-escape s (+ i 2))
                          (cons (string-ref s (+ i 1)) (+ i 2))))
                (ch (car next))
                (after (cdr next)))
           (if (and (< after n) (char=? (string-ref s after) #\'))
               (loop (+ after 1) (cons (cons 'int (char->integer ch)) tokens))
               (error "c-tokenize: unterminated char literal"))))
        ((char=? (string-ref s i) #\")
         (let ((out (open-output-string)))
           (let sloop ((j (+ i 1)))
             (cond
               ((>= j n) (error "c-tokenize: unterminated string literal"))
               ((char=? (string-ref s j) #\")
                (let ((str (get-output-string out)))
                  (if (and (pair? tokens) (eq? (caar tokens) 'str))
                      (loop (+ j 1) (cons (cons 'str (string-append (cdar tokens) str)) (cdr tokens)))
                      (loop (+ j 1) (cons (cons 'str str) tokens)))))
               ((char=? (string-ref s j) #\\)
                (let ((esc (c-read-escape s (+ j 1))))
                  (write-char (car esc) out)
                  (sloop (cdr esc))))
               (else
                (write-char (string-ref s j) out)
                (sloop (+ j 1)))))))
        ((c-ident-start? (string-ref s i))
         (let iloop ((j (+ i 1)))
           (if (and (< j n) (c-ident-part? (string-ref s j)))
               (iloop (+ j 1))
               (let ((word (substring s i j)))
                 (if (member word c-keywords)
                     (loop j (cons (cons 'kw (string->symbol word)) tokens))
                     (loop j (cons (cons 'ident (string->symbol word)) tokens)))))))
        ((and (<= (+ i 3) n)
              (member (substring s i (+ i 3)) '("<<=" ">>=" "...")))
         (loop (+ i 3) (cons (cons 'op (string->symbol (substring s i (+ i 3)))) tokens)))
        ((and (<= (+ i 2) n)
              (member (substring s i (+ i 2))
                      '("->" "++" "--" "<<" ">>" "<=" ">=" "==" "!=" "&&" "||"
                        "+=" "-=" "*=" "/=" "%=" "&=" "|=" "^=")))
         (loop (+ i 2) (cons (cons 'op (string->symbol (substring s i (+ i 2)))) tokens)))
        (else
         (let ((ch (string-ref s i)))
           (loop (+ i 1) (cons (cons 'op (string->symbol (string ch))) tokens))))))))

;; ----------------------------------------------------------------------------
;; Built-in C / Linux kernel integer typedefs
;; ----------------------------------------------------------------------------

(define c-builtin-typedefs
  (list
   (cons 'bool c-ty-bool)
   (cons '_Bool c-ty-bool)
   (cons 'u8 c-ty-u8)
   (cons '__u8 c-ty-u8)
   (cons 'uint8_t c-ty-u8)
   (cons 's8 c-ty-s8)
   (cons '__s8 c-ty-s8)
   (cons 'int8_t c-ty-s8)
   (cons 'u16 c-ty-u16)
   (cons '__u16 c-ty-u16)
   (cons 'uint16_t c-ty-u16)
   (cons 's16 c-ty-s16)
   (cons '__s16 c-ty-s16)
   (cons 'int16_t c-ty-s16)
   (cons 'umode_t c-ty-u16)
   (cons 'u32 c-ty-u32)
   (cons '__u32 c-ty-u32)
   (cons 'uint32_t c-ty-u32)
   (cons 's32 c-ty-s32)
   (cons '__s32 c-ty-s32)
   (cons 'int32_t c-ty-s32)
   (cons 'gfp_t c-ty-u32)
   (cons 'fmode_t c-ty-u32)
   (cons 'uid_t c-ty-u32)
   (cons 'gid_t c-ty-u32)
   (cons 'pid_t c-ty-s32)
   (cons 'dev_t c-ty-u32)
   (cons 'u64 c-ty-u64)
   (cons '__u64 c-ty-u64)
   (cons 'uint64_t c-ty-u64)
   (cons 's64 c-ty-s64)
   (cons '__s64 c-ty-s64)
   (cons 'int64_t c-ty-s64)
   (cons 'size_t c-ty-u64)
   (cons 'ssize_t c-ty-s64)
   (cons 'ptrdiff_t c-ty-s64)
   (cons 'uintptr_t c-ty-u64)
   (cons 'intptr_t c-ty-s64)
   (cons 'loff_t c-ty-s64)
   (cons 'phys_addr_t c-ty-u64)
   (cons 'dma_addr_t c-ty-u64)
   (cons 'sector_t c-ty-u64)
   (cons 'pgoff_t c-ty-u64)
   (cons 'pteval_t c-ty-u64)
   (cons 'pgdval_t c-ty-u64)
   (cons 'pudval_t c-ty-u64)
   (cons 'pmdval_t c-ty-u64)
   (cons 'vm_flags_t c-ty-u64)
   (cons 'atomic_t c-ty-s32)))

(define c-storage-and-qual-kws
  '(static inline __inline __inline__ __always_inline noinline
    const volatile extern register restrict auto
    __user __kernel __iomem __init __exit __must_check __force __bitwise
    __packed __aligned asmlinkage noinstr))

(define c-type-start-kws
  '(void bool _Bool char short int long signed unsigned struct union enum))

;; ----------------------------------------------------------------------------
;; Recursive-Descent C Parser
;; ----------------------------------------------------------------------------

(define (c-parse source)
  (let* ((toks (list->vector (c-tokenize source)))
         (len (vector-length toks))
         (pos 0)
         (typedefs c-builtin-typedefs)
         (structs '())
         (unions '())
         (enums '())
         (globals '())
         (functions '())
         (anon-counter 0))

    (define (fresh-anon prefix)
      (set! anon-counter (+ anon-counter 1))
      (string->symbol (string-append prefix (number->string anon-counter))))

    (define (peek) (if (< pos len) (vector-ref toks pos) '(eof . #f)))
    (define (peek-at offset)
      (let ((idx (+ pos offset)))
        (if (< idx len) (vector-ref toks idx) '(eof . #f))))
    (define (advance!)
      (let ((t (peek)))
        (set! pos (+ pos 1))
        t))
    (define (at-op? sym)
      (let ((t (peek))) (and (eq? (car t) 'op) (eq? (cdr t) sym))))
    (define (at-kw? sym)
      (let ((t (peek))) (and (eq? (car t) 'kw) (eq? (cdr t) sym))))
    (define (match-op! sym)
      (if (at-op? sym) (begin (advance!) #t) #f))
    (define (match-kw! sym)
      (if (at-kw? sym) (begin (advance!) #t) #f))
    (define (expect-op! sym)
      (if (at-op? sym)
          (advance!)
          (error "c-parse: expected operator" sym (peek) pos)))
    (define (expect-kw! sym)
      (if (at-kw? sym)
          (advance!)
          (error "c-parse: expected keyword" sym (peek) pos)))
    (define (expect-ident!)
      (let ((t (peek)))
        (if (eq? (car t) 'ident)
            (begin (advance!) (cdr t))
            (error "c-parse: expected identifier" t pos))))

    (define (skip-attributes!)
      (let loop ()
        (cond
          ((match-kw! '__attribute__)
           (when (match-op! '|(|)
             (let skip ((d 1))
               (when (> d 0)
                 (cond
                   ((eq? (car (peek)) 'eof) (error "c-parse: unterminated __attribute__"))
                   ((match-op! '|(|) (skip (+ d 1)))
                   ((match-op! '|)|) (skip (- d 1)))
                   (else (advance!) (skip d))))))
           (loop))
          ((and (eq? (car (peek)) 'kw) (memq (cdr (peek)) c-storage-and-qual-kws))
           (advance!)
           (loop)))))

    (define (is-type-start? tok)
      (or (and (eq? (car tok) 'kw)
               (or (memq (cdr tok) c-type-start-kws)
                   (memq (cdr tok) c-storage-and-qual-kws)
                   (eq? (cdr tok) '__attribute__)))
          (and (eq? (car tok) 'ident)
               (assq (cdr tok) typedefs))))

    (define (eval-const-expr expr)
      (case (car expr)
        ((lit) (cadr expr))
        ((var)
         (let ((hit (assq (cadr expr) enums)))
           (if hit (cdr hit) (error "c-parse: non-constant identifier in const expr" (cadr expr)))))
        ((unop)
         (let ((op (cadr expr)) (v (eval-const-expr (caddr expr))))
           (case op
             ((-) (- v))
             ((+) v)
             ((~) (bitwise-not v))
             ((!) (if (= v 0) 1 0))
             (else (error "c-parse: unsupported const unop" op)))))
        ((binop)
         (let ((op (cadr expr))
               (a (eval-const-expr (caddr expr)))
               (b (eval-const-expr (cadddr expr))))
           (case op
             ((+) (+ a b))
             ((-) (- a b))
             ((*) (* a b))
             ((/) (truncate-quotient a b))
             ((%) (truncate-remainder a b))
             ((<<) (arithmetic-shift a b))
             ((>>) (arithmetic-shift a (- b)))
             ((&) (bitwise-and a b))
             ((|\||) (bitwise-ior a b))
             ((^) (bitwise-xor a b))
             ((==) (if (= a b) 1 0))
             ((!=) (if (= a b) 0 1))
             ((<) (if (< a b) 1 0))
             ((<=) (if (<= a b) 1 0))
             ((>) (if (> a b) 1 0))
             ((>=) (if (>= a b) 1 0))
             ((&&) (if (and (not (= a 0)) (not (= b 0))) 1 0))
             ((|\|\||) (if (or (not (= a 0)) (not (= b 0))) 1 0))
             (else (error "c-parse: unsupported const binop" op)))))
        ((ternary)
         (if (not (= (eval-const-expr (cadr expr)) 0))
             (eval-const-expr (caddr expr))
             (eval-const-expr (cadddr expr))))
        ((cast) (eval-const-expr (caddr expr)))
        ((sizeof-type) (c-type-byte-size (cadr expr) structs unions))
        ((offsetof)
         (c-field-byte-offset
          (c-struct-field-info (c-struct-tag (cadr expr)) (caddr expr) structs unions)))
        (else (error "c-parse: unsupported constant expression" expr))))

    (define (parse-struct-or-union! kind)
      (let ((tag (if (eq? (car (peek)) 'ident)
                     (cdr (advance!))
                     (fresh-anon (if (eq? kind 'struct) "__anon_struct_" "__anon_union_")))))
        (when (match-op! '|{|)
          (let ((fields '()))
            (let fload ()
              (unless (match-op! '|}|)
                (skip-attributes!)
                (let ((base (parse-base-type!)))
                  (let decl-loop ()
                    (let* ((decl (parse-declarator! base #f))
                           (fname (car decl))
                           (ftype (cdr decl)))
                      (when (match-op! ':)
                        (parse-assign-expr!))
                      (set! fields (append fields (list (cons fname ftype))))
                      (when (match-op! '|,|)
                        (decl-loop))))
                  (expect-op! '|;|))
                (fload)))
            (if (eq? kind 'struct)
                (set! structs (cons (cons tag fields)
                                    (c-filter (lambda (s) (not (eq? (car s) tag))) structs)))
                (set! unions (cons (cons tag fields)
                                   (c-filter (lambda (u) (not (eq? (car u) tag))) unions))))))
        (if (eq? kind 'struct)
            (make-c-type-struct tag)
            (make-c-type-union tag))))

    (define (parse-enum!)
      (let ((tag (if (eq? (car (peek)) 'ident) (cdr (advance!)) (fresh-anon "__anon_enum_"))))
        (when (match-op! '|{|)
          (let loop ((next-val 0))
            (unless (match-op! '|}|)
              (let* ((ename (expect-ident!))
                     (val (if (match-op! '=)
                              (eval-const-expr (parse-assign-expr!))
                              next-val)))
                (set! enums (cons (cons ename val) enums))
                (match-op! '|,|)
                (loop (+ val 1))))))
        (make-c-type-enum tag)))

    (define (parse-base-type!)
      (skip-attributes!)
      (cond
        ((match-kw! 'struct) (parse-struct-or-union! 'struct))
        ((match-kw! 'union) (parse-struct-or-union! 'union))
        ((match-kw! 'enum) (parse-enum!))
        ((match-kw! 'void) c-ty-void)
        ((or (match-kw! 'bool) (match-kw! '_Bool)) c-ty-bool)
        ((and (eq? (car (peek)) 'ident) (assq (cdr (peek)) typedefs))
         (let ((entry (assq (cdr (advance!)) typedefs)))
           (skip-attributes!)
           (cdr entry)))
        (else
         (let loop ((signed? #t) (saw-sign #f) (size #f) (longs 0) (saw-any #f))
           (skip-attributes!)
           (cond
             ((match-kw! 'unsigned) (loop #f #t size longs #t))
             ((match-kw! 'signed) (loop #t #t size longs #t))
             ((match-kw! 'char) (loop signed? saw-sign 8 longs #t))
             ((match-kw! 'short) (loop signed? saw-sign 16 longs #t))
             ((match-kw! 'int) (loop signed? saw-sign (or size 32) longs #t))
             ((match-kw! 'long) (loop signed? saw-sign 64 (+ longs 1) #t))
             (else
              (if saw-any
                  (make-c-type-int (or size (if (> longs 0) 64 32)) signed?)
                  (error "c-parse: expected type specifier" (peek) pos))))))))

    (define (parse-pointer-stars! type)
      (skip-attributes!)
      (if (match-op! '*)
          (begin
            (skip-attributes!)
            (parse-pointer-stars! (make-c-type-ptr type)))
          type))

    (define (parse-array-suffixes! type)
      (if (match-op! '|[|)
          (let ((arr-len (if (at-op? '|]|)
                             #f
                             (eval-const-expr (parse-expr!)))))
            (expect-op! '|]|)
            (make-c-type-array (parse-array-suffixes! type) arr-len))
          type))

    (define (parse-declarator! base-type allow-abstract?)
      (let* ((t1 (parse-pointer-stars! base-type))
             (name (cond
                     ((eq? (car (peek)) 'ident) (cdr (advance!)))
                     (allow-abstract? #f)
                     (else (error "c-parse: expected declarator name" (peek) pos))))
             (t2 (parse-array-suffixes! t1)))
        (skip-attributes!)
        (cons name t2)))

    (define (parse-type-name!)
      (let* ((base (parse-base-type!))
             (t1 (parse-pointer-stars! base)))
        (parse-array-suffixes! t1)))

    (define (parse-initializer!)
      (if (match-op! '|{|)
          (let loop ((items '()))
            (if (match-op! '|}|)
                (list 'init-list (reverse items))
                (let ((item
                       (cond
                         ((match-op! '|.|)
                          (let ((fname (expect-ident!)))
                            (expect-op! '=)
                            (list 'designator-field fname (parse-initializer!))))
                         ((match-op! '|[|)
                          (let ((idx (eval-const-expr (parse-expr!))))
                            (expect-op! '|]|)
                            (expect-op! '=)
                            (list 'designator-index idx (parse-initializer!))))
                         (else
                          (list 'init-elem (parse-initializer!))))))
                  (match-op! '|,|)
                  (loop (cons item items)))))
          (parse-assign-expr!)))

    ;; ---- Expressions (C operator precedence) ----

    (define (parse-expr!)
      (let ((first (parse-assign-expr!)))
        (let loop ((acc first))
          (if (match-op! '|,|)
              (loop (list 'comma acc (parse-assign-expr!)))
              acc))))

    (define c-assign-ops '(= += -= *= /= %= &= |\|=| ^= <<= >>=))

    (define (parse-assign-expr!)
      (let ((lhs (parse-ternary-expr!)))
        (if (and (eq? (car (peek)) 'op) (memq (cdr (peek)) c-assign-ops))
            (let ((op (cdr (advance!))))
              (list 'assign op lhs (parse-assign-expr!)))
            lhs)))

    (define (parse-ternary-expr!)
      (let ((cond-e (parse-logor-expr!)))
        (if (match-op! '?)
            (let ((then-e (parse-expr!)))
              (expect-op! ':)
              (list 'ternary cond-e then-e (parse-ternary-expr!)))
            cond-e)))

    (define (parse-left-binop sub ops)
      (let ((first (sub)))
        (let loop ((acc first))
          (if (and (eq? (car (peek)) 'op) (memq (cdr (peek)) ops))
              (let ((op (cdr (advance!))))
                (loop (list 'binop op acc (sub))))
              acc))))

    (define (parse-logor-expr!) (parse-left-binop parse-logand-expr! '(|\|\||)))
    (define (parse-logand-expr!) (parse-left-binop parse-bitor-expr! '(&&)))
    (define (parse-bitor-expr!) (parse-left-binop parse-bitxor-expr! '(|\||)))
    (define (parse-bitxor-expr!) (parse-left-binop parse-bitand-expr! '(^)))
    (define (parse-bitand-expr!) (parse-left-binop parse-eq-expr! '(&)))
    (define (parse-eq-expr!) (parse-left-binop parse-rel-expr! '(== !=)))
    (define (parse-rel-expr!) (parse-left-binop parse-shift-expr! '(< <= > >=)))
    (define (parse-shift-expr!) (parse-left-binop parse-add-expr! '(<< >>)))
    (define (parse-add-expr!) (parse-left-binop parse-mul-expr! '(+ -)))
    (define (parse-mul-expr!) (parse-left-binop parse-unary-expr! '(* / %)))

    (define (parse-unary-expr!)
      (cond
        ((match-op! '++) (list 'pre-inc '++ (parse-unary-expr!)))
        ((match-op! '--) (list 'pre-inc '-- (parse-unary-expr!)))
        ((match-op! '&) (list 'addr-of (parse-unary-expr!)))
        ((match-op! '*) (list 'deref (parse-unary-expr!)))
        ((match-op! '+) (list 'unop '+ (parse-unary-expr!)))
        ((match-op! '-) (list 'unop '- (parse-unary-expr!)))
        ((match-op! '~) (list 'unop '~ (parse-unary-expr!)))
        ((match-op! '!) (list 'unop '! (parse-unary-expr!)))
        ((match-kw! 'sizeof)
         (if (and (at-op? '|(|) (is-type-start? (peek-at 1)))
             (begin
               (expect-op! '|(|)
               (let ((ty (parse-type-name!)))
                 (expect-op! '|)|)
                 (list 'sizeof-type ty)))
             (list 'sizeof-expr (parse-unary-expr!))))
        ((match-kw! 'offsetof)
         (expect-op! '|(|)
         (let ((ty (parse-type-name!)))
           (expect-op! '|,|)
           (let ((member (expect-ident!)))
             (expect-op! '|)|)
             (list 'offsetof ty member))))
        ((match-kw! 'container_of)
         (expect-op! '|(|)
         (let ((ptr-e (parse-assign-expr!)))
           (expect-op! '|,|)
           (let ((ty (parse-type-name!)))
             (expect-op! '|,|)
             (let ((member (expect-ident!)))
               (expect-op! '|)|)
               (list 'container-of ptr-e ty member)))))
        ((and (at-op? '|(|) (is-type-start? (peek-at 1)))
         (expect-op! '|(|)
         (let ((ty (parse-type-name!)))
           (expect-op! '|)|)
           (if (at-op? '|{|)
               (list 'compound-lit ty (parse-initializer!))
               (list 'cast ty (parse-unary-expr!)))))
        (else (parse-postfix-expr!))))

    (define (parse-postfix-expr!)
      (let ((base (parse-primary-expr!)))
        (let loop ((acc base))
          (cond
            ((match-op! '|[|)
             (let ((idx (parse-expr!)))
               (expect-op! '|]|)
               (loop (list 'index acc idx))))
            ((match-op! '|(|)
             (let ((args (let aloop ((as '()))
                           (if (match-op! '|)|)
                               (reverse as)
                               (let ((a (parse-assign-expr!)))
                                 (match-op! '|,|)
                                 (aloop (cons a as)))))))
               (loop (list 'call acc args))))
            ((match-op! '|.|)
             (loop (list 'field acc (expect-ident!))))
            ((match-op! '->)
             (loop (list 'ptr-field acc (expect-ident!))))
            ((match-op! '++) (loop (list 'post-inc '++ acc)))
            ((match-op! '--) (loop (list 'post-inc '-- acc)))
            (else acc)))))

    (define (parse-primary-expr!)
      (let ((t (peek)))
        (cond
          ((eq? (car t) 'int) (advance!) (list 'lit (cdr t)))
          ((eq? (car t) 'str) (advance!) (list 'str (cdr t)))
          ((match-op! '?) (list 'sym-input))
          ((eq? (car t) 'ident)
           (advance!)
           (let ((name (cdr t)))
             (cond
               ((or (eq? name 'sym_input) (eq? name '__sym_input))
                (when (match-op! '|(|) (expect-op! '|)|))
                (list 'sym-input))
               (else (list 'var name)))))
          ((match-op! '|(|)
           (let ((e (parse-expr!)))
             (expect-op! '|)|)
             e))
          (else (error "c-parse: unexpected token in expression" t pos)))))

    ;; ---- Statements ----

    (define (parse-block!)
      (expect-op! '|{|)
      (let loop ((stmts '()))
        (if (match-op! '|}|)
            (list 'block (reverse stmts))
            (loop (cons (parse-stmt-or-decl!) stmts)))))

    (define (parse-local-decls!)
      (let ((base (parse-base-type!)))
        (let loop ((decls '()))
          (let* ((d (parse-declarator! base #f))
                 (name (car d))
                 (ty (cdr d))
                 (init (if (match-op! '=) (parse-initializer!) #f)))
            (let ((next (cons (list 'decl name ty init) decls)))
              (if (match-op! '|,|)
                  (loop next)
                  (begin
                    (expect-op! '|;|)
                    (if (null? (cdr next))
                        (car next)
                        (list 'decls (reverse next))))))))))

    (define (parse-stmt-or-decl!)
      (skip-attributes!)
      (cond
        ((and (eq? (car (peek)) 'ident)
              (eq? (car (peek-at 1)) 'op)
              (eq? (cdr (peek-at 1)) ':))
         (let ((lbl (cdr (advance!))))
           (expect-op! ':)
           (list 'label lbl (if (at-op? '|}|) '(empty) (parse-stmt-or-decl!)))))
        ((is-type-start? (peek))
         (parse-local-decls!))
        (else (parse-stmt!))))

    (define (parse-stmt!)
      (skip-attributes!)
      (cond
        ((at-op? '|{|) (parse-block!))
        ((match-op! '|;|) '(empty))
        ((match-kw! 'if)
         (expect-op! '|(|)
         (let ((c (parse-expr!)))
           (expect-op! '|)|)
           (let ((t (parse-stmt!))
                 (e (if (match-kw! 'else) (parse-stmt!) #f)))
             (list 'if c t e))))
        ((match-kw! 'while)
         (expect-op! '|(|)
         (let ((c (parse-expr!)))
           (expect-op! '|)|)
           (list 'while c (parse-stmt!))))
        ((match-kw! 'do)
         (let ((body (parse-stmt!)))
           (expect-kw! 'while)
           (expect-op! '|(|)
           (let ((c (parse-expr!)))
             (expect-op! '|)|)
             (expect-op! '|;|)
             (list 'do-while body c))))
        ((match-kw! 'for)
         (expect-op! '|(|)
         (let* ((init (cond
                        ((match-op! '|;|) #f)
                        ((is-type-start? (peek)) (parse-local-decls!))
                        (else (let ((e (parse-expr!))) (expect-op! '|;|) (list 'expr e)))))
                (cond-e (if (match-op! '|;|) #f (let ((e (parse-expr!))) (expect-op! '|;|) e)))
                (step (if (match-op! '|)|) #f (let ((e (parse-expr!))) (expect-op! '|)|) e)))
                (body (parse-stmt!)))
           (list 'for init cond-e step body)))
        ((match-kw! 'switch)
         (expect-op! '|(|)
         (let ((scrutinee (parse-expr!)))
           (expect-op! '|)|)
           (expect-op! '|{|)
           (let loop ((items '()))
             (if (match-op! '|}|)
                 (list 'switch scrutinee (reverse items))
                 (cond
                   ((match-kw! 'case)
                    (let ((v (eval-const-expr (parse-expr!))))
                      (expect-op! ':)
                      (loop (cons (list 'case-label v) items))))
                   ((match-kw! 'default)
                    (expect-op! ':)
                    (loop (cons '(default-label) items)))
                   (else
                    (loop (cons (parse-stmt-or-decl!) items))))))))
        ((match-kw! 'break) (expect-op! '|;|) '(break))
        ((match-kw! 'continue) (expect-op! '|;|) '(continue))
        ((match-kw! 'return)
         (if (match-op! '|;|)
             '(return #f)
             (let ((e (parse-expr!)))
               (expect-op! '|;|)
               (list 'return e))))
        ((match-kw! 'goto)
         (let ((lbl (expect-ident!)))
           (expect-op! '|;|)
           (list 'goto lbl)))
        ((and (eq? (car (peek)) 'ident)
              (eq? (car (peek-at 1)) 'op)
              (eq? (cdr (peek-at 1)) ':))
         (let ((lbl (cdr (advance!))))
           (expect-op! ':)
           (list 'label lbl (if (at-op? '|}|) '(empty) (parse-stmt-or-decl!)))))
        (else
         (let ((e (parse-expr!)))
           (expect-op! '|;|)
           (list 'expr e)))))

    ;; ---- Top-level items ----

    (define (parse-params!)
      (expect-op! '|(|)
      (if (match-op! '|)|)
          '()
          (if (and (at-kw? 'void) (eq? (car (peek-at 1)) 'op) (eq? (cdr (peek-at 1)) '|)|))
              (begin (advance!) (advance!) '())
              (let loop ((ps '()))
                (skip-attributes!)
                (if (match-op! '...)
                    (begin (expect-op! '|)|) (reverse ps))
                    (let* ((base (parse-base-type!))
                           (d (parse-declarator! base #t))
                           (pname (or (car d) (fresh-anon "__param_")))
                           (ptype (cdr d)))
                      (let ((next (cons (cons pname ptype) ps)))
                        (if (match-op! '|,|)
                            (loop next)
                            (begin (expect-op! '|)|) (reverse next))))))))))

    (define (parse-top-level!)
      (skip-attributes!)
      (cond
        ((match-op! '|;|) #t)
        ((match-kw! 'typedef)
         (let* ((base (parse-base-type!))
                (d (parse-declarator! base #f)))
           (expect-op! '|;|)
           (set! typedefs (cons (cons (car d) (cdr d)) typedefs))))
        (else
         (let ((base (parse-base-type!)))
           (if (match-op! '|;|)
               #t
               (let* ((d (parse-declarator! base #f))
                      (name (car d))
                      (ty (cdr d)))
                 (cond
                   ((at-op? '|(|)
                    (let ((params (parse-params!)))
                      (skip-attributes!)
                      (if (match-op! '|;|)
                          #t
                          (let ((body (parse-block!)))
                            (set! functions
                                  (cons (make-c-func name ty params body)
                                        (c-filter (lambda (f) (not (eq? (c-func-name f) name))) functions)))))))
                   (else
                    (let gloop ((gname name) (gty ty))
                      (let ((init (if (match-op! '=) (parse-initializer!) #f)))
                        (set! globals (append globals (list (make-c-global gname gty init))))
                        (if (match-op! '|,|)
                            (let ((nd (parse-declarator! base #f)))
                              (gloop (car nd) (cdr nd)))
                            (expect-op! '|;|))))))))))))

    (let top-loop ()
      (unless (eq? (car (peek)) 'eof)
        (parse-top-level!)
        (top-loop)))

    (make-c-program structs unions enums globals (reverse functions))))

;; ----------------------------------------------------------------------------
;; Type layout & bit-width helpers (using transparent type records)
;; ----------------------------------------------------------------------------

(define (c-type-byte-size ty structs unions)
  (cond
    ((c-type-void? ty) 1)
    ((c-type-int? ty) (max 1 (quotient (+ (c-type-int-bits ty) 7) 8)))
    ((c-type-enum? ty) 4)
    ((c-type-ptr? ty) 8)
    ((c-type-array? ty)
     (* (or (c-type-array-len ty) 1) (c-type-byte-size (c-type-array-elem ty) structs unions)))
    ((c-type-struct? ty)
     (let ((def (assq (c-type-struct-tag ty) structs)))
       (if def
           (let loop ((fs (cdr def)) (sz 0))
             (if (null? fs) sz
                 (loop (cdr fs) (+ sz (c-type-byte-size (cdar fs) structs unions)))))
           0)))
    ((c-type-union? ty)
     (let ((def (assq (c-type-union-tag ty) unions)))
       (if def
           (let loop ((fs (cdr def)) (mx 0))
             (if (null? fs) mx
                 (loop (cdr fs) (max mx (c-type-byte-size (cdar fs) structs unions)))))
           0)))
    (else 8)))

(define (c-type-slots ty structs unions)
  (cond
    ((or (c-type-void? ty) (c-type-int? ty) (c-type-enum? ty) (c-type-ptr? ty)) 1)
    ((c-type-array? ty)
     (* (or (c-type-array-len ty) 1) (c-type-slots (c-type-array-elem ty) structs unions)))
    ((c-type-struct? ty)
     (let ((def (assq (c-type-struct-tag ty) structs)))
       (if def
           (let loop ((fs (cdr def)) (acc 0))
             (if (null? fs) (max 1 acc)
                 (loop (cdr fs) (+ acc (c-type-slots (cdar fs) structs unions)))))
           1)))
    ((c-type-union? ty)
     (let ((def (assq (c-type-union-tag ty) unions)))
       (if def
           (let loop ((fs (cdr def)) (mx 1))
             (if (null? fs) mx
                 (loop (cdr fs) (max mx (c-type-slots (cdar fs) structs unions)))))
           1)))
    (else 1)))

(define (c-struct-tag ty)
  (cond
    ((c-type-struct? ty) (c-type-struct-tag ty))
    ((c-type-union? ty) (c-type-union-tag ty))
    (else (error "c-eval: expected struct or union type" ty))))

(define (c-struct-field-info tag field-name structs unions)
  (let ((sdef (assq tag structs)))
    (if sdef
        (let loop ((fs (cdr sdef)) (soff 0) (boff 0))
          (cond
            ((null? fs) (error "c-eval: unknown struct field" tag field-name))
            ((eq? (caar fs) field-name) (make-c-field-info soff boff (cdar fs)))
            (else
             (loop (cdr fs)
                   (+ soff (c-type-slots (cdar fs) structs unions))
                   (+ boff (c-type-byte-size (cdar fs) structs unions))))))
        (let ((udef (assq tag unions)))
          (if udef
              (let ((f (assq field-name (cdr udef))))
                (if f (make-c-field-info 0 0 (cdr f))
                    (error "c-eval: unknown union field" tag field-name)))
              (error "c-eval: unknown struct/union" tag))))))

(define (c-mask-bits v bits signed?)
  (cond
    ((= bits 1) (if (= v 0) 0 1))
    (else
     (let* ((mask (- (arithmetic-shift 1 bits) 1))
            (u (bitwise-and v mask)))
       (if signed?
           (let ((sign-bit (arithmetic-shift 1 (- bits 1))))
             (if (>= u sign-bit)
                 (- u (arithmetic-shift 1 bits))
                 u))
           u)))))

;; ----------------------------------------------------------------------------
;; Persistent Functional Store Helpers (backed by <c-store> record)
;; ----------------------------------------------------------------------------

(define (c-store-empty) (make-c-store 1 '() '()))

(define (c-store-alloc st count init-val)
  (let ((base (c-store-next st)))
    (let loop ((i 0) (mem (c-store-mem st)))
      (if (= i count)
          (cons base (make-c-store (+ base count) mem (c-store-prov st)))
          (loop (+ i 1) (cons (cons (+ base i) init-val) mem))))))

(define (c-store-read st addr)
  (let ((hit (assv addr (c-store-mem st))))
    (if hit (cdr hit) 0)))

(define (c-store-write st addr val)
  (make-c-store (c-store-next st)
                (cons (cons addr val) (c-store-mem st))
                (c-store-prov st)))

(define (c-store-add-prov st var expr)
  (make-c-store (c-store-next st)
                (c-store-mem st)
                (cons (cons var expr) (c-store-prov st))))

(define (c-store-lookup-prov st var)
  (let ((hit (assq var (c-store-prov st))))
    (and hit (cdr hit))))

(define (c-store-copy-prov st from-var to-var)
  (if (and (var? from-var) (var? to-var))
      (let ((p (c-store-lookup-prov st from-var)))
        (if p (c-store-add-prov st to-var p) st))
      st))

;; ----------------------------------------------------------------------------
;; MiniKanren Helpers & Domain Generators
;; ----------------------------------------------------------------------------

(define (c-succeed s) s)

(define (c-conj-all gs)
  (cond
    ((null? gs) c-succeed)
    ((null? (cdr gs)) (car gs))
    (else (conj (car gs) (c-conj-all (cdr gs))))))

(define (c-in-range v lo hi)
  (let loop ((i lo) (goals '()))
    (if (> i hi)
        (disj-list (reverse goals))
        (loop (+ i 1) (cons (== v i) goals)))))

(define (c-bitmask-domain v bits)
  (let loop ((bs bits) (vals '(0)))
    (if (null? bs)
        (disj-list (map (lambda (x) (== v x)) vals))
        (let ((b (car bs)))
          (loop (cdr bs) (append vals (map (lambda (x) (bitwise-ior x b)) vals)))))))

;; ----------------------------------------------------------------------------
;; Bidirectional Arithmetic, Bitwise, and Bit-Slice Relational Goals
;; ----------------------------------------------------------------------------

(define (c-addo a b r)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vb (walk b s)) (vr (walk r s)))
                (cond
                  ((and (integer? va) (integer? vb)) ((== r (+ va vb)) s))
                  ((and (integer? va) (integer? vr)) ((== b (- vr va)) s))
                  ((and (integer? vb) (integer? vr)) ((== a (- vr vb)) s))
                  ((or (var? va) (var? vb) (var? vr))
                   ((delay-goal (list va vb vr) check) s))
                  (else #f))))))
    check))

(define (c-subo a b r)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vb (walk b s)) (vr (walk r s)))
                (cond
                  ((and (integer? va) (integer? vb)) ((== r (- va vb)) s))
                  ((and (integer? va) (integer? vr)) ((== b (- va vr)) s))
                  ((and (integer? vb) (integer? vr)) ((== a (+ vr vb)) s))
                  ((or (var? va) (var? vb) (var? vr))
                   ((delay-goal (list va vb vr) check) s))
                  (else #f))))))
    check))

(define (c-mulo a b r)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vb (walk b s)) (vr (walk r s)))
                (cond
                  ((and (integer? va) (integer? vb)) ((== r (* va vb)) s))
                  ((and (integer? va) (integer? vr))
                   (cond
                     ((= va 0) (if (= vr 0) (c-succeed s) #f))
                     ((= (remainder vr va) 0) ((== b (quotient vr va)) s))
                     (else #f)))
                  ((and (integer? vb) (integer? vr))
                   (cond
                     ((= vb 0) (if (= vr 0) (c-succeed s) #f))
                     ((= (remainder vr vb) 0) ((== a (quotient vr vb)) s))
                     (else #f)))
                  ((or (var? va) (var? vb) (var? vr))
                   ((delay-goal (list va vb vr) check) s))
                  (else #f))))))
    check))

(define (c-divo a b r)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vb (walk b s)) (vr (walk r s)))
                (cond
                  ((and (integer? va) (integer? vb))
                   (if (= vb 0) #f ((== r (truncate-quotient va vb)) s)))
                  ((or (var? va) (var? vb) (var? vr))
                   ((delay-goal (list va vb vr) check) s))
                  (else #f))))))
    check))

(define (c-modo a b r)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vb (walk b s)) (vr (walk r s)))
                (cond
                  ((and (integer? va) (integer? vb))
                   (if (= vb 0) #f ((== r (truncate-remainder va vb)) s)))
                  ((or (var? va) (var? vb) (var? vr))
                   ((delay-goal (list va vb vr) check) s))
                  (else #f))))))
    check))

;; Exact 3-way XOR involution: inverts Linux find_buddy_pfn(pfn, order) = pfn ^ (1 << order).
(define (c-bitxoro a b r)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vb (walk b s)) (vr (walk r s)))
                (cond
                  ((and (integer? va) (integer? vb)) ((== r (bitwise-xor va vb)) s))
                  ((and (integer? va) (integer? vr)) ((== b (bitwise-xor vr va)) s))
                  ((and (integer? vb) (integer? vr)) ((== a (bitwise-xor vr vb)) s))
                  ((or (var? va) (var? vb) (var? vr))
                   ((delay-goal (list va vb vr) check) s))
                  (else #f))))))
    check))

;; Exact 2-way bitwise NOT involution (masked to bit width).
(define (c-bitnoto a r bits signed?)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vr (walk r s)))
                (cond
                  ((integer? va) ((== r (c-mask-bits (bitwise-not va) bits signed?)) s))
                  ((integer? vr) ((== a (c-mask-bits (bitwise-not vr) bits signed?)) s))
                  ((or (var? va) (var? vr))
                   ((delay-goal (list va vr) check) s))
                  (else #f))))))
    check))

;; Bidirectional left shift: solves x << k == r both forward and backward when k known.
(define (c-shlo a k r)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vk (walk k s)) (vr (walk r s)))
                (cond
                  ((and (integer? va) (integer? vk))
                   ((== r (arithmetic-shift va vk)) s))
                  ((and (integer? vk) (>= vk 0) (integer? vr))
                   (let ((low-mask (- (arithmetic-shift 1 vk) 1)))
                     (if (= (bitwise-and vr low-mask) 0)
                         ((== a (arithmetic-shift vr (- vk))) s)
                         #f)))
                  ((or (var? va) (var? vk) (var? vr))
                   ((delay-goal (list va vk vr) check) s))
                  (else #f))))))
    check))

(define (c-shro a k r)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vk (walk k s)) (vr (walk r s)))
                (cond
                  ((and (integer? va) (integer? vk))
                   ((== r (arithmetic-shift va (- vk))) s))
                  ((or (var? va) (var? vk) (var? vr))
                   ((delay-goal (list va vk vr) check) s))
                  (else #f))))))
    check))

(define (c-bitando a b r)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vb (walk b s)) (vr (walk r s)))
                (cond
                  ((and (integer? va) (integer? vb))
                   ((== r (bitwise-and va vb)) s))
                  ((and (integer? vb) (integer? vr))
                   (if (= (bitwise-and vr (bitwise-not vb)) 0)
                       ((delay-goal (list va) check) s)
                       #f))
                  ((and (integer? va) (integer? vr))
                   (if (= (bitwise-and vr (bitwise-not va)) 0)
                       ((delay-goal (list vb) check) s)
                       #f))
                  ((or (var? va) (var? vb) (var? vr))
                   ((delay-goal (list va vb vr) check) s))
                  (else #f))))))
    check))

;; Bitwise OR with disjoint-bitfield inversion (inverts (pfn << 12) | offset == paddr,
;; (major << 20) | minor == dev_t, (pfn << 12) | flags == pte).
(define (c-bitoro a b r a-mask b-mask)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vb (walk b s)) (vr (walk r s)))
                (cond
                  ((and (integer? va) (integer? vb))
                   ((== r (bitwise-ior va vb)) s))
                  ((and (integer? vr) a-mask b-mask (= (bitwise-and a-mask b-mask) 0))
                   (if (= (bitwise-and vr (bitwise-not (bitwise-ior a-mask b-mask))) 0)
                       ((fresh ()
                          (== a (bitwise-and vr a-mask))
                          (== b (bitwise-and vr b-mask)))
                        s)
                       #f))
                  ((and (integer? va) (integer? vr) b-mask (= (bitwise-and va b-mask) 0))
                   (if (= (bitwise-and vr (bitwise-not b-mask)) va)
                       ((== b (bitwise-and vr b-mask)) s)
                       #f))
                  ((and (integer? vb) (integer? vr) a-mask (= (bitwise-and vb a-mask) 0))
                   (if (= (bitwise-and vr (bitwise-not a-mask)) vb)
                       ((== a (bitwise-and vr a-mask)) s)
                       #f))
                  ((and (integer? va) (integer? vr))
                   (if (= (bitwise-and vr va) va)
                       (if (= va 0)
                           ((== b vr) s)
                           ((delay-goal (list vb) check) s))
                       #f))
                  ((and (integer? vb) (integer? vr))
                   (if (= (bitwise-and vr vb) vb)
                       (if (= vb 0)
                           ((== a vr) s)
                           ((delay-goal (list va) check) s))
                       #f))
                  ((or (var? va) (var? vb) (var? vr))
                   ((delay-goal (list va vb vr) check) s))
                  (else #f))))))
    check))

(define (c-casto v bits signed? r)
  (letrec ((check
            (lambda (s)
              (let ((vv (walk v s)) (vr (walk r s)))
                (cond
                  ((integer? vv) ((== r (c-mask-bits vv bits signed?)) s))
                  ((and (var? vv) (integer? vr))
                   (if (= vr (c-mask-bits vr bits signed?))
                       ((== v vr) s)
                       #f))
                  ((or (var? vv) (var? vr))
                   ((delay-goal (list vv vr) check) s))
                  (else #f))))))
    check))

(define (c-rel-checko op a b want-true?)
  (letrec ((check
            (lambda (s)
              (let ((va (walk a s)) (vb (walk b s)))
                (cond
                  ((and (integer? va) (integer? vb))
                   (let ((res (case op
                                ((<) (< va vb))
                                ((<=) (<= va vb))
                                ((>) (> va vb))
                                ((>=) (>= va vb))
                                (else #f))))
                     (if (eq? res want-true?) (c-succeed s) #f)))
                  ((or (var? va) (var? vb))
                   ((delay-goal (list va vb) check) s))
                  (else #f))))))
    check))

;; ----------------------------------------------------------------------------
;; Bit-Slice Provenance Reconstruction (for inverting page tables / MKDEV / PTEs)
;; ----------------------------------------------------------------------------

(define (c-reconstruct-bit-slices prov-alist)
  (lambda (s)
    (define (add-slice by-base base shift mask val)
      (if (or (< val 0) (not (= (bitwise-and val (bitwise-not mask)) 0)))
          #f
          (let* ((sm (arithmetic-shift mask shift))
                 (sv (arithmetic-shift val shift))
                 (hit (assq base by-base)))
            (if (not hit)
                (cons (cons base (cons sm sv)) by-base)
                (let* ((km (cadr hit))
                       (kv (cddr hit))
                       (ov (bitwise-and km sm)))
                  (if (= (bitwise-and ov kv) (bitwise-and ov sv))
                      (cons (cons base (cons (bitwise-ior km sm) (bitwise-ior kv sv)))
                            (c-filter (lambda (e) (not (eq? (car e) base))) by-base))
                      #f))))))
    (let loop ((ps prov-alist) (by-base '()))
      (cond
        ((null? ps)
         (let uloop ((bs by-base) (st s))
           (cond
             ((null? bs) (c-succeed st))
             (else
              (let* ((entry (car bs))
                     (bvar (car entry))
                     (mask (cadr entry))
                     (val (cddr entry))
                     (cur (walk bvar st)))
                (cond
                  ((var? cur)
                   (let ((next ((== cur val) st)))
                     (if next
                         (if (pair? next)
                             (uloop (cdr bs) (car next))
                             (uloop (cdr bs) next))
                         #f)))
                  ((integer? cur)
                   (if (= (bitwise-and cur mask) val)
                       (uloop (cdr bs) st)
                       #f))
                  (else (uloop (cdr bs) st))))))))
        (else
         (let* ((p (car ps))
                (rvar (car p))
                (expr (cdr p))
                (rv (walk rvar s)))
           (if (integer? rv)
               (cond
                 ((c-prov-and-slice? expr)
                  (let ((next-base (add-slice by-base
                                              (c-prov-and-slice-base expr)
                                              (c-prov-and-slice-shift expr)
                                              (c-prov-and-slice-mask expr)
                                              rv)))
                    (if next-base (loop (cdr ps) next-base) #f)))
                 ((c-prov-shl-slice? expr)
                  (let ((shift (c-prov-shl-slice-shift expr)))
                    (if (= (bitwise-and rv (- (arithmetic-shift 1 shift) 1)) 0)
                        (loop (cdr ps) by-base)
                        #f)))
                 (else (loop (cdr ps) by-base)))
               (loop (cdr ps) by-base))))))))

(define (c-known-mask st val)
  (cond
    ((integer? val) val)
    ((var? val)
     (let ((p (c-store-lookup-prov st val)))
       (cond
         ((not p) #f)
         ((c-prov-and-slice? p) (c-prov-and-slice-mask p))
         ((c-prov-shl-slice? p)
          (let ((k (c-prov-shl-slice-shift p)))
            (bitwise-and (- (arithmetic-shift 1 64) 1)
                         (bitwise-not (- (arithmetic-shift 1 k) 1)))))
         (else #f))))
    (else #f)))

;; ----------------------------------------------------------------------------
;; Relational C Evaluator
;; ----------------------------------------------------------------------------

(define (c-truthy-concrete? v)
  (cond
    ((integer? v) (not (= v 0)))
    ((c-ptr? v) (not (= (c-ptr-addr v) 0)))
    (else #t)))

(define (c-make-evaluator program)
  (let* ((structs (c-program-structs program))
         (unions (c-program-unions program))
         (enums (c-program-enums program))
         (globals (c-program-globals program))
         (functions (c-program-functions program)))

    (define (lookup-fn name)
      (let loop ((fs functions))
        (cond
          ((null? fs) #f)
          ((eq? (c-func-name (car fs)) name) (car fs))
          (else (loop (cdr fs))))))

    ;; Cast value into integer type while preserving bit-slice provenance!
    (define (cast-and-keep-prov val ty st k)
      (if (c-type-int? ty)
          (fresh (casted)
            (c-casto val (c-type-int-bits ty) (c-type-int-signed? ty) casted)
            (k casted (c-store-copy-prov st val casted)))
          (k val st)))

    (define (eval-init-into addr ty init env st k)
      (cond
        ((not init)
         (k st))
        ((and (pair? init) (eq? (car init) 'init-list))
         (let ((items (cadr init)))
           (cond
             ((c-type-array? ty)
              (let ((elem-ty (c-type-array-elem ty))
                    (elem-slots (c-type-slots (c-type-array-elem ty) structs unions)))
                (let loop ((its items) (idx 0) (st st))
                  (if (null? its)
                      (k st)
                      (let ((it (car its)))
                        (if (eq? (car it) 'designator-index)
                            (let ((didx (cadr it)) (sub (caddr it)))
                              (eval-init-into (+ addr (* didx elem-slots)) elem-ty sub env st
                                              (lambda (st2) (loop (cdr its) (+ didx 1) st2))))
                            (eval-init-into (+ addr (* idx elem-slots)) elem-ty (cadr it) env st
                                            (lambda (st2) (loop (cdr its) (+ idx 1) st2)))))))))
             ((or (c-type-struct? ty) (c-type-union? ty))
              (let* ((tag (c-struct-tag ty))
                     (def (if (c-type-struct? ty) (assq tag structs) (assq tag unions)))
                     (fields (if def (cdr def) '())))
                (let loop ((its items) (fidx 0) (st st))
                  (if (null? its)
                      (k st)
                      (let ((it (car its)))
                        (if (eq? (car it) 'designator-field)
                            (let* ((fname (cadr it))
                                   (sub (caddr it))
                                   (finfo (c-struct-field-info tag fname structs unions))
                                   (pos (or (c-index-of (lambda (f) (eq? (car f) fname)) fields) fidx)))
                              (eval-init-into (+ addr (c-field-slot-offset finfo))
                                              (c-field-type finfo) sub env st
                                              (lambda (st2) (loop (cdr its) (+ pos 1) st2))))
                            (let* ((field (list-ref fields fidx))
                                   (finfo (c-struct-field-info tag (car field) structs unions)))
                              (eval-init-into (+ addr (c-field-slot-offset finfo))
                                              (c-field-type finfo) (cadr it) env st
                                              (lambda (st2) (loop (cdr its) (+ fidx 1) st2))))))))))
             (else
              (if (null? items)
                  (k st)
                  (eval-init-into addr ty (cadr (car items)) env st k))))))
        (else
         (eval-expr init env st
                    (lambda (val _val-ty st2)
                      (cast-and-keep-prov val ty st2
                                          (lambda (cval st3)
                                            (k (c-store-write st3 addr cval)))))))))

    (define (copy-slots st dst-addr src-addr count)
      (let loop ((i 0) (st st))
        (if (= i count)
            st
            (loop (+ i 1)
                  (c-store-write st (+ dst-addr i) (c-store-read st (+ src-addr i)))))))

    (define (eval-lvalue expr env st k)
      (case (car expr)
        ((var)
         (let ((entry (assq (cadr expr) env)))
           (if entry
               (k (cadr entry) (cddr entry) st)
               (error "c-eval: unbound lvalue variable" (cadr expr)))))
        ((deref)
         (eval-expr (cadr expr) env st
                    (lambda (val _ty st2)
                      (lambda (s)
                        (let ((vp (walk val s)))
                          (if (c-ptr? vp)
                              ((k (c-ptr-addr vp) (c-ptr-type vp) st2) s)
                              #f))))))
        ((field)
         (let ((fname (caddr expr)))
           (eval-lvalue (cadr expr) env st
                        (lambda (base-addr base-ty st2)
                          (let ((finfo (c-struct-field-info (c-struct-tag base-ty) fname structs unions)))
                            (k (+ base-addr (c-field-slot-offset finfo))
                               (c-field-type finfo) st2))))))
        ((ptr-field)
         (let ((fname (caddr expr)))
           (eval-expr (cadr expr) env st
                      (lambda (val _ty st2)
                        (lambda (s)
                          (let ((vp (walk val s)))
                            (if (c-ptr? vp)
                                (let* ((target-ty (c-ptr-type vp))
                                       (finfo (c-struct-field-info (c-struct-tag target-ty) fname structs unions)))
                                  ((k (+ (c-ptr-addr vp) (c-field-slot-offset finfo))
                                      (c-field-type finfo) st2)
                                   s))
                                #f)))))))
        ((index)
         (let ((base-e (cadr expr)) (idx-e (caddr expr)))
           (eval-expr base-e env st
                      (lambda (base-val base-ty st2)
                        (eval-expr idx-e env st2
                                   (lambda (idx-val _idx-ty st3)
                                     (lambda (s)
                                       (let ((vb (walk base-val s))
                                             (vi (walk idx-val s)))
                                         (if (not (c-ptr? vb))
                                             #f
                                             (let* ((elem-ty (c-ptr-type vb))
                                                    (stride (c-type-slots elem-ty structs unions))
                                                    (base-addr (c-ptr-addr vb))
                                                    (arr-len (and (c-type-array? base-ty) (c-type-array-len base-ty))))
                                               (cond
                                                 ((integer? vi)
                                                  (if (and arr-len (or (< vi 0) (>= vi arr-len)))
                                                      #f
                                                      ((k (+ base-addr (* vi stride)) elem-ty st3) s)))
                                                 ((and (var? vi) arr-len)
                                                  (let loop ((i 0) (branches '()))
                                                    (if (= i arr-len)
                                                        ((disj-list (reverse branches)) s)
                                                        (loop (+ i 1)
                                                              (cons (fresh ()
                                                                      (== vi i)
                                                                      (k (+ base-addr (* i stride)) elem-ty st3))
                                                                    branches)))))
                                                 (else #f))))))))))))
        (else (error "c-eval: invalid lvalue" expr))))

    (define (read-lvalue addr ty st)
      (cond
        ((c-type-array? ty) (make-c-ptr addr (c-type-array-elem ty)))
        ((or (c-type-struct? ty) (c-type-union? ty)) (make-c-struct-ref addr ty))
        (else (c-store-read st addr))))

    (define (eval-cond expr env st then-k else-k)
      (case (car expr)
        ((unop)
         (if (eq? (cadr expr) '!)
             (eval-cond (caddr expr) env st else-k then-k)
             (eval-cond-default expr env st then-k else-k)))
        ((binop)
         (let ((op (cadr expr)) (lhs (caddr expr)) (rhs (cadddr expr)))
           (case op
             ((&&)
              (eval-cond lhs env st
                         (lambda (st1) (eval-cond rhs env st1 then-k else-k))
                         else-k))
             ((|\|\||)
              (eval-cond lhs env st
                         then-k
                         (lambda (st1) (eval-cond rhs env st1 then-k else-k))))
             ((== !=)
              (eval-expr lhs env st
                         (lambda (v1 _t1 st1)
                           (eval-expr rhs env st1
                                      (lambda (v2 _t2 st2)
                                        (lambda (s)
                                          (let ((a (walk v1 s)) (b (walk v2 s)))
                                            (cond
                                              ((and (not (var? a)) (not (var? b)))
                                               (let ((same? (equal? a b)))
                                                 (if (if (eq? op '==) same? (not same?))
                                                     ((then-k st2) s)
                                                     ((else-k st2) s))))
                                              ((eq? op '==)
                                               ((disj (fresh () (== a b) (then-k st2))
                                                      (fresh () (=/= a b) (else-k st2)))
                                                s))
                                              (else
                                               ((disj (fresh () (=/= a b) (then-k st2))
                                                      (fresh () (== a b) (else-k st2)))
                                                s))))))))))
             ((< <= > >=)
              (eval-expr lhs env st
                         (lambda (v1 _t1 st1)
                           (eval-expr rhs env st1
                                      (lambda (v2 _t2 st2)
                                        (lambda (s)
                                          (let ((a (walk v1 s)) (b (walk v2 s)))
                                            (if (and (integer? a) (integer? b))
                                                (let ((ok (case op
                                                            ((<) (< a b))
                                                            ((<=) (<= a b))
                                                            ((>) (> a b))
                                                            ((>=) (>= a b)))))
                                                  (if ok ((then-k st2) s) ((else-k st2) s)))
                                                ((disj (fresh () (c-rel-checko op a b #t) (then-k st2))
                                                       (fresh () (c-rel-checko op a b #f) (else-k st2)))
                                                 s)))))))))
             (else (eval-cond-default expr env st then-k else-k)))))
        (else (eval-cond-default expr env st then-k else-k))))

    (define (eval-cond-default expr env st then-k else-k)
      (eval-expr expr env st
                 (lambda (val _ty st2)
                   (lambda (s)
                     (let ((v (walk val s)))
                       (cond
                         ((var? v)
                          ((disj (fresh () (=/= v 0) (then-k st2))
                                 (fresh () (== v 0) (else-k st2)))
                           s))
                         ((c-truthy-concrete? v) ((then-k st2) s))
                         (else ((else-k st2) s))))))))

    (define (eval-expr expr env st k)
      (case (car expr)
        ((lit) (k (cadr expr) c-ty-s64 st))
        ((str) (k (cadr expr) (make-c-type-ptr c-ty-s8) st))
        ((sym-input)
         (let ((hit (assq #t env)))
           (if hit
               (k (cdr hit) c-ty-u64 st)
               (fresh (v) (k v c-ty-u64 st)))))
        ((var)
         (let ((name (cadr expr)))
           (let ((entry (assq name env)))
             (cond
               (entry
                (let ((addr (cadr entry)) (ty (cddr entry)))
                  (k (read-lvalue addr ty st) ty st)))
               ((assq name enums)
                => (lambda (e) (k (cdr e) c-ty-s32 st)))
               ((lookup-fn name)
                (k (make-c-fn-ref name) c-ty-void st))
               (else (error "c-eval: unbound variable" name))))))
        ((addr-of)
         (eval-lvalue (cadr expr) env st
                      (lambda (addr ty st2)
                        (k (make-c-ptr addr ty) (make-c-type-ptr ty) st2))))
        ((deref field ptr-field index)
         (eval-lvalue expr env st
                      (lambda (addr ty st2)
                        (k (read-lvalue addr ty st2) ty st2))))
        ((sizeof-type)
         (k (c-type-byte-size (cadr expr) structs unions) c-ty-u64 st))
        ((sizeof-expr)
         (eval-expr (cadr expr) env st
                    (lambda (_v ty _st2)
                      (k (c-type-byte-size ty structs unions) c-ty-u64 st))))
        ((offsetof)
         (let* ((ty (cadr expr))
                (member (caddr expr))
                (finfo (c-struct-field-info (c-struct-tag ty) member structs unions)))
           (k (c-field-byte-offset finfo) c-ty-u64 st)))
        ((container-of)
         (let* ((ptr-e (cadr expr))
                (ty (caddr expr))
                (member (cadddr expr))
                (finfo (c-struct-field-info (c-struct-tag ty) member structs unions)))
           (eval-expr ptr-e env st
                      (lambda (val _pty st2)
                        (lambda (s)
                          (let ((vp (walk val s)))
                            (if (c-ptr? vp)
                                ((k (make-c-ptr (- (c-ptr-addr vp) (c-field-slot-offset finfo)) ty)
                                    (make-c-type-ptr ty) st2)
                                 s)
                                #f)))))))
        ((compound-lit)
         (let* ((ty (cadr expr))
                (init (caddr expr))
                (alloc (c-store-alloc st (c-type-slots ty structs unions) 0))
                (addr (car alloc))
                (st1 (cdr alloc)))
           (eval-init-into addr ty init env st1
                           (lambda (st2)
                             (k (read-lvalue addr ty st2) ty st2)))))
        ((cast)
         (let ((ty (cadr expr)))
           (eval-expr (caddr expr) env st
                      (lambda (v _from-ty st2)
                        (cond
                          ((c-type-int? ty)
                           (cast-and-keep-prov v ty st2 (lambda (r st3) (k r ty st3))))
                          ((c-type-ptr? ty)
                           (lambda (s)
                             (let ((vv (walk v s)))
                               (cond
                                 ((c-ptr? vv)
                                  ((k (make-c-ptr (c-ptr-addr vv) (c-type-ptr-target ty)) ty st2) s))
                                 ((integer? vv)
                                  ((k (make-c-ptr vv (c-type-ptr-target ty)) ty st2) s))
                                 (else ((k vv ty st2) s))))))
                          (else (k v ty st2)))))))
        ((unop)
         (let ((op (cadr expr)))
           (eval-expr (caddr expr) env st
                      (lambda (v ty st2)
                        (case op
                          ((+) (k v ty st2))
                          ((-) (fresh (r) (c-subo 0 v r) (k r ty st2)))
                          ((~)
                           (let ((bits (if (c-type-int? ty) (c-type-int-bits ty) 64))
                                 (signed? (if (c-type-int? ty) (c-type-int-signed? ty) #t)))
                             (fresh (r) (c-bitnoto v r bits signed?) (k r ty st2))))
                          ((!)
                           (lambda (s)
                             (let ((vv (walk v s)))
                               (cond
                                 ((var? vv)
                                  ((disj (fresh () (== vv 0) (k 1 c-ty-s32 st2))
                                         (fresh () (=/= vv 0) (k 0 c-ty-s32 st2)))
                                   s))
                                 ((c-truthy-concrete? vv) ((k 0 c-ty-s32 st2) s))
                                 (else ((k 1 c-ty-s32 st2) s))))))
                          (else (error "c-eval: unknown unop" op)))))))
        ((binop)
         (let ((op (cadr expr)) (lhs (caddr expr)) (rhs (cadddr expr)))
           (cond
             ((memq op '(&& |\|\|| == != < <= > >=))
              (eval-cond expr env st
                         (lambda (st2) (k 1 c-ty-s32 st2))
                         (lambda (st2) (k 0 c-ty-s32 st2))))
             (else
              (eval-expr lhs env st
                         (lambda (v1 t1 st1)
                           (eval-expr rhs env st1
                                      (lambda (v2 t2 st2)
                                        (eval-arith-bitop op v1 t1 v2 t2 st2 k)))))))))
        ((ternary)
         (eval-cond (cadr expr) env st
                    (lambda (st1) (eval-expr (caddr expr) env st1 k))
                    (lambda (st1) (eval-expr (cadddr expr) env st1 k))))
        ((comma)
         (eval-expr (cadr expr) env st
                    (lambda (_v _t st1) (eval-expr (caddr expr) env st1 k))))
        ((assign)
         (let ((op (cadr expr)) (lhs (caddr expr)) (rhs (cadddr expr)))
           (eval-lvalue lhs env st
                        (lambda (addr lty st1)
                          (eval-expr rhs env st1
                                     (lambda (rval rty st2)
                                       (if (eq? op '=)
                                           (if (c-struct-ref? rval)
                                               (let ((st3 (copy-slots st2 addr (c-struct-ref-addr rval)
                                                                      (c-type-slots lty structs unions))))
                                                 (k (read-lvalue addr lty st3) lty st3))
                                               (cast-and-keep-prov rval lty st2
                                                                   (lambda (cval st3)
                                                                     (k cval lty (c-store-write st3 addr cval)))))
                                           (let ((cur (read-lvalue addr lty st2))
                                                 (bop (case op
                                                        ((+=) '+) ((-=) '-) ((*=) '*) ((/=) '/) ((%=) '%)
                                                        ((&=) '&) ((|\|=|) '|\||) ((^=) '^)
                                                        ((<<=) '<<) ((>>=) '>>))))
                                             (eval-arith-bitop bop cur lty rval rty st2
                                                               (lambda (nv _nty st3)
                                                                 (cast-and-keep-prov nv lty st3
                                                                                     (lambda (cval st4)
                                                                                       (k cval lty (c-store-write st4 addr cval))))))))))))))
        ((pre-inc post-inc)
         (let ((is-pre (eq? (car expr) 'pre-inc))
               (delta (if (eq? (cadr expr) '++) 1 -1)))
           (eval-lvalue (caddr expr) env st
                        (lambda (addr lty st1)
                          (let ((cur (read-lvalue addr lty st1)))
                            (eval-arith-bitop '+ cur lty delta c-ty-s32 st1
                                              (lambda (nv _nty st2)
                                                (let ((st3 (c-store-write st2 addr nv)))
                                                  (k (if is-pre nv cur) lty st3)))))))))
        ((call)
         (let ((callee-e (cadr expr)) (arg-es (caddr expr)))
           (let ((fn-name (if (eq? (car callee-e) 'var)
                              (cadr callee-e)
                              (error "c-eval: indirect calls not supported" callee-e))))
             (eval-expr-list arg-es env st
                             (lambda (arg-vals st1)
                               (call-function fn-name arg-vals env st1 k))))))
        (else (error "c-eval: unsupported expression" expr))))

    (define (eval-expr-list exprs env st k)
      (if (null? exprs)
          (k '() st)
          (eval-expr (car exprs) env st
                     (lambda (v _t st1)
                       (eval-expr-list (cdr exprs) env st1
                                       (lambda (vs st2) (k (cons v vs) st2)))))))

    (define (eval-arith-bitop op v1 t1 v2 t2 st k)
      (let ((res-ty (if (and (c-type-int? t1) (c-type-int? t2))
                        (make-c-type-int (max (c-type-int-bits t1) (c-type-int-bits t2))
                                         (and (c-type-int-signed? t1) (c-type-int-signed? t2)))
                        t1)))
        (lambda (s)
          (let ((a (walk v1 s)) (b (walk v2 s)))
            (cond
              ((and (c-ptr? a) (eq? op '+))
               (let ((stride (c-type-slots (c-ptr-type a) structs unions)))
                 (if (integer? b)
                     ((k (make-c-ptr (+ (c-ptr-addr a) (* b stride)) (c-ptr-type a)) t1 st) s)
                     #f)))
              ((and (c-ptr? a) (eq? op '-) (integer? b))
               (let ((stride (c-type-slots (c-ptr-type a) structs unions)))
                 ((k (make-c-ptr (- (c-ptr-addr a) (* b stride)) (c-ptr-type a)) t1 st) s)))
              ((and (c-ptr? a) (c-ptr? b) (eq? op '-))
               (let ((stride (c-type-slots (c-ptr-type a) structs unions)))
                 ((k (quotient (- (c-ptr-addr a) (c-ptr-addr b)) stride) c-ty-s64 st) s)))
              (else
               (case op
                 ((+) ((fresh (r) (c-addo a b r) (k r res-ty st)) s))
                 ((-) ((fresh (r) (c-subo a b r) (k r res-ty st)) s))
                 ((*) ((fresh (r) (c-mulo a b r) (k r res-ty st)) s))
                 ((/) ((fresh (r) (c-divo a b r) (k r res-ty st)) s))
                 ((%) ((fresh (r) (c-modo a b r) (k r res-ty st)) s))
                 ((^) ((fresh (r) (c-bitxoro a b r) (k r res-ty st)) s))
                 ((<<)
                  ((fresh (r)
                     (c-shlo a b r)
                     (let ((st2 (if (and (var? r) (integer? b) (>= b 0))
                                    (c-store-add-prov st r (make-c-prov-shl-slice a b))
                                    st)))
                       (k r res-ty st2)))
                   s))
                 ((>>)
                  ((fresh (r)
                     (c-shro a b r)
                     (let ((st2 (if (and (var? r) (var? a) (integer? b) (>= b 0))
                                    (c-store-add-prov st r (make-c-prov-shr a b))
                                    st)))
                       (k r res-ty st2)))
                   s))
                 ((&)
                  ((fresh (r)
                     (c-bitando a b r)
                     (let ((st2 (cond
                                  ((and (var? r) (integer? b) (>= b 0) (var? a))
                                   (let ((aprov (c-store-lookup-prov st a)))
                                     (if (and aprov (c-prov-shr? aprov))
                                         (c-store-add-prov st r
                                           (make-c-prov-and-slice (c-prov-shr-base aprov)
                                                                  (c-prov-shr-shift aprov) b))
                                         (c-store-add-prov st r (make-c-prov-and-slice a 0 b)))))
                                  ((and (var? r) (integer? a) (>= a 0) (var? b))
                                   (let ((bprov (c-store-lookup-prov st b)))
                                     (if (and bprov (c-prov-shr? bprov))
                                         (c-store-add-prov st r
                                           (make-c-prov-and-slice (c-prov-shr-base bprov)
                                                                  (c-prov-shr-shift bprov) a))
                                         (c-store-add-prov st r (make-c-prov-and-slice b 0 a)))))
                                  (else st))))
                       (k r res-ty st2)))
                   s))
                 ((|\||)
                  (let ((amask (c-known-mask st a))
                        (bmask (c-known-mask st b)))
                    ((fresh (r)
                       (c-bitoro a b r amask bmask)
                       (k r res-ty st))
                     s)))
                 (else (error "c-eval: unsupported binop" op)))))))))

    ;; ---- Statement execution with goto/label/switch/break/continue/return ----

    (define (collect-labels stmt-list)
      (let ((labels '()))
        (define (scan stmts tail)
          (unless (null? stmts)
            (let ((s (car stmts))
                  (rest (append (cdr stmts) tail)))
              (case (car s)
                ((label)
                 (let ((lbl (cadr s)) (inner (caddr s)))
                   (set! labels (cons (cons lbl (cons inner rest)) labels))
                   (scan (list inner) rest)))
                ((block) (scan (cadr s) rest))
                ((if)
                 (scan (list (caddr s)) rest)
                 (when (cadddr s) (scan (list (cadddr s)) rest)))
                ((while) (scan (list (caddr s)) rest))
                ((do-while) (scan (list (cadr s)) rest))
                ((for) (scan (list (list-ref s 4)) rest))
                (else #f))
              (scan (cdr stmts) tail))))
        (scan stmt-list '())
        labels))

    (define (eval-stmt stmt env st k)
      (case (car stmt)
        ((empty) (k 'normal env st))
        ((expr)
         (eval-expr (cadr stmt) env st (lambda (_v _t st2) (k 'normal env st2))))
        ((label)
         (eval-stmt (caddr stmt) env st k))
        ((decl)
         (let* ((name (cadr stmt))
                (ty (caddr stmt))
                (init (cadddr stmt))
                (final-ty (if (and (c-type-array? ty) (not (c-type-array-len ty))
                                   init (pair? init) (eq? (car init) 'init-list))
                              (make-c-type-array (c-type-array-elem ty) (length (cadr init)))
                              ty))
                (slots (c-type-slots final-ty structs unions))
                (alloc (c-store-alloc st slots 0))
                (addr (car alloc))
                (st1 (cdr alloc))
                (env1 (cons (cons name (cons addr final-ty)) env)))
           (eval-init-into addr final-ty init env1 st1
                           (lambda (st2) (k 'normal env1 st2)))))
        ((decls)
         (eval-stmt-list (cadr stmt) env st k))
        ((block)
         (eval-stmt-list (cadr stmt) env st
                         (lambda (flow _inner-env st2) (k flow env st2))))
        ((if)
         (let ((c (cadr stmt)) (t (caddr stmt)) (e (cadddr stmt)))
           (eval-cond c env st
                      (lambda (st1) (eval-stmt t env st1 (lambda (flow _e st2) (k flow env st2))))
                      (lambda (st1)
                        (if e
                            (eval-stmt e env st1 (lambda (flow _e st2) (k flow env st2)))
                            (k 'normal env st1))))))
        ((while)
         (let ((c (cadr stmt)) (body (caddr stmt)))
           (letrec ((wloop
                     (lambda (st-cur)
                       (eval-cond c env st-cur
                                  (lambda (st1)
                                    (eval-stmt body env st1
                                               (lambda (flow _e st2)
                                                 (cond
                                                   ((or (eq? flow 'normal) (eq? flow 'continue))
                                                    (wloop st2))
                                                   ((eq? flow 'break) (k 'normal env st2))
                                                   (else (k flow env st2))))))
                                  (lambda (st1) (k 'normal env st1))))))
             (wloop st))))
        ((do-while)
         (let ((body (cadr stmt)) (c (caddr stmt)))
           (letrec ((dloop
                     (lambda (st-cur)
                       (eval-stmt body env st-cur
                                  (lambda (flow _e st1)
                                    (cond
                                      ((or (eq? flow 'normal) (eq? flow 'continue))
                                       (eval-cond c env st1
                                                  (lambda (st2) (dloop st2))
                                                  (lambda (st2) (k 'normal env st2))))
                                      ((eq? flow 'break) (k 'normal env st1))
                                      (else (k flow env st1))))))))
             (dloop st))))
        ((for)
         (let ((init (cadr stmt))
               (cond-e (caddr stmt))
               (step (cadddr stmt))
               (body (list-ref stmt 4)))
           (define (run-loop fenv st-cur)
             (define (run-body st1)
               (eval-stmt body fenv st1
                          (lambda (flow _e st2)
                            (cond
                              ((or (eq? flow 'normal) (eq? flow 'continue))
                               (if step
                                   (eval-expr step fenv st2 (lambda (_v _t st3) (run-loop fenv st3)))
                                   (run-loop fenv st2)))
                              ((eq? flow 'break) (k 'normal env st2))
                              (else (k flow env st2))))))
             (if cond-e
                 (eval-cond cond-e fenv st-cur run-body (lambda (st1) (k 'normal env st1)))
                 (run-body st-cur)))
           (if init
               (eval-stmt init env st (lambda (_f fenv st1) (run-loop fenv st1)))
               (run-loop env st))))
        ((switch)
         (let ((scrutinee (cadr stmt)) (items (caddr stmt)))
           (eval-expr scrutinee env st
                      (lambda (val _ty st1)
                        (define (run-from suffix)
                          (let ((exec-stmts (c-filter (lambda (it)
                                                        (not (memq (car it) '(case-label default-label))))
                                                      suffix)))
                            (eval-stmt-list exec-stmts env st1
                                            (lambda (flow _e st2)
                                              (if (eq? flow 'break)
                                                  (k 'normal env st2)
                                                  (k flow env st2))))))
                        (let collect ((its items) (cases '()) (def #f))
                          (cond
                            ((null? its)
                             (let ((cases (reverse cases)))
                               (lambda (s)
                                 (let ((v (walk val s)))
                                   (cond
                                     ((integer? v)
                                      (let ((hit (assv v cases)))
                                        (cond
                                          (hit ((run-from (cdr hit)) s))
                                          (def ((run-from def) s))
                                          (else ((k 'normal env st1) s)))))
                                     ((var? v)
                                      (let* ((case-goals
                                              (map (lambda (c)
                                                     (fresh ()
                                                       (== v (car c))
                                                       (run-from (cdr c))))
                                                   cases))
                                             (all-diseq
                                              (c-conj-all (map (lambda (c) (=/= v (car c))) cases)))
                                             (default-goal
                                              (fresh ()
                                                all-diseq
                                                (if def
                                                    (run-from def)
                                                    (k 'normal env st1)))))
                                        ((disj-list (append case-goals (list default-goal))) s)))
                                     (else #f))))))
                            ((eq? (caar its) 'case-label)
                             (collect (cdr its) (cons (cons (cadar its) (cdr its)) cases) def))
                            ((eq? (caar its) 'default-label)
                             (collect (cdr its) cases (cdr its)))
                            (else (collect (cdr its) cases def))))))))
        ((break) (k 'break env st))
        ((continue) (k 'continue env st))
        ((return)
         (if (cadr stmt)
             (eval-expr (cadr stmt) env st
                        (lambda (v _t st2) (k (make-c-return v) env st2)))
             (k (make-c-return 0) env st)))
        ((goto) (k (make-c-goto (cadr stmt)) env st))
        (else (error "c-eval: unsupported statement" stmt))))

    (define (eval-stmt-list stmts env st k)
      (if (null? stmts)
          (k 'normal env st)
          (eval-stmt (car stmts) env st
                     (lambda (flow env1 st1)
                       (if (eq? flow 'normal)
                           (eval-stmt-list (cdr stmts) env1 st1 k)
                           (k flow env1 st1))))))

    (define (call-function fn-name arg-vals caller-env st k)
      (let ((fdef (lookup-fn fn-name)))
        (unless fdef
          (error "c-eval: unknown function" fn-name))
        (let* ((ret-ty (c-func-ret-type fdef))
               (params (c-func-params fdef))
               (body (c-func-body fdef))
               (body-stmts (cadr body))
               (labels (collect-labels body-stmts))
               (global-env (let ((m (assq '__global_mark caller-env)))
                             (if m (cdr m) '())))
               (sym-entry (assq #t caller-env))
               (fn-base-env (let ((with-mark (cons (cons '__global_mark global-env) global-env)))
                              (if sym-entry (cons sym-entry with-mark) with-mark))))
          (let bind-params ((ps params) (vs arg-vals) (fenv fn-base-env) (st st))
            (if (null? ps)
                (letrec ((run-body
                          (lambda (stmts benv st-cur)
                            (eval-stmt-list stmts benv st-cur
                                            (lambda (flow benv2 st2)
                                              (cond
                                                ((c-return? flow)
                                                 (cast-and-keep-prov (c-return-val flow) ret-ty st2
                                                                     (lambda (cval st3)
                                                                       (k cval ret-ty st3))))
                                                ((c-goto? flow)
                                                 (let ((target (assq (c-goto-label flow) labels)))
                                                   (if target
                                                       (run-body (cdr target) benv2 st2)
                                                       (error "c-eval: unknown goto label" (c-goto-label flow)))))
                                                (else
                                                 (k 0 ret-ty st2))))))))
                  (run-body body-stmts fenv st))
                (let* ((pname (caar ps))
                       (ptype (cdar ps))
                       (val (car vs))
                       (slot-ty (if (c-type-array? ptype)
                                    (make-c-type-ptr (c-type-array-elem ptype))
                                    ptype))
                       (slots (c-type-slots slot-ty structs unions))
                       (alloc (c-store-alloc st slots 0))
                       (addr (car alloc))
                       (st1 (cdr alloc))
                       (st2 (if (c-struct-ref? val)
                                (copy-slots st1 addr (c-struct-ref-addr val) slots)
                                (c-store-write st1 addr val))))
                  (bind-params (cdr ps) (cdr vs)
                               (cons (cons pname (cons addr slot-ty)) fenv)
                               st2)))))))

    (define (init-globals env st k)
      (let loop ((gs globals) (genv env) (st st))
        (if (null? gs)
            (k (cons (cons '__global_mark genv) genv) st)
            (let* ((g (car gs))
                   (gname (c-global-name g))
                   (gty (c-global-type g))
                   (ginit (c-global-init g))
                   (final-ty (if (and (c-type-array? gty) (not (c-type-array-len gty))
                                      ginit (pair? ginit) (eq? (car ginit) 'init-list))
                                 (make-c-type-array (c-type-array-elem gty) (length (cadr ginit)))
                                 gty))
                   (slots (c-type-slots final-ty structs unions))
                   (alloc (c-store-alloc st slots 0))
                   (addr (car alloc))
                   (st1 (cdr alloc))
                   (genv1 (cons (cons gname (cons addr final-ty)) genv)))
              (eval-init-into addr final-ty ginit genv1 st1
                              (lambda (st2) (loop (cdr gs) genv1 st2)))))))

    (vector
     (lambda (env result)
       (init-globals env (c-store-empty)
                     (lambda (genv st0)
                       (call-function 'main '() genv st0
                                      (lambda (val _ty st-end)
                                        (fresh ()
                                          (== result val)
                                          (c-reconstruct-bit-slices (c-store-prov st-end))))))))
     (lambda (fn-name arg-list result)
       (init-globals '() (c-store-empty)
                     (lambda (genv st0)
                       (call-function fn-name arg-list genv st0
                                      (lambda (val _ty st-end)
                                        (fresh ()
                                          (== result val)
                                          (c-reconstruct-bit-slices (c-store-prov st-end)))))))))))

;; ----------------------------------------------------------------------------
;; Public Relational C API (mirrors rust.scm)
;; ----------------------------------------------------------------------------

(define (c-eval program env result)
  ((vector-ref (c-make-evaluator program) 0) env result))

(define (c-call-eval program fn-name args result)
  ((vector-ref (c-make-evaluator program) 1) fn-name args result))

(define (c-infer-source-input source expected-output)
  (let ((prog (c-parse source)))
    (run 1 (input)
      (c-eval prog (list (cons #t input)) expected-output))))

(define (c-infer-source-inputs source expected-output)
  (let ((prog (c-parse source)))
    (run* (input)
      (c-eval prog (list (cons #t input)) expected-output))))

;; ----------------------------------------------------------------------------
;; CLI Entrypoint: `bazel-bin/scheme examples/c-minikanren/c.scm [file.c]`
;; ----------------------------------------------------------------------------

(define (c-read-file path)
  (call-with-input-file path
    (lambda (port)
      (let ((out (open-output-string)))
        (let loop ()
          (let ((ch (read-char port)))
            (if (eof-object? ch)
                (get-output-string out)
                (begin (write-char ch out) (loop)))))))))

(let ((args (command-line)))
  (when (and (pair? args) (pair? (cdr args)))
    (let* ((path (cadr args))
           (src (c-read-file path))
           (prog (c-parse src)))
      (display "Running ") (display path) (display " -> ")
      (write (run 1 (res) (c-eval prog '() res)))
      (newline))))
