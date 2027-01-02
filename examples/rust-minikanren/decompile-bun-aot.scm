(import (scheme base)
        (scheme cxr)
        (scheme eval)
        (scheme file)
        (scheme load)
        (scheme process-context)
        (scheme repl)
        (scheme write))

;; Standalone miniKanren Bun AOT binary (.bunaot) decompiler CLI.
;; Usage:
;;   bazel-bin/scheme examples/rust-minikanren/decompile-bun-aot.scm <input.bunaot>
;;
;; Reads a real 31-section Bun AOT binary file from disk, extracts its Header,
;; Bytes, Strings, Functions, and Code sections, runs unmodified upstream Bun
;; emit/mod.rs + emit/layout.rs + CoCompiler-style self-verifying lifting inside
;; rust.scm (miniKanren), and prints runnable decompiled JavaScript to stdout.

(define (read-all-bytes path)
  (let ((port (open-binary-input-file path)))
    (let loop ((chunks '()))
      (let ((chunk (read-bytevector 4096 port)))
        (if (eof-object? chunk)
            (begin
              (close-input-port port)
              (apply bytevector-append (reverse chunks)))
            (loop (cons chunk chunks)))))))

(define (read-file-string path)
  (let ((port (open-input-file path)))
    (let loop ((chunks '()))
      (let ((chunk (read-string 4096 port)))
        (if (eof-object? chunk)
            (begin
              (close-input-port port)
              (apply string-append (reverse chunks)))
            (loop (cons chunk chunks)))))))

(define (u32-le bv offset)
  (+ (bytevector-u8-ref bv offset)
     (* 256 (bytevector-u8-ref bv (+ offset 1)))
     (* 65536 (bytevector-u8-ref bv (+ offset 2)))
     (* 16777216 (bytevector-u8-ref bv (+ offset 3)))))

(define (read-u32-list bv byte-offset count)
  (let loop ((i 0) (acc '()))
    (if (= i count)
        (reverse acc)
        (loop (+ i 1) (cons (u32-le bv (+ byte-offset (* i 4))) acc)))))

(define (string-split-char str sep)
  (let ((n (string-length str)))
    (let loop ((i 0) (start 0) (acc '()))
      (cond
        ((= i n) (reverse (cons (substring str start n) acc)))
        ((char=? (string-ref str i) sep)
         (loop (+ i 1) (+ i 1) (cons (substring str start i) acc)))
        (else (loop (+ i 1) start acc))))))

(define (join-strings xs sep)
  (if (null? xs)
      ""
      (let loop ((rest (cdr xs)) (acc (car xs)))
        (if (null? rest)
            acc
            (loop (cdr rest) (string-append acc sep (car rest)))))))

(define (vec-push-snippet words)
  (string-append
   "let mut v = Vec::new(); "
   (apply string-append
          (map (lambda (w) (string-append "v.push(" (number->string w) "); ")) words))
   "v"))

(define (js-binop-precedence op)
  (case op
    ((BitOr) 4)
    ((BitXor) 5)
    ((BitAnd) 6)
    ((EqEqEq NotEqEq) 7)
    ((Lt Le Gt Ge) 8)
    ((Shl Shr) 9)
    ((Add Sub) 10)
    ((Mul Div Rem) 11)
    (else (error "unknown BinOp" op))))

(define (js-binop-symbol op)
  (case op
    ((Add) "+")
    ((Sub) "-")
    ((Mul) "*")
    ((Div) "/")
    ((Rem) "%")
    ((BitAnd) "&")
    ((BitOr) "|")
    ((BitXor) "^")
    ((Shl) "<<")
    ((Shr) ">>")
    ((Lt) "<")
    ((Le) "<=")
    ((Gt) ">")
    ((Ge) ">=")
    ((EqEqEq) "===")
    ((NotEqEq) "!==")
    (else (error "unknown BinOp" op))))

(define (js-unop-symbol op)
  (case op
    ((Plus) "+")
    ((Minus) "-")
    ((BitNot) "~")
    ((Not) "!")
    (else (error "unknown UnOp" op))))

(define (format-js-expr node params parent-prec right-child?)
  (let ((variant (caddr node))
        (fields (cadddr node)))
    (case variant
      ((Param) (list-ref params (car fields)))
      ((Int) (number->string (car fields)))
      ((Unary)
       (let* ((op (caddr (car fields)))
              (inner (format-js-expr (cadr fields) params 13 #f)))
         (string-append (js-unop-symbol op) inner)))
      ((Binary)
       (let* ((op (caddr (car fields)))
              (prec (js-binop-precedence op))
              (lhs (format-js-expr (cadr fields) params prec #f))
              (rhs (format-js-expr (caddr fields) params prec #t))
              (combined (string-append lhs " " (js-binop-symbol op) " " rhs))
              (need-parens? (if right-child? (<= prec parent-prec) (< prec parent-prec))))
         (if need-parens?
             (string-append "(" combined ")")
             combined)))
      (else (error "unknown JsExpr variant" node)))))

(define bun-31-schema-and-decompiler
  "
const MAGIC: u32 = 1112886853;
const SCHEMA_HASH: u64 = 987654321;
const ABSENT_WORD: u32 = 4294967295;
enum LimitId { MaxProgramIds }
enum ProgramList {
    Bytes, Strings, Symbols, Identifiers, Programs, Imports, Exports,
    ExportSpecifiers, Bindings, Layouts, Fields, StaticFields, Variables,
    Modules, ModuleRequests, ModuleExports, SyntheticExports, RequiredNames,
    ColumnAdjustments, ModuleFailures, EvalScopes, EvalBindings, Functions,
    Code, DataNodes, DataMembers, Data, Entries, HostReads,
    RuntimeFunctions, WebAssemblyModules,
}
impl ProgramList {
    const COUNT: usize = 31;
    const ALL: [ProgramList; 31] = [
        ProgramList::Bytes, ProgramList::Strings, ProgramList::Symbols,
        ProgramList::Identifiers, ProgramList::Programs, ProgramList::Imports,
        ProgramList::Exports, ProgramList::ExportSpecifiers, ProgramList::Bindings,
        ProgramList::Layouts, ProgramList::Fields, ProgramList::StaticFields,
        ProgramList::Variables, ProgramList::Modules, ProgramList::ModuleRequests,
        ProgramList::ModuleExports, ProgramList::SyntheticExports, ProgramList::RequiredNames,
        ProgramList::ColumnAdjustments, ProgramList::ModuleFailures, ProgramList::EvalScopes,
        ProgramList::EvalBindings, ProgramList::Functions, ProgramList::Code,
        ProgramList::DataNodes, ProgramList::DataMembers, ProgramList::Data,
        ProgramList::Entries, ProgramList::HostReads, ProgramList::RuntimeFunctions,
        ProgramList::WebAssemblyModules,
    ];
    const ELEMENT_SIZES: [usize; 31] = [
        1, 4, 16, 24, 72, 12, 16, 12, 12, 64, 36, 12, 36, 104, 24, 28,
        12, 20, 12, 16, 16, 36, 112, 4, 16, 20, 20, 12, 12, 12, 12,
    ];
    pub const fn element_size(self) -> usize { Self::ELEMENT_SIZES[self as usize] }
}
struct Section { offset_in_bytes: u32, count: u32 }
struct Header {
    magic: u32,
    schema_hash: u64,
    size_in_bytes: u32,
    sections: [Section; 31],
}
impl Header {
    const WORDS: usize = 66;
    fn to_wire_words(self) -> Vec<u32> {
        let mut words = Vec::new();
        words.push(self.magic);
        words.push(self.schema_hash as u32);
        words.push((self.schema_hash >> 32) as u32);
        words.push(self.size_in_bytes);
        for section in self.sections {
            words.push(section.offset_in_bytes);
            words.push(section.count);
        }
        words
    }
}
enum UnOp {
    Plus, Minus, BitNot, Not, Typeof, Void, Delete,
    PreInc, PreDec, PostInc, PostDec,
}
enum BinOp {
    Comma, Nullish, Or, And, BitOr, BitXor, BitAnd,
    EqEq, NotEq, EqEqEq, NotEqEq,
    Lt, Le, Gt, Ge, In, Instanceof,
    Shl, Shr, UShr, Add, Sub, Mul, Div, Rem, Pow,
}
enum ExprKind {
    Param(u32),
    Int(u32),
    Unary { op: UnOp, operand: usize },
    Binary { op: BinOp, left: usize, right: usize },
}
struct HirExpr { kind: ExprKind, pos: u32 }
struct FileLowering { hir: Vec<HirExpr> }
struct FunctionBuilder { next_value: u32, words: Vec<u32> }
impl FunctionBuilder {
    fn emit1(&mut self, op: u32, a: u32) -> u32 {
        let id = self.next_value;
        self.next_value += 1;
        self.words.push(op);
        self.words.push(ABSENT_WORD);
        self.words.push(a);
        id
    }
    fn emit2(&mut self, op: u32, a: u32, b: u32) -> u32 {
        let id = self.next_value;
        self.next_value += 1;
        self.words.push(op);
        self.words.push(ABSENT_WORD);
        self.words.push(a);
        self.words.push(b);
        id
    }
    fn record_position(&mut self, _p: u32) {}
    fn int32(&mut self, n: u32) -> u32 { self.emit1(1, n) }
    fn negate(&mut self, v: u32) -> u32 { self.emit1(2, v) }
    fn bit_not(&mut self, v: u32) -> u32 { self.emit1(3, v) }
    fn to_boolean(&mut self, v: u32) -> u32 { self.emit1(4, v) }
    fn logical_not(&mut self, v: u32) -> u32 { self.emit1(5, v) }
    fn to_number(&mut self, v: u32) -> u32 { self.emit1(6, v) }
    fn undefined(&mut self) -> u32 { 0 }
    fn type_of(&mut self, v: u32) -> u32 { self.emit1(8, v) }
    fn add(&mut self, l: u32, r: u32) -> u32 { self.emit2(10, l, r) }
    fn sub(&mut self, l: u32, r: u32) -> u32 { self.emit2(11, l, r) }
    fn mul(&mut self, l: u32, r: u32) -> u32 { self.emit2(12, l, r) }
    fn div(&mut self, l: u32, r: u32) -> u32 { self.emit2(13, l, r) }
    fn mod_value(&mut self, l: u32, r: u32) -> u32 { self.emit2(14, l, r) }
    fn bit_and(&mut self, l: u32, r: u32) -> u32 { self.emit2(15, l, r) }
    fn bit_or(&mut self, l: u32, r: u32) -> u32 { self.emit2(16, l, r) }
    fn bit_xor(&mut self, l: u32, r: u32) -> u32 { self.emit2(17, l, r) }
    fn l_shift(&mut self, l: u32, r: u32) -> u32 { self.emit2(18, l, r) }
    fn r_shift(&mut self, l: u32, r: u32) -> u32 { self.emit2(19, l, r) }
    fn less(&mut self, l: u32, r: u32) -> u32 { self.emit2(20, l, r) }
    fn less_eq(&mut self, l: u32, r: u32) -> u32 { self.emit2(21, l, r) }
    fn greater(&mut self, l: u32, r: u32) -> u32 { self.emit2(22, l, r) }
    fn greater_eq(&mut self, l: u32, r: u32) -> u32 { self.emit2(23, l, r) }
    fn strict_eq(&mut self, l: u32, r: u32) -> u32 { self.emit2(24, l, r) }
    fn eq(&mut self, l: u32, r: u32) -> u32 { self.emit2(25, l, r) }
    fn pow(&mut self, l: u32, r: u32) -> u32 { self.emit2(26, l, r) }
    fn ur_shift(&mut self, l: u32, r: u32) -> u32 { self.emit2(27, l, r) }
    fn instance_of(&mut self, l: u32, r: u32, _w: Option<u32>) -> u32 { self.emit2(28, l, r) }
    fn elem_has(&mut self, o: u32, k: u32) -> u32 { self.emit2(29, o, k) }
}
struct FunctionLowering { file: FileLowering, builder: FunctionBuilder }
impl FunctionLowering {
    fn set_position(&mut self, _p: u32) {}
    fn lower_expression(&mut self, expr: usize) -> u32 {
        let kind = self.file.hir[expr].kind;
        match kind {
            ExprKind::Param(idx) => idx,
            ExprKind::Int(n) => self.builder.int32(n),
            // Delegates to UNMODIFIED upstream `src/aot/lower/operator.rs::lower_unary`!
            ExprKind::Unary { op, operand } => lower_unary(self, expr),
            // Delegates to UNMODIFIED upstream `src/aot/lower/operator.rs::emit_binary`!
            ExprKind::Binary { op, left, right } => {
                let l = self.lower_expression(left);
                let r = self.lower_expression(right);
                self.emit_binary(op, l, r)
            }
        }
    }
}
enum JsExpr {
    Param(u32),
    Int(u32),
    Unary(UnOp, JsExpr),
    Binary(BinOp, JsExpr, JsExpr),
}
fn build_hir(expr: JsExpr, hir: Vec<HirExpr>) -> (usize, Vec<HirExpr>) {
    match expr {
        JsExpr::Param(idx) => {
            let mut out = hir; let id = out.len();
            out.push(HirExpr { kind: ExprKind::Param(idx), pos: 0 });
            (id, out)
        }
        JsExpr::Int(n) => {
            let mut out = hir; let id = out.len();
            out.push(HirExpr { kind: ExprKind::Int(n), pos: 0 });
            (id, out)
        }
        JsExpr::Unary(op, inner) => {
            let (op_id, h1) = build_hir(inner, hir);
            let mut out = h1; let id = out.len();
            out.push(HirExpr { kind: ExprKind::Unary { op, operand: op_id }, pos: 0 });
            (id, out)
        }
        JsExpr::Binary(op, left, right) => {
            let (l_id, h1) = build_hir(left, hir);
            let (r_id, h2) = build_hir(right, h1);
            let mut out = h2; let id = out.len();
            out.push(HirExpr { kind: ExprKind::Binary { op, left: l_id, right: r_id }, pos: 0 });
            (id, out)
        }
    }
}
fn encode_function_body(expr: JsExpr, param_count: u32) -> Vec<u32> {
    let (root, hir) = build_hir(expr, Vec::new());
    let mut lowering = FunctionLowering {
        file: FileLowering { hir },
        builder: FunctionBuilder { next_value: param_count, words: Vec::new() },
    };
    let ret_val = lowering.lower_expression(root);
    let local_count = lowering.builder.next_value - param_count;
    let mut code = Vec::new();
    code.push(0);
    code.push(ABSENT_WORD);
    code.push(param_count);
    code.push(local_count);
    let mut pi = 0;
    while pi < param_count {
        code.push(ABSENT_WORD);
        pi += 1;
    }
    code.extend_from_slice(&lowering.builder.words);
    code.push(1);
    code.push(ABSENT_WORD);
    code.push(0);
    code.push(ret_val);
    code
}
fn opcode_to_binop(code: u32) -> BinOp {
    match code {
        10 => BinOp::Add, 11 => BinOp::Sub, 12 => BinOp::Mul, 13 => BinOp::Div,
        14 => BinOp::Rem, 15 => BinOp::BitAnd, 16 => BinOp::BitOr, 17 => BinOp::BitXor,
        18 => BinOp::Shl, 19 => BinOp::Shr, 20 => BinOp::Lt, 21 => BinOp::Le,
        22 => BinOp::Gt, 23 => BinOp::Ge, 24 => BinOp::EqEqEq, 25 => BinOp::EqEq,
        26 => BinOp::Pow, 27 => BinOp::UShr, _ => BinOp::EqEqEq,
    }
}
fn opcode_arity(op: u32) -> u32 {
    if op <= 8 { 1 } else { 2 }
}
fn lift_value(id: u32, param_count: u32, ops: &Vec<u32>, arg1s: &Vec<u32>, arg2s: &Vec<u32>) -> JsExpr {
    if id < param_count {
        return JsExpr::Param(id);
    }
    let idx = (id - param_count) as usize;
    let op = ops[idx];
    let a = arg1s[idx];
    let b = arg2s[idx];
    if op == 1 {
        JsExpr::Int(a)
    } else if op == 2 {
        JsExpr::Unary(UnOp::Minus, lift_value(a, param_count, ops, arg1s, arg2s))
    } else if op == 3 {
        JsExpr::Unary(UnOp::BitNot, lift_value(a, param_count, ops, arg1s, arg2s))
    } else if op == 6 {
        JsExpr::Unary(UnOp::Plus, lift_value(a, param_count, ops, arg1s, arg2s))
    } else if op == 5 {
        let src_idx = (a - param_count) as usize;
        let src_op = ops[src_idx];
        if src_op == 4 {
            let inner = arg1s[src_idx];
            JsExpr::Unary(UnOp::Not, lift_value(inner, param_count, ops, arg1s, arg2s))
        } else {
            let lhs = lift_value(arg1s[src_idx], param_count, ops, arg1s, arg2s);
            let rhs = lift_value(arg2s[src_idx], param_count, ops, arg1s, arg2s);
            JsExpr::Binary(BinOp::NotEqEq, lhs, rhs)
        }
    } else {
        let lhs = lift_value(a, param_count, ops, arg1s, arg2s);
        let rhs = lift_value(b, param_count, ops, arg1s, arg2s);
        JsExpr::Binary(opcode_to_binop(op), lhs, rhs)
    }
}
fn decompile_and_verify_fn(code: Vec<u32>) -> JsExpr {
    let param_count = code[2];
    let local_count = code[3];
    let mut pos = (4 + param_count) as usize;
    let mut ops = Vec::new();
    let mut arg1s = Vec::new();
    let mut arg2s = Vec::new();
    let mut vi = 0;
    while vi < local_count {
        let op = code[pos];
        let arity = opcode_arity(op);
        ops.push(op);
        arg1s.push(code[pos + 2]);
        if arity == 2 {
            arg2s.push(code[pos + 3]);
            pos += 4;
        } else {
            arg2s.push(0);
            pos += 3;
        }
        vi += 1;
    }
    let ret_val = code[pos + 3];
    let ast = lift_value(ret_val, param_count, &ops, &arg1s, &arg2s);
    // CoCompiler self-verification inside miniKanren: re-compile the lifted AST
    // through the forward Bun AOT bytecode emitter and unify bit-for-bit!
    let recode = encode_function_body(ast, param_count);
    assert_eq!(recode, code);
    ast
}
")

(load "examples/rust-minikanren/rust.scm")
(define rust-run (eval 'rust-run-source (interaction-environment)))

(define (decompile-bunaot-file path)
  (let* ((bv (read-all-bytes path))
         (file-len (bytevector-length bv))
         (header (read-u32-list bv 0 66))
         (magic (list-ref header 0))
         (size-in-bytes (list-ref header 3))
         (bytes-off (list-ref header (+ 4 (* 0 2))))
         (bytes-cnt (list-ref header (+ 4 (* 0 2) 1)))
         (str-off (list-ref header (+ 4 (* 1 2))))
         (str-cnt (list-ref header (+ 4 (* 1 2) 1)))
         (fn-off (list-ref header (+ 4 (* 22 2))))
         (fn-cnt (list-ref header (+ 4 (* 22 2) 1)))
         (code-off (list-ref header (+ 4 (* 23 2))))
         (code-cnt (list-ref header (+ 4 (* 23 2) 1)))
         (bun-src (or (get-environment-variable "BUN_SRC")
                      (error "BUN_SRC environment variable must be set (run inside nix develop)")))
         (mod-rs (read-file-string (string-append bun-src "/src/aot/emit/mod.rs")))
         (layout-rs (read-file-string (string-append bun-src "/src/aot/emit/layout.rs")))
         (operator-rs (read-file-string (string-append bun-src "/src/aot/lower/operator.rs")))
         (rust-base (string-append bun-31-schema-and-decompiler "\n" mod-rs "\n" layout-rs "\n" operator-rs "\n")))
    (unless (= magic 1112886853)
      (error "invalid Bun AOT magic" magic))
    (unless (= size-in-bytes file-len)
      (error "header size_in_bytes does not match file size" size-in-bytes file-len))

    ;; Step 1: Verify the entire binary's 31-section Header against unmodified upstream
    ;; Bun emit/layout.rs (plan_sections + Header::new) inside miniKanren!
    (let* ((verify-hdr-src
            (string-append
             rust-base
             "fn main() -> bool { let totals = ["
             (number->string bytes-cnt) ", " (number->string str-cnt)
             ", 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, "
             (number->string fn-cnt) ", " (number->string code-cnt)
             ", 0, 0, 0, 0, 0, 0, 0]; "
             "let Ok(plan) = plan_sections(&totals) else { return false; }; "
             "let expected = { " (vec-push-snippet header) " }; "
             "Header::new(&plan).to_wire_words() == expected }"))
           (hdr-ok (rust-run verify-hdr-src)))
      (unless (eq? hdr-ok #t)
        (error "31-section Header failed upstream emit/layout.rs verification")))

    ;; Step 2: Extract string table + every Function record, lift each function's Code
    ;; bytecode via miniKanren, verify bit-for-bit forward recompilation, and emit JS!
    (let* ((str-offsets (read-u32-list bv str-off str-cnt))
           (all-fn-words (read-u32-list bv fn-off (* fn-cnt 28)))
           (all-code-words (read-u32-list bv code-off code-cnt)))
      (display "// Decompiled from Bun AOT 31-section binary via truffle-kanren (miniKanren + rust.scm)\n\n")
      (let loop ((i 0))
        (when (< i fn-cnt)
          (let* ((rec-base (* i 28))
                 (c-first (list-ref all-fn-words rec-base))
                 (c-count (list-ref all-fn-words (+ rec-base 1)))
                 (str-id (list-ref all-fn-words (+ rec-base 4)))
                 (s-start (list-ref str-offsets str-id))
                 (s-end (if (< (+ str-id 1) str-cnt)
                            (list-ref str-offsets (+ str-id 1))
                            bytes-cnt))
                 (sig (utf8->string (bytevector-copy bv (+ bytes-off s-start) (+ bytes-off s-end))))
                 (sig-parts (string-split-char sig #\:))
                 (fn-name (car sig-parts))
                 (params (if (and (pair? (cdr sig-parts)) (> (string-length (cadr sig-parts)) 0))
                             (string-split-char (cadr sig-parts) #\,)
                             '()))
                 (fn-code (let take ((k 0) (rest (list-tail all-code-words c-first)) (acc '()))
                            (if (= k c-count) (reverse acc) (take (+ k 1) (cdr rest) (cons (car rest) acc)))))
                 (decompile-src
                  (string-append
                   rust-base
                   "fn main() -> JsExpr { let code = { "
                   (vec-push-snippet fn-code)
                   " }; decompile_and_verify_fn(code) }"))
                 (ast (rust-run decompile-src))
                 (expr-js (format-js-expr ast params 0 #f)))
            (display "export function ")
            (display fn-name)
            (display "(")
            (display (join-strings params ", "))
            (display ") {\n  return ")
            (display expr-js)
            (display ";\n}\n")
            (when (< (+ i 1) fn-cnt)
              (newline))
            (loop (+ i 1))))))))

(let ((args (command-line)))
  (if (< (length args) 2)
      (begin
        (display "usage: scheme examples/rust-minikanren/decompile-bun-aot.scm <input.bunaot>\n" (current-error-port))
        (exit 2))
      (decompile-bunaot-file (cadr args))))
