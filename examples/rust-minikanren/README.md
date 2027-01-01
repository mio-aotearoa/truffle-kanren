# Relational Rust subset

`rust.scm` is a Rust source interpreter written in Scheme on top of the
repository's `(minikanren)` engine. It tokenizes and parses the supported
source syntax, then evaluates the resulting AST through relational goals.

The current source syntax includes integer and boolean literals, variables,
arithmetic, equality, `let`, `if`, blocks, typed `struct` declarations, struct
literals, `enum` declarations with unit or tuple variants, `Enum::Variant`
constructors, field access, typed function parameters, and an optional `fn main`
return types, and an optional `fn main` wrapper. Array literals and indexing are
also supported, along with unary numeric negation. The relational AST
evaluator includes tuples, references, closures, calls, and match patterns.
The comparison operators include `==`, `!=`, `<`, `<=`, `>`, and `>=`.
Boolean expressions support `&&`, `||`, and `!`.
Top-level helper functions can be declared before `main` and called from it.

Run the checked-in source fixture with the Scheme launcher after building it:

```sh
bazel build //:scheme
bazel-bin/scheme examples/rust-minikanren/rust.scm
```

The parser fixture is `source-demo.rs`. The interpreter's source entry point is
`(rust-run-source source)`.

The evaluator is relational in both directions. `(rust-synthesize-value 42)`
holds the result fixed and searches for an expression AST that evaluates to it.
`(rust-infer-double-input 42)` runs the relational function
`fn(x) { x + x }` backward and returns `21`.

The C++ directory contains a small host-language counterpart for comparing
source execution. Neither implementation invokes an external Bun process.

Source-level backward execution uses `_` as a logic hole:

```scheme
(rust-infer-source-input
  "fn main() { let twice = fn(x) { x + x }; twice(_) }"
  42)
;; => 21
```

Struct fields remain relational. The same source parser can run a field access
forward and solve a logic hole backward:

```scheme
(rust-run-source
  "struct Point { x: i32, y: i32 } fn main() { let p = Point { x: 20, y: 22 }; p.x + p.y }")
;; => 42

(rust-infer-source-input
  "struct Point { x: i32, y: i32 } fn main() { Point { x: _, y: 22 }.x }"
  42)
;; => 42
```

Array indexing uses the same relational evaluator:

```scheme
(rust-run-source "fn main() { let xs = [40, 2]; xs[0] + xs[1] }")
;; => 42

(rust-infer-source-input "fn main() { [_][0] }" 42)
;; => 42
```

Unit and tuple enum variants participate in exact, wildcard, and payload-binding matches:

```scheme
(rust-run-source
  "enum Maybe { None, Some(i32) } fn main() { match Maybe::Some(42) { Maybe::Some(42) => 1, Maybe::None => 0, _ => 2 } }")
;; => 1

(rust-run-source
  "enum Maybe { None, Some(i32) } fn main() { match Maybe::Some(42) { Maybe::Some(x) => x + 1, _ => 0 } }")
;; => 43
```

Tuple patterns use the same bindings:

```scheme
(rust-run-source
  "fn main() { match (40, 2) { (x, 2) => x + 2, _ => 0 } }")
;; => 42
```
