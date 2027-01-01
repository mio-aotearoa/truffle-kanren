# Relational Rust subset

`rust.scm` is a Rust source interpreter written in Scheme on top of the
repository's `(minikanren)` engine. It tokenizes and parses the supported
source syntax, then evaluates the resulting AST through relational goals.

The current source syntax includes integer and boolean literals, variables,
arithmetic, equality, `let`, `if`, blocks, and an optional `fn main` wrapper.
The relational AST evaluator also includes tuples, references, closures, calls,
and match patterns.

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
