# Relational Rust subset

`rust.scm` is a Rust source interpreter written in Scheme on top of the
repository's `(minikanren)` engine. It tokenizes and parses the supported
source syntax, then evaluates the resulting AST through relational goals.

The current source syntax includes integer, boolean and string literals, variables,
arithmetic, equality, `let`, `if`, blocks, typed `struct` declarations, struct
literals, `enum` declarations with unit, tuple, or named-field variants, `Enum::Variant`
constructors, field access, arrays and indexing, tuples, references, closures,
calls, and match patterns. Integer division truncates toward zero.
Boolean expressions support `&&`, `||`, and `!`, with short-circuit evaluation.
The lexer skips line comments and nested block comments. Double-quoted strings
accept Unicode text, line breaks and the escapes `\"`, `\'`, `\\`, `\n`, `\r`,
`\t` and `\0`. CRLF line breaks become LF. Raw strings, byte strings, hex and
Unicode escapes, and string continuation escapes are outside this subset.
[Rust string literals](https://doc.rust-lang.org/reference/expressions/literal-expr.html#string-literal-expressions)

Named functions can call themselves or other functions declared in their
scope, including declarations after `main` or later in the same block.
Initialized `const` items can hold integers or fixed arrays of integers or
enum values with literal lengths. The initializer can use literals, constant
paths, arithmetic, integer casts, and indexing. It runs in its declaration
scope, independently of local variables and the caller's store. A struct or
enum can declare associated constants and instance methods in an `impl` block
in the same item scope. Use `Type::CONST` to read an associated constant.
Methods can refer to their implementing type as `Self`. Method calls support
a by-value `self` receiver and run in the declaration scope with the caller's
current store. The subset accepts `pub`, `pub(...)`, and `const fn` declarations on
top-level items, inherent `impl` items, and struct fields. Outer attributes
(`#[...]`) are accepted on items, `#[cfg(test)]` items (such as `mod tests`)
are skipped, and `use ...;` imports are ignored when surrounding declarations
are in scope. Method dispatch
reports ambiguity when the source declares the receiver's type name in more
than one scope. [Rust constant items](https://doc.rust-lang.org/reference/items/constant-items.html) ·
[Inherent implementations](https://doc.rust-lang.org/reference/items/implementations.html#inherent-implementations)

Closures such as `|x| x + offset` and `|| offset` capture local bindings
lexically. Fixed arrays apply `.map` to each element in order and return an
array of the same length. [Rust closures](https://doc.rust-lang.org/reference/expressions/closure-expr.html) ·
[Rust array `map`](https://doc.rust-lang.org/std/primitive.array.html#method.map)

`[value; length]` repeats a value using a constant length expression, such as
`ProgramList::COUNT`. An ordinary value expression runs once in the current
store, including when the length is zero. Repeat lengths use Scheme's
`make-list` range of 0 through 2,147,483,647.
[Rust array expressions](https://doc.rust-lang.org/reference/expressions/array-expr.html#array-expressions)

An initialized `let mut` local can be assigned with `name = expression`.
Closures capture its lexical location, so successive calls see updates and
the enclosing expression sees the final value. Each relational answer has
its own immutable store. The interpreter models assignment to named locals.
Assignments through references, fields, and indexes, and Rust's borrow
checking, are outside this subset. [Rust assignment](https://doc.rust-lang.org/reference/expressions/operator-expr.html#assignment-expressions)

`match` commits to the first matching arm. During backward execution, a later
arm yields an answer only if the resulting bindings rule out every earlier arm.
A binding directly in a function body can use
`let Ok(value) = expression else { return error; };`. The failure expression
returns from that function before the remaining statements run.
[Rust let statements](https://doc.rust-lang.org/reference/statements.html#let-statements)

The layout regression evaluates Bun's unchanged `plan_sections` and
`round_up` with three section types both forward and backward—solving unknown
section counts and alignment offsets via `(minikanren)`'s suspended-goal
constraints (`delay-goal`). In addition, `flake.nix` and `flake.lock` pin
upstream `oven-sh/bun` at commit `8d5672c5529049f1a9a3453d07e6cd6a1564abc7`
(exposed as `$BUN_SRC` inside `nix develop` and `@bun_src` in Bazel via
`bazel/flake_sources.bzl`, without duplicating upstream files in git).
`rust.scm` parses **100% of all 578 `.rs` files (174,860 lines)** in Bun's
entire `src/aot/` compiler crate verbatim, and
`tests/scheme/test/RustMiniKanrenRealBunTest.java` executes unmodified
`src/aot/emit/layout.rs`, `src/aot/emit/mod.rs`, `src/aot/module_keys.rs`,
`src/aot/ir/name_class.rs`, `src/aot/ir/property_keys.rs`, and
`src/aot/ir/sections.rs` forward and in reverse (including Bun's full
31-variant `ProgramList` schema, `const fn` keyword tables, mutable
`SectionWriter`, and reverse `Loader`/`PropertyKeyKind` synthesis).
`tests/scheme/test/RustMiniKanrenBunOracleDecompileTest.java` further compiles
12 unmodified upstream Bun AOT files (`emit/{mod,layout,output,functions}.rs`,
`ir/{body,body_decode,body_walk,ids,name_class,property_keys,sections}.rs`,
`module_keys.rs`) with flake-pinned `rustc --edition=2024`
(`//tests:bun_aot_oracle`), compiles real JS expressions to validated 31-section
Bun AOT binary images (Header + Functions + SSA Code bytecode) asserting
bit-for-bit equivalence against `rust.scm`, runs the forward compiler backward
on logic holes, and performs CoCompiler-style structural decompilation of
arbitrary `rustc`-compiled JS binary images back to canonical JS source with
bit-for-bit round-trip re-compilation—using `ParallelKanren`'s adaptive lazy
multi-core pool (`createLazy` / `mapOrdered`) to stay single-core for small
queries and fan out across CPU cores when beneficial.
[Bun's AOT emitter layout](https://github.com/oven-sh/bun/blob/8d5672c5529049f1a9a3453d07e6cd6a1564abc7/src/aot/emit/layout.rs#L135-L160) ·
[Section indexes](https://github.com/oven-sh/bun/blob/8d5672c5529049f1a9a3453d07e6cd6a1564abc7/src/aot/emit/layout.rs#L60-L61) ·
[Header-size constant](https://github.com/oven-sh/bun/blob/8d5672c5529049f1a9a3453d07e6cd6a1564abc7/src/aot/emit/layout.rs#L14) ·
[`byte_count`](https://github.com/oven-sh/bun/blob/8d5672c5529049f1a9a3453d07e6cd6a1564abc7/src/aot/emit/layout.rs#L162-L164)

The interpreter checks `u64` bounds at function parameters and returns, and
implements `u64`'s `saturating_add` and `saturating_mul` methods. Casts with
`as` take an exact integer or a fieldless enum value and support signed and
unsigned 8-, 16-, 32-, 64-, and 128-bit targets. `usize` and `isize` use
64 bits. Within a lexically scoped enum declaration, the first implicit
discriminant is zero and each following implicit discriminant is one greater
than its predecessor. Unit-only enums can also use explicit decimal integers
with an optional leading `-`, within the `isize` range. The variant carries its
discriminant from construction to cast. Enum representation attributes are
outside this subset. Division by zero and invalid
`u64` boundary values produce no answer. Other type
annotations are parsed as syntax, and ordinary integer arithmetic uses
Scheme's exact integers. [Rust numeric casts](https://doc.rust-lang.org/reference/expressions/operator-expr.html#numeric-cast),
[Rust enum casts](https://doc.rust-lang.org/reference/expressions/operator-expr.html#enum-cast),
[Rust `u64` methods](https://doc.rust-lang.org/std/primitive.u64.html#method.saturating_mul).

Function and field annotations accept immutable references, arrays, slices,
tuples, and generic types such as `Result<Layout, i32>`. An array accessed
through an immutable reference supports ordinary indexing.

For the same integer targets, `TYPE::try_from(value)` checks whether an
evaluated integer fits. It returns `Result::Ok(value)` for a representable
value and `Result::Err` with an opaque `TryFromIntError` payload otherwise.
Both variants work with the existing qualified `match` patterns.
[Rust `TryFrom`](https://doc.rust-lang.org/std/convert/trait.TryFrom.html)

A call to `.expect(message)` on a `Result` evaluates the receiver and then the
string message.
It returns the payload of `Result::Ok` and produces no answer for `Result::Err`,
whose Rust behavior is a panic.
[Rust `Result::expect`](https://doc.rust-lang.org/std/result/enum.Result.html#method.expect)

Executing the full compiler requires crate and module loading, a Rust type
and memory model, and the JavaScriptCore backend.

Run the demonstrations, the checked-in Rust source file, and the standalone
Bun AOT `.bunaot` binary decompiler CLI with the Scheme launcher:

```sh
bazel build //:scheme //tests:bun_aot_oracle
bazel-bin/scheme examples/rust-minikanren/rust.scm
bazel-bin/scheme examples/rust-minikanren/rust.scm examples/rust-minikanren/source-demo.rs

# End-to-end compile a real JS module -> .bunaot binary -> decompile back to runnable JS:
bazel-bin/tests/bun-aot-oracle/bun_aot_oracle compile-file examples/rust-minikanren/sample-program.js /tmp/program.bunaot
bazel-bin/scheme examples/rust-minikanren/decompile-bun-aot.scm /tmp/program.bunaot > /tmp/decompiled.js
```

To analyze a Linux x86-64 executable containing a single Bun native AOT v6 image,
use the Java CLI and a Capstone 5 shared library. This example uses the library
from the repository's pinned nixpkgs.

```sh
nix develop
bazel build //:decompile_bun_native //:scheme
capstone=$(nix build --no-link --print-out-paths --impure --expr \
  '(builtins.getFlake (toString ./.)).inputs.nixpkgs.legacyPackages.${builtins.currentSystem}.capstone')
bazel-bin/decompile_bun_native /path/to/executable --capstone "$capstone/lib/libcapstone.so" \
  --jobs 4 --cfg functions.jsonl.gz --verified-javascript functions.mjs
```

Use `--verified-javascript` to turn supported native functions into Bun IR
bodies and run the pinned Bun `src/aot/lower/operator.rs` under the miniKanren
Rust interpreter. The Scheme decompiler renders an expression after lowering
it back to the same body words. This mode handles straight-line expressions,
including register projections and supported boxed Int32 operations.
`--bun-ir FILE` saves the bodies in Scheme datum form. To run verification
separately, use `bazel-bin/scheme examples/rust-minikanren/decompile-bun-aot.scm
--body-stream FILE`.

`bazel test //:bun_aot_image_test //:bun_aot_lift_test //:bun_aot_native_test`
runs the Java image, lifting, and control-flow tests without Capstone. To test
the Java-to-Scheme workflow as well, run
`bazel run //:bun_aot_native_test -- "$capstone/lib/libcapstone.so"`.

The native command scans the function table and prints a coverage summary.
Use `--function INDEX` to inspect specific entries, repeating the option as
needed. Each JSON Lines record includes the function index, code offset,
link-time addresses, decoded blocks, transfers, and any decoding issues.
Indirect transfers have an unknown target. Direct calls are treated as
potentially returning, including calls to runtime helpers. Output paths must
be new files. The input executable is read as data.

Use `--javascript FILE` for direct Java lifting. This output models the primary
native result for functions whose reachable paths it could translate. It
handles register operations, tagged primitive comparisons, Int32 operations and
direct branches in a subset of Bun's native calling convention. Parameters correspond to native argument
registers and expect the entry's specialized input types. Export names use
function table indexes.
The control-flow output also covers functions with calls, memory accesses,
and other operations that have no JavaScript recovery yet.

The Scheme entry point for source held in a string is `(rust-run-source source)`.

The evaluator is relational in both directions. `(rust-synthesize-value 42)`
holds the result fixed and searches for an expression AST that evaluates to it.
`(rust-infer-double-input 42)` runs the relational function
`fn(x) { x + x }` backward and returns `21`.

The interpreter does not invoke an external Bun process.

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

Enum variants participate in exact, wildcard, and payload-binding matches.
Named-field constructors evaluate fields in source order. Patterns identify
each field by name and can bind it with field shorthand. Struct literals
also support shorthand such as `SectionPlan { sections, size_in_bytes }`.

```scheme
(rust-run-source
  "enum Maybe { None, Some(i32) } fn main() { match Maybe::Some(42) { Maybe::Some(42) => 1, Maybe::None => 0, _ => 2 } }")
;; => 1

(rust-run-source
  "enum Maybe { None, Some(i32) } fn main() { match Maybe::Some(42) { Maybe::Some(x) => x + 1, _ => 0 } }")
;; => 43

(rust-run-source
  "enum EmitError { ProgramTooLarge { bytes: u64 } } fn main() { let error = EmitError::ProgramTooLarge { bytes: 42 }; match error { EmitError::ProgramTooLarge { bytes } => bytes } }")
;; => 42
```

Tuple patterns use the same bindings:

```scheme
(rust-run-source
  "fn main() { match (40, 2) { (x, 2) => x + 2, _ => 0 } }")
;; => 42
```
