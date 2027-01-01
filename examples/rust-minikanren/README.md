# Relational Rust subset

This example evaluates a small Rust expression language through a miniKanren
goal. The evaluator is intentionally written without `eval`, `new Function`,
dynamic imports, or runtime-generated code, so Bun can compile it ahead of time.

The supported source forms are integer and boolean literals, variables, `+`,
`==`, `if` expressions, `let` bindings, and an optional `fn main() { ... }`
wrapper.

```sh
cd examples/rust-minikanren/bun
bun run cli.ts 'fn main() { let answer = 20 + 22; answer }'
bun run compile
./rust-minikanren 'fn main() { if true { 7 } else { 9 } }'
```

The `minikanren.ts` module supplies fair interleaving, occurs-checking
unification, fresh variables, conjunction, disjunction, and reification. The
Rust evaluator is a first relational target that can grow with additional AST
forms while keeping the search engine independent from the parser.

