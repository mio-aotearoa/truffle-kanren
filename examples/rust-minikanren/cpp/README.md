# C++ host interpreter for the Rust miniKanren subset

This standalone C++17 interpreter executes the same small Rust-like expression
subset used by the examples. It supports `fn main`, `let`, integer and boolean
literals, arithmetic, comparisons, blocks, and `if` expressions.

```sh
g++ -std=c++17 -O2 rust_interpreter.cpp -o rust-subset
./rust-subset demo.rs
# 43
```

The Scheme implementation remains the relational reference. This executable is
a native host counterpart for testing the syntax and evaluation examples.
