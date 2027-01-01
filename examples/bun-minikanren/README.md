# Bun inside miniKanren

`examples/js-minikanren/js.scm` is the relational JavaScript interpreter. It now exposes a small
Bun host object inside the interpreted language, so the source runs through miniKanren itself:

```sh
bazel build //:scheme
bazel-bin/scheme examples/js-minikanren/js.scm
```

The supported Bun API currently includes `Bun.version`. The interpreter does not launch an external
Bun process. It represents the host object and its members as relational terms, which keeps the
execution inside the Truffle Scheme and miniKanren engine.
