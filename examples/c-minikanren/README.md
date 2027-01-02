# Relational C (Linux Kernel C) Interpreter

`c.scm` is a GNU C11 / Linux-kernel-C source interpreter written in R7RS Scheme
on top of `truffle-kanren`'s `(minikanren)` engine. It preprocesses, tokenizes,
parses, and evaluates C programs through relational goals so Linux kernel C code
can run **both forward and in reverse**.

## Architecture & Transparent Record Types

`c.scm` leverages `truffle-kanren`'s transparent R7RS `define-record-type`
support (`MiniKanrenPrimitives` unifies, occurs-checks, and reifies `SRecord`
fields directly) for its core runtime values, types, store, control-flow
signals, and bit-slice provenance:

- **Values:** `<c-ptr>` (address + target type), `<c-struct-ref>`, `<c-fn-ref>`
- **Types:** `<c-type-void>`, `<c-type-int>`, `<c-type-ptr>`, `<c-type-array>`,
  `<c-type-struct>`, `<c-type-union>`, `<c-type-enum>`, `<c-field-info>`
- **Persistent Store:** `<c-store>` (immutable flat slot-addressed memory so
  pointer writes, struct mutations, and array updates backtrack cleanly across
  `conde`/`disj` branches)
- **Control Flow & Provenance:** `<c-return>`, `<c-goto>`, `<c-prov-shr>`,
  `<c-prov-and-slice>`, `<c-prov-shl-slice>`

## Supported C / Linux Kernel Subset

- **Preprocessor:** line continuations, `/* ... */` and `//` comments, object
  and function-like `#define` macros, `#undef`, `#ifdef`/`#ifndef`/`#if`/`#else`/
  `#elif`/`#endif`, `#include`/`#pragma` skipping, and default kernel macros
  (`NULL`, `true`, `false`, `likely`, `unlikely`, `READ_ONCE`, `WRITE_ONCE`).
- **Types & Declarations:** standard and Linux kernel integer types (`u8`..`u64`,
  `s8`..`s64`, `__u8`..`__u64`, `size_t`, `ssize_t`, `uid_t`, `gid_t`, `pid_t`,
  `umode_t`, `dev_t`, `gfp_t`, `bool`, ...), pointers, arrays, `struct`,
  `union`, `enum`, `typedef`, designated initializers (`.field = ...`,
  `[idx] = ...`), compound literals, `sizeof`, `offsetof`, `container_of`,
  casts, and Linux qualifiers/attributes (`static`, `inline`, `__always_inline`,
  `__user`, `__attribute__((...))`, ...).
- **Control Flow:** C99 mixed declarations/statements, `if`/`else`, `while`,
  `do`/`while`, `for`, `switch`/`case`/`default` (with fall-through and
  relational `=/=` default exclusion), `break`, `continue`, `return`, and
  **`goto label;` / `label:`** (for Linux kernel `goto out_err;` paths).
- **Bidirectional & Reverse Constraints:**
  - Exact arithmetic (`+`, `-`, `*`) and bitwise (`^`, `~`, `<<`, disjoint `|`)
    inversions via `delay-goal`.
  - Relational `if`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||`, `switch`, and
    relational array indexing over unbound indices.
  - **Bit-slice provenance reconstruction**: tracks `(v >> shift) & mask` and
    `(x << k) | low` slices so 4-level x86-64 page-table walks (`pgd`/`pud`/
    `pmd`/`pte` + page offset) and `MKDEV(major, minor)` invert in $O(1)$
    without brute-force enumeration.

## Linux Kernel Reverse Execution (`linux-mini-kernel.c`)

`examples/c-minikanren/linux-mini-kernel.c` models real Linux kernel subsystems
and runs both forward and in reverse:

- **x86-64 4-level page-table walk (`walk_page_table`):** given physical address
  `0x20042`, synthesizes the exact 48-bit virtual address `0x40403042`; also
  synthesizes `-EFAULT` / `-EACCES` permission violations.
- **Buddy allocator (`find_buddy_pfn`, `get_order`):** XOR inversion from buddy
  PFN back to page PFN, and reverse order-to-size synthesis.
- **VFS DAC permissions (`generic_permission`):** synthesizes denied/granted
  `MAY_READ`/`MAY_WRITE`/`MAY_EXEC` masks, UIDs, and `CAP_DAC_OVERRIDE` bypasses.
- **`mmap` validation (`do_mmap_validate`):** runs `goto out_err;` paths in
  reverse to synthesize W^X `-EACCES` and invalid `-EINVAL` flag combinations.
- **CFS scheduler (`sched_nice_to_weight`), `MKDEV`, `container_of`, and
  `sys_dispatch`:** inverts nice-to-weight lookups, `dev_t` bitfields, and
  unknown syscall numbers through `switch`.

## Run from CLI

```sh
bazel build //:scheme
bazel-bin/scheme examples/c-minikanren/c.scm examples/c-minikanren/linux-mini-kernel.c
```
