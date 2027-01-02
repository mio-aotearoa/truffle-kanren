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
  and function-like `#define` macros (including `##` token pasting), `#undef`,
  `#ifdef`/`#ifndef`/`#if`/`#else`/`#elif`/`#endif` (with `defined(...)` and
  constant expression evaluation), real `#include <...>` / `#include "..."`
  directory & in-memory include resolution, and default x86-64 kernel macros
  (`BITS_PER_LONG`, `PAGE_SHIFT`, `ULONG_MAX`, `NULL`, `true`, `false`,
  `likely`, `unlikely`, `READ_ONCE`, `WRITE_ONCE`, `EXPORT_SYMBOL*`, `swap`).
- **Types & Declarations:** standard and Linux kernel integer types (`u8`..`u64`,
  `s8`..`s64`, `__u8`..`__u64`, `size_t`, `ssize_t`, `uid_t`, `gid_t`, `pid_t`,
  `umode_t`, `dev_t`, `gfp_t`, `bool`, ...), pointers, arrays, `struct`,
  `union`, `enum`, `typedef`, GNU `typeof`/`__typeof__`, GNU statement
  expressions `({ ... })`, GNU Elvis `a ? : b`, designated initializers
  (`.field = ...`, `[idx] = ...`), compound literals, `sizeof`, `offsetof`,
  `container_of`, casts (including pointer↔integer casts for `ERR_PTR`/`PTR_ERR`),
  and Linux qualifiers/attributes (`static`, `inline`, `__always_inline`,
  `__user`, `__percpu`, `__attribute_const__`, `__attribute__((...))`, ...).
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

## Real Unmodified Linux Kernel v7.4 Sources (`flake.lock`)

Rather than duplicating Linux kernel files in this repository, `flake.nix` and
`flake.lock` pin upstream `torvalds/linux` (`v7.4`) and expose it as
`$LINUX_SRC` inside `nix develop` (and `@linux_src` in Bazel via
`bazel/flake_sources.bzl`). `tests/scheme/test/CMiniKanrenRealLinuxTest.java`
executes 17 unmodified upstream files both forward and in reverse:

- `include/asm-generic/getorder.h`, `include/asm-generic/bitops/{__ffs,__fls,fls,fls64}.h` (`get_order`, `fls64`, `__fls`, `__ffs`)
- `include/linux/kdev_t.h` (`MKDEV`, `new_encode_dev`, `new_decode_dev`, `old_decode_dev` — pure symbolic reverse)
- `include/linux/err.h` (`ERR_PTR`, `PTR_ERR`, `IS_ERR` — pure symbolic reverse)
- `include/linux/align.h`, `include/vdso/align.h`, `include/linux/const.h`, `include/vdso/const.h`, `include/uapi/linux/const.h` (`ALIGN`, `IS_ALIGNED`)
- `lib/math/gcd.c`, `lib/math/lcm.c` (`gcd`, `lcm`, `lcm_not_zero`)
- `lib/math/int_sqrt.c` (`int_sqrt`)
- `lib/math/int_pow.c` (`int_pow`)
- `lib/hweight.c` (`__sw_hweight8`..`__sw_hweight64`)

## Run from CLI

```sh
bazel build //:scheme
bazel-bin/scheme examples/c-minikanren/c.scm examples/c-minikanren/linux-mini-kernel.c
```
