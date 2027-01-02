"""Exposes upstream Linux and Bun source files pinned in flake.lock to Bazel tests.

No upstream Linux or Bun files are duplicated in this repository: flake.nix + flake.lock
are the single source of truth. Inside `nix develop`, LINUX_SRC and BUN_SRC already point
to the flake.lock /nix/store checkouts, so the repository rules symlink directly from them
with no network access. Outside Nix, the same locked revisions from flake.lock are fetched.
"""

_LINUX_FILES = [
    "include/asm-generic/bitops/__ffs.h",
    "include/asm-generic/bitops/__fls.h",
    "include/asm-generic/bitops/fls.h",
    "include/asm-generic/bitops/fls64.h",
    "include/asm-generic/getorder.h",
    "include/linux/align.h",
    "include/linux/const.h",
    "include/linux/err.h",
    "include/linux/kdev_t.h",
    "include/uapi/linux/const.h",
    "include/vdso/align.h",
    "include/vdso/const.h",
    "lib/hweight.c",
    "lib/math/gcd.c",
    "lib/math/int_pow.c",
    "lib/math/int_sqrt.c",
    "lib/math/lcm.c",
]

_BUN_FILES = [
    "src/aot/compile.rs",
    "src/aot/emit/functions.rs",
    "src/aot/emit/layout.rs",
    "src/aot/emit/mod.rs",
    "src/aot/emit/output.rs",
    "src/aot/emit/positions.rs",
    "src/aot/ir/body.rs",
    "src/aot/ir/body_decode.rs",
    "src/aot/ir/body_walk.rs",
    "src/aot/ir/finish.rs",
    "src/aot/ir/ids.rs",
    "src/aot/ir/name_class.rs",
    "src/aot/ir/property_keys.rs",
    "src/aot/ir/sections.rs",
    "src/aot/ir/wtf8.rs",
    "src/aot/lib.rs",
    "src/aot/lower/operator.rs",
    "src/aot/module_keys.rs",
]

def _flake_source_impl(rctx):
    lock = json.decode(rctx.read(rctx.attr.lock_file))
    locked = lock["nodes"][rctx.attr.node]["locked"]
    env_dir = rctx.os.environ.get(rctx.attr.env_var, "")
    owner = locked["owner"]
    repo = locked["repo"]
    rev = locked["rev"]

    for rel in rctx.attr.files:
        if env_dir:
            src = rctx.path(env_dir + "/" + rel)
            if not src.exists:
                fail("{}: expected {} in {}={}".format(rctx.name, rel, rctx.attr.env_var, env_dir))
            rctx.symlink(src, rel)
        else:
            if owner == "torvalds" and repo == "linux":
                url = "https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/plain/{}?id={}".format(rel, rev)
            else:
                url = "https://raw.githubusercontent.com/{}/{}/{}/{}".format(owner, repo, rev, rel)
            rctx.download(url = url, output = rel)

    exports = ",\n".join(['    "{}"'.format(f) for f in rctx.attr.files])
    rctx.file("BUILD.bazel", 'exports_files([\n{}\n], visibility = ["//visibility:public"])\n'.format(exports))

_flake_source_repo = repository_rule(
    implementation = _flake_source_impl,
    attrs = {
        "env_var": attr.string(mandatory = True),
        "files": attr.string_list(mandatory = True),
        "lock_file": attr.label(mandatory = True),
        "node": attr.string(mandatory = True),
    },
    environ = ["LINUX_SRC", "BUN_SRC"],
)

def _rustc_tool_impl(rctx):
    rustc = rctx.os.environ.get("RUSTC", "")
    if not rustc:
        found = rctx.which("rustc")
        rustc = str(found) if found else "rustc"
    linker = rctx.os.environ.get("RUSTC_LINKER", "")
    if linker:
        body = '#!/bin/sh\nexec "{}" -C linker="{}" "$@"\n'.format(rustc, linker)
    else:
        body = '#!/bin/sh\nexec "{}" "$@"\n'.format(rustc)
    rctx.file("rustc", body, executable = True)
    rctx.file("BUILD.bazel", 'exports_files(["rustc"], visibility = ["//visibility:public"])\n')

_rustc_tool_repo = repository_rule(
    implementation = _rustc_tool_impl,
    environ = ["RUSTC", "RUSTC_LINKER", "PATH"],
)

def _flake_sources_impl(_mctx):
    _flake_source_repo(
        name = "linux_src",
        env_var = "LINUX_SRC",
        files = _LINUX_FILES,
        lock_file = Label("//:flake.lock"),
        node = "linux",
    )
    _flake_source_repo(
        name = "bun_src",
        env_var = "BUN_SRC",
        files = _BUN_FILES,
        lock_file = Label("//:flake.lock"),
        node = "bun",
    )
    _rustc_tool_repo(name = "rustc_tool")

flake_sources = module_extension(implementation = _flake_sources_impl)
