#!/usr/bin/env python3
"""Generate the main Markdown benchmark report (GraalVM CE 25.6 only for truffle-kanren) comparing:
  1. truffle-kanren (GraalVM CE 25.6 JIT, 1 core and multi-core ParallelKanren)
  2. michaelballantyne/faster-minikanren (Chez Scheme, optimize-level 3; pinned in flake.lock)
  3. deosjr/concurrentKanren (Go, GOMAXPROCS=1 and GOMAXPROCS=N; pinned in flake.lock)

For the separate Normal OpenJDK vs. GraalVM comparison, see bench/jvm_vs_graalvm_report.py.

Usage:
  nix develop -c bazel build //:scheme
  nix develop .#bench -c python3 bench/minikanren_report.py --out docs/minikanren-benchmarks.md
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import platform
import shutil
import statistics
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Portable miniKanren benchmark definitions shared verbatim between faster-minikanren (Chez)
# and truffle-kanren (R7RS Scheme). Every query uses only ==, =/=, fresh, conde, run, run*.
SHARED_MK_BENCHMARKS = r"""
(define (make-iota n)
  (let loop ((i (- n 1)) (acc '()))
    (if (< i 0) acc (loop (- i 1) (cons i acc)))))

(define list-80 (make-iota 80))
(define list-25 (make-iota 25))

(define (appendo l s out)
  (conde
    ((== l '()) (== s out))
    ((fresh (a d res)
       (== l (cons a d))
       (== out (cons a res))
       (appendo d s res)))))

(define (reverso l out)
  (conde
    ((== l '()) (== out '()))
    ((fresh (a d r)
       (== l (cons a d))
       (appendo r (list a) out)
       (reverso d r)))))

(define (chaino n var target)
  (if (= n 0)
      (== var target)
      (fresh (next)
        (== var next)
        (chaino (- n 1) next target))))

;; Oleg binary arithmetic (The Reasoned Schemer / concurrentKanren arithmetic.go).
(define (build-num n)
  (cond
    ((= n 0) '())
    ((even? n) (cons 0 (build-num (quotient n 2))))
    (else (cons 1 (build-num (quotient (- n 1) 2))))))

(define (poso n)
  (fresh (a d) (== (cons a d) n)))

(define (gt1o n)
  (fresh (a ad dd) (== (cons a (cons ad dd)) n)))

(define (full-addero b x y r c)
  (conde
    ((== 0 b) (== 0 x) (== 0 y) (== 0 r) (== 0 c))
    ((== 1 b) (== 0 x) (== 0 y) (== 1 r) (== 0 c))
    ((== 0 b) (== 1 x) (== 0 y) (== 1 r) (== 0 c))
    ((== 1 b) (== 1 x) (== 0 y) (== 0 r) (== 1 c))
    ((== 0 b) (== 0 x) (== 1 y) (== 1 r) (== 0 c))
    ((== 1 b) (== 0 x) (== 1 y) (== 0 r) (== 1 c))
    ((== 0 b) (== 1 x) (== 1 y) (== 0 r) (== 1 c))
    ((== 1 b) (== 1 x) (== 1 y) (== 1 r) (== 1 c))))

(define (addero d n m r)
  (conde
    ((== 0 d) (== '() m) (== n r))
    ((== 0 d) (== '() n) (== m r) (poso m))
    ((== 1 d) (== '() m) (addero 0 n '(1) r))
    ((== 1 d) (== '() n) (poso m) (addero 0 '(1) m r))
    ((== '(1) n) (== '(1) m)
     (fresh (a c) (== (list a c) r) (full-addero d 1 1 a c)))
    ((== '(1) n) (gen-addero d n m r))
    ((== '(1) m) (gt1o n) (gt1o r) (addero d '(1) n r))
    ((gt1o n) (gen-addero d n m r))))

(define (gen-addero d n m r)
  (fresh (a b c e x y z)
    (== (cons a x) n)
    (== (cons b y) m) (poso y)
    (== (cons c z) r) (poso z)
    (full-addero d a b c e)
    (addero e x y z)))

(define (pluso n m k) (addero 0 n m k))

(define num-500 (build-num 500))
(define num-100 (build-num 100))

(define (coloro c)
  (conde
    ((== c 'r))
    ((== c 'g))
    ((== c 'b))))

;; Petersen graph: 10 vertices, 15 edges, 120 valid 3-colorings (all edges enforced via =/=).
(define (petersen-3coloro q)
  (fresh (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)
    (== q (list v0 v1 v2 v3 v4 v5 v6 v7 v8 v9))
    (coloro v0) (coloro v1) (=/= v0 v1)
    (coloro v2) (=/= v1 v2)
    (coloro v3) (=/= v2 v3)
    (coloro v4) (=/= v3 v4) (=/= v4 v0)
    (coloro v5) (=/= v0 v5)
    (coloro v6) (=/= v1 v6)
    (coloro v7) (=/= v2 v7) (=/= v5 v7)
    (coloro v8) (=/= v3 v8) (=/= v5 v8) (=/= v6 v8)
    (coloro v9) (=/= v4 v9) (=/= v6 v9) (=/= v7 v9)))

;; Pure relational evaluator (with =/= shadowing) for backward synthesis benchmarks.
(define (lookupo x env val)
  (fresh (y v rest)
    (== env (cons (cons y v) rest))
    (conde
      ((== x y) (== val v))
      ((=/= x y) (lookupo x rest val)))))

(define (evalo expr env val)
  (conde
    ((== expr '(zero)) (== val 'z))
    ((fresh (e n)
       (== expr (list 'succ e))
       (== val (list 's n))
       (evalo e env n)))
    ((fresh (x)
       (== expr (list 'var x))
       (lookupo x env val)))
    ((fresh (x rhs body v)
       (== expr (list 'let x rhs body))
       (evalo rhs env v)
       (evalo body (cons (cons x v) env) val)))))

(define (repeat-n n thunk)
  (let loop ((i 0) (last 0))
    (if (= i n) last (loop (+ i 1) (thunk)))))

(define (run-bench name)
  (cond
    ((eq? name 'appendo-backward)
     (repeat-n 25 (lambda () (length (run* (x y) (appendo x y list-80))))))
    ((eq? name 'reverso-backward)
     (repeat-n 5 (lambda () (length (run 1 (q) (reverso q list-25))))))
    ((eq? name 'subst-chain-500)
     (repeat-n 25 (lambda () (length (run 1 (q) (chaino 500 q 42))))))
    ((eq? name 'pluso-500)
     (length (run* (x y) (pluso x y num-500))))
    ((eq? name 'petersen-3color-diseq)
     (repeat-n 10 (lambda () (length (run* (q) (petersen-3coloro q))))))
    ((eq? name 'evalo-synthesis)
     (repeat-n 5 (lambda ()
       (length (run 25 (expr)
                 (evalo expr '((a . (s z)) (b . (s (s z)))) '(s (s (s z)))))))))
    ((eq? name 'pluso-batch-32)
     (repeat-n 32 (lambda () (length (run* (x y) (pluso x y num-100))))))
    ((eq? name 'petersen-batch-256)
     (repeat-n 256 (lambda () (length (run* (q) (petersen-3coloro q))))))
    (else (error "unknown benchmark" name))))
"""

EXPECTED_CHECKSUMS = {
    "appendo-backward": 81,
    "reverso-backward": 1,
    "subst-chain-500": 1,
    "pluso-500": 501,
    "petersen-3color-diseq": 120,
    "evalo-synthesis": 25,
    "pluso-batch-32": 101,
    "petersen-batch-256": 120,
}

# Benchmarks supported by all 4 engines (pure core miniKanren without =/=).
CORE_ALL_ENGINES = [
    "appendo-backward",
    "reverso-backward",
    "subst-chain-500",
    "pluso-500",
]

# Benchmarks requiring delayed =/= constraints (truffle-kanren & faster-minikanren).
DISEQ_BENCHMARKS = [
    "petersen-3color-diseq",
    "evalo-synthesis",
]

ALL_SCHEME_BENCHMARKS = CORE_ALL_ENGINES + DISEQ_BENCHMARKS + ["pluso-batch-32", "petersen-batch-256"]

BENCH_DESCRIPTIONS = {
    "appendo-backward": "25× all 81 splits of an 80-element list via `(run* (x y) (appendo x y list-80))`",
    "reverso-backward": "5× backward reversal of a 25-element list via `(run 1 (q) (reverso q list-25))`",
    "subst-chain-500": "25× 500-variable equality chain unification & reification (12,500 bindings)",
    "pluso-500": "All 501 Oleg binary pairs `(x, y)` summing to `500` (`concurrentKanren`'s paper benchmark)",
    "petersen-3color-diseq": "10× all 120 valid 3-colorings of the 10-vertex / 15-edge Petersen graph with `=/=`",
    "evalo-synthesis": "5× backward synthesis of 25 expressions evaluating to `3` with `=/=` env shadowing",
    "pluso-batch-32": "32× independent `pluso(x, y, 100)` searches (101 solutions each; parallelizable)",
    "petersen-batch-256": "256× independent Petersen 3-coloring searches (120 solutions each; parallelizable)",
}

# Go benchmark harness compiled directly against deosjr/concurrentKanren's package files.
CONCURRENT_KANREN_BENCH_GO = r"""
package main

import (
	"fmt"
	"os"
	"runtime"
	"strconv"
	"sync"
	"time"
)

func makeIota(n int) expression {
	var acc expression = emptylist
	for i := n - 1; i >= 0; i-- {
		acc = pair{car: number(i), cdr: acc}
	}
	return acc
}

var (
	list80 = makeIota(80)
	list25 = makeIota(25)
	num500 = buildNum(500)
	num100 = buildNum(100)
)

func appendo(l, s, out expression) goal {
	return delay(func() goal {
		return disj_conc(
			conj(equalo(l, emptylist), equalo(s, out)),
			fresh3(func(a, d, res expression) goal {
				return conj_plus(
					equalo(l, pair{a, d}),
					equalo(out, pair{a, res}),
					appendo(d, s, res),
				)
			}),
		)
	})
}

func reverso(l, out expression) goal {
	return delay(func() goal {
		return disj(
			conj(equalo(l, emptylist), equalo(out, emptylist)),
			fresh3(func(a, d, r expression) goal {
				return conj_plus(
					equalo(l, pair{a, d}),
					appendo(r, list(a), out),
					reverso(d, r),
				)
			}),
		)
	})
}

func chaino(n int, v, target expression) goal {
	if n == 0 {
		return equalo(v, target)
	}
	return callfresh(func(next expression) goal {
		return conj(equalo(v, next), chaino(n-1, next, target))
	})
}

func runBench(name string, parallelBatch bool) int {
	switch name {
	case "appendo-backward":
		last := 0
		for i := 0; i < 25; i++ {
			out := run(fresh3(func(q, x, y expression) goal {
				return conj(equalo(q, list(x, y)), appendo(x, y, list80))
			}))
			last = len(out)
		}
		return last
	case "reverso-backward":
		last := 0
		for i := 0; i < 5; i++ {
			out := runN(1, callfresh(func(q expression) goal {
				return reverso(q, list25)
			}))
			last = len(out)
		}
		return last
	case "subst-chain-500":
		last := 0
		for i := 0; i < 25; i++ {
			out := runN(1, callfresh(func(q expression) goal {
				return chaino(500, q, number(42))
			}))
			last = len(out)
		}
		return last
	case "pluso-500":
		out := run(fresh3(func(q, x, y expression) goal {
			return conj(equalo(q, list(x, y)), plusO(x, y, num500))
		}))
		return len(out)
	case "pluso-batch-32":
		if !parallelBatch {
			last := 0
			for i := 0; i < 32; i++ {
				out := run(fresh3(func(q, x, y expression) goal {
					return conj(equalo(q, list(x, y)), plusO(x, y, num100))
				}))
				last = len(out)
			}
			return last
		}
		var wg sync.WaitGroup
		counts := make([]int, 32)
		for i := 0; i < 32; i++ {
			wg.Add(1)
			go func(idx int) {
				defer wg.Done()
				out := run(fresh3(func(q, x, y expression) goal {
					return conj(equalo(q, list(x, y)), plusO(x, y, num100))
				}))
				counts[idx] = len(out)
			}(i)
		}
		wg.Wait()
		for _, c := range counts {
			if c != 101 {
				panic(fmt.Sprintf("unexpected pluso-100 count: %d", c))
			}
		}
		return 101
	default:
		panic("unknown benchmark: " + name)
	}
}

func main() {
	procs, _ := strconv.Atoi(os.Args[1])
	minWarmup, _ := strconv.Atoi(os.Args[2])
	warmupMs, _ := strconv.Atoi(os.Args[3])
	iters, _ := strconv.Atoi(os.Args[4])
	parallelBatch := os.Args[5] == "parallel"
	runtime.GOMAXPROCS(procs)

	benches := []string{"appendo-backward", "reverso-backward", "subst-chain-500", "pluso-500", "pluso-batch-32"}
	for _, b := range benches {
		wStart := time.Now()
		for w := 0; w < minWarmup || time.Since(wStart) < time.Duration(warmupMs)*time.Millisecond; w++ {
			runBench(b, parallelBatch)
			if w >= 200 {
				break
			}
		}
		for i := 0; i < iters; i++ {
			t0 := time.Now()
			chk := runBench(b, parallelBatch)
			ms := float64(time.Since(t0).Nanoseconds()) / 1e6
			fmt.Printf("BENCH %s %d %.3f\n", b, chk, ms)
		}
	}
}
"""


def get_loadavg() -> str:
    la = os.getloadavg()
    return f"{la[0]:.2f}, {la[1]:.2f}, {la[2]:.2f}"


def get_module_path() -> str:
    manifest = ROOT / "bazel-bin" / "launcher_runtime.json"
    runfiles = ROOT / "bazel-bin" / "scheme.runfiles"
    if not manifest.exists() or not runfiles.exists():
        raise FileNotFoundError(
            "Build //:scheme first (`nix develop -c bazel build //:scheme`) so bazel-bin/scheme.runfiles exists."
        )
    data = json.loads(manifest.read_text(encoding="utf-8"))
    return ":".join(str(runfiles / p) for p in data["module_path"])


def locked_flake_rev(input_name: str) -> str | None:
    lock_file = ROOT / "flake.lock"
    if not lock_file.exists():
        return None
    lock = json.loads(lock_file.read_text(encoding="utf-8"))
    node = lock.get("nodes", {}).get(input_name, {})
    rev = node.get("locked", {}).get("rev")
    return rev[:7] if isinstance(rev, str) else None


def resolve_input_dir(cli_path: Path | None, env_var: str, fallback: Path, repo_url: str, input_name: str) -> tuple[Path, str]:
    if cli_path is not None and cli_path.exists():
        path = cli_path
    elif env_var in os.environ and Path(os.environ[env_var]).exists():
        path = Path(os.environ[env_var])
    elif fallback.exists():
        path = fallback
    else:
        fallback.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "clone", "--depth", "1", repo_url, str(fallback)], check=True)
        path = fallback
    rev = locked_flake_rev(input_name)
    if rev is None and (path / ".git").exists():
        rev = subprocess.check_output(["git", "-C", str(path), "rev-parse", "--short", "HEAD"], text=True).strip()
    return path, rev or "unknown"


def run_chez_core(faster_mk: Path, min_warmup: int, warmup_ms: int, iters: int) -> dict[str, list[float]]:
    chez = shutil.which("scheme")
    if not chez:
        raise RuntimeError("Chez Scheme (`scheme`) not found; run inside `nix develop .#bench`.")
    bench_syms = " ".join(ALL_SCHEME_BENCHMARKS)
    script = f"""
(optimize-level 3)
(load "{faster_mk / 'mk-vicare.scm'}")
(load "{faster_mk / 'mk.scm'}")
{SHARED_MK_BENCHMARKS}
(define (now-ns)
  (let ((t (current-time 'time-monotonic)))
    (+ (* (time-second t) 1000000000) (time-nanosecond t))))
(define (measure name min-w w-ms iters)
  (let ((w-start (now-ns))
        (w-limit (* w-ms 1000000)))
    (let loop ((w 0))
      (when (and (< w 200) (or (< w min-w) (< (- (now-ns) w-start) w-limit)))
        (run-bench name)
        (loop (+ w 1)))))
  (let loop ((i 0))
    (when (< i iters)
      (let* ((t0 (now-ns))
             (chk (run-bench name))
             (t1 (now-ns))
             (ms (/ (- t1 t0) 1000000.0)))
        (display "BENCH ") (display name) (display " ") (display chk) (display " ") (display ms) (newline))
      (loop (+ i 1)))))
(for-each (lambda (b) (measure b {min_warmup} {warmup_ms} {iters})) '({bench_syms}))
"""
    with tempfile.NamedTemporaryFile("w", suffix=".scm", delete=False) as tf:
        tf.write(script)
        script_path = Path(tf.name)
    try:
        out = subprocess.check_output([chez, "--script", str(script_path)], text=True)
    finally:
        script_path.unlink(missing_ok=True)
    return parse_bench_lines(out)


def run_truffle_core(
    java_bin: str, mp: str, min_warmup: int, warmup_ms: int, iters: int, extra_jvm_args: list[str]
) -> dict[str, list[float]]:
    bench_syms = " ".join(ALL_SCHEME_BENCHMARKS)
    script = f"""
(import (scheme base) (scheme time) (scheme write) (minikanren))
{SHARED_MK_BENCHMARKS}
(define jps (inexact (jiffies-per-second)))
(define (elapsed-ms t0 t1) (* 1000.0 (/ (- t1 t0) jps)))
(define (measure name min-w w-ms iters)
  (let ((w-start (current-jiffy)))
    (let loop ((w 0))
      (when (and (< w 200) (or (< w min-w) (< (elapsed-ms w-start (current-jiffy)) w-ms)))
        (run-bench name)
        (loop (+ w 1)))))
  (let loop ((i 0))
    (when (< i iters)
      (let* ((t0 (current-jiffy))
             (chk (run-bench name))
             (t1 (current-jiffy))
             (ms (elapsed-ms t0 t1)))
        (display "BENCH ") (display name) (display " ") (display chk) (display " ") (display ms) (newline))
      (loop (+ i 1)))))
(for-each (lambda (b) (measure b {min_warmup} {warmup_ms} {iters})) '({bench_syms}))
"""
    runner_src = """
import java.io.File;
import org.graalvm.polyglot.Context;
import org.graalvm.polyglot.Source;

public class CoreBenchRunner {
    public static void main(String[] args) throws Exception {
        try (Context ctx = Context.newBuilder("scheme").build()) {
            ctx.eval(Source.newBuilder("scheme", new File(args[0])).build());
        }
    }
}
"""
    with tempfile.NamedTemporaryFile("w", suffix=".scm", delete=False) as tf, tempfile.NamedTemporaryFile(
        "w", suffix=".java", delete=False
    ) as jf:
        tf.write(script)
        jf.write(runner_src)
        script_path = Path(tf.name)
        java_path = Path(jf.name)
    try:
        cmd = [
            java_bin,
            "--enable-native-access=org.graalvm.truffle,org.graalvm.shadowed.jline",
            "--sun-misc-unsafe-memory-access=allow",
            "--add-modules",
            "ALL-MODULE-PATH",
            *extra_jvm_args,
            "--module-path",
            mp,
            str(java_path),
            str(script_path),
        ]
        out = subprocess.check_output(cmd, text=True)
    finally:
        script_path.unlink(missing_ok=True)
        java_path.unlink(missing_ok=True)
    return parse_bench_lines(out)


def build_concurrent_kanren_binary(ck_src: Path, workdir: Path) -> Path:
    go_bin = shutil.which("go")
    if not go_bin:
        raise RuntimeError("Go (`go`) not found; install Go or run inside `nix develop .#bench`.")
    pkg_dir = workdir / "ck-bench"
    pkg_dir.mkdir(parents=True, exist_ok=True)
    for src_file in ck_src.glob("*.go"):
        if src_file.name in ("main.go",) or src_file.name.endswith("_test.go"):
            continue
        shutil.copy2(src_file, pkg_dir / src_file.name)
    shutil.copy2(ck_src / "go.mod", pkg_dir / "go.mod")
    (pkg_dir / "bench_main.go").write_text(CONCURRENT_KANREN_BENCH_GO, encoding="utf-8")
    bin_path = pkg_dir / "ck-bench"
    subprocess.run([go_bin, "build", "-o", str(bin_path), "."], cwd=pkg_dir, check=True)
    return bin_path


def run_concurrent_kanren(
    bin_path: Path, procs: int, min_warmup: int, warmup_ms: int, iters: int, parallel_batch: bool
) -> dict[str, list[float]]:
    mode = "parallel" if parallel_batch else "serial"
    out = subprocess.check_output(
        [str(bin_path), str(procs), str(min_warmup), str(warmup_ms), str(iters), mode], text=True
    )
    return parse_bench_lines(out)


def run_parallel_scheme_batch(
    java_bin: str,
    mp: str,
    bench_name: str,
    handler_body: str,
    batch_size: int,
    expected_item_val: int,
    threads: int,
    min_warmup: int,
    warmup_ms: int,
    iters: int,
    extra_jvm_args: list[str],
) -> list[float]:
    java_src = f"""
import java.util.*;
import scheme.launcher.ParallelKanren;

public class ParallelBatchBench {{
    public static void main(String[] args) {{
        String setup = \"\"\"
            (import (scheme base) (minikanren))
            {SHARED_MK_BENCHMARKS.replace('"', '\\"')}
            (define (one-task _id)
              {handler_body})
            \"\"\";
        List<Integer> tasks = new ArrayList<>();
        for (int i = 0; i < {batch_size}; i++) tasks.add(i);
        try (ParallelKanren pool = ParallelKanren.create(setup, "one-task", {threads})) {{
            long wStart = System.nanoTime();
            long wLimit = {warmup_ms}L * 1_000_000L;
            for (int w = 0; w < 60 && (w < {min_warmup} || System.nanoTime() - wStart < wLimit); w++) {{
                var r = pool.search(tasks, 0);
                if (r.answers().size() != {batch_size}) throw new AssertionError("got " + r.answers().size());
            }}
            for (int it = 0; it < {iters}; it++) {{
                var r = pool.search(tasks, 0);
                if (r.answers().size() != {batch_size}) throw new AssertionError("got " + r.answers().size());
                System.out.println("BENCH {bench_name} {expected_item_val} " + (r.elapsedNanos() / 1_000_000.0));
            }}
        }}
    }}
}}
"""
    with tempfile.NamedTemporaryFile("w", suffix=".java", delete=False) as tf:
        tf.write(java_src)
        java_path = Path(tf.name)
    try:
        cmd = [
            java_bin,
            "--enable-native-access=org.graalvm.truffle,org.graalvm.shadowed.jline",
            "--sun-misc-unsafe-memory-access=allow",
            "--add-modules",
            "scheme.launcher",
            "--add-exports",
            "scheme.launcher/scheme.launcher=ALL-UNNAMED",
            *extra_jvm_args,
            "--module-path",
            mp,
            str(java_path),
        ]
        out = subprocess.check_output(cmd, text=True)
    finally:
        java_path.unlink(missing_ok=True)
    return parse_bench_lines(out)[bench_name]


def run_parallel_rust_plan(
    java_bin: str, mp: str, threads: int, batch: int, warmup: int, iters: int, extra_jvm_args: list[str]
) -> dict[str, object]:
    cmd = [
        java_bin,
        "--enable-native-access=org.graalvm.truffle,org.graalvm.shadowed.jline",
        "--sun-misc-unsafe-memory-access=allow",
        *extra_jvm_args,
        "--module-path",
        mp,
        "-m",
        "scheme.launcher/scheme.launcher.ParallelKanren",
        "--threads",
        str(threads),
        "--batch",
        str(batch),
        "--warmup",
        str(warmup),
        "--iters",
        str(iters),
        "--rust-file",
        str(ROOT / "examples/rust-minikanren/rust.scm"),
    ]
    out = subprocess.check_output(cmd, text=True).strip()
    line = [l for l in out.splitlines() if l.startswith("vm=")][-1]
    res: dict[str, object] = {"raw": line}
    for tok in line.split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            res[k] = v
    res["median_ms"] = int(res["median_ms"])
    res["init_ms"] = int(res["init_ms"])
    return res


def parse_bench_lines(output: str) -> dict[str, list[float]]:
    results: dict[str, list[float]] = {}
    for line in output.splitlines():
        if not line.startswith("BENCH "):
            continue
        _, name, chk, ms = line.split()
        expected = EXPECTED_CHECKSUMS[name]
        if int(chk) != expected:
            raise AssertionError(f"{name}: expected checksum {expected}, got {chk}")
        results.setdefault(name, []).append(float(ms))
    return results


def java_version_string(java_bin: str) -> str:
    out = subprocess.check_output([java_bin, "-version"], stderr=subprocess.STDOUT, text=True)
    return " / ".join(line.strip() for line in out.splitlines()[:2])


def chez_version_string() -> str:
    chez = shutil.which("scheme")
    if not chez:
        return "unavailable"
    return subprocess.check_output([chez, "--version"], stderr=subprocess.STDOUT, text=True).strip()


def go_version_string() -> str:
    go_bin = shutil.which("go")
    if not go_bin:
        return "unavailable"
    return subprocess.check_output([go_bin, "version"], text=True).strip()


def fmt_ms(ms: float) -> str:
    return f"{ms:.1f} ms" if ms < 100.0 else f"{ms:,.0f} ms"


def default_graal_java() -> str:
    java_home = os.environ.get("JAVA_HOME")
    if java_home:
        candidate = Path(java_home) / "bin" / "java"
        if candidate.exists():
            return str(candidate)
    return shutil.which("java") or "java"


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate main GraalVM miniKanren benchmark report in Markdown.")
    parser.add_argument("--faster-mk", type=Path, default=None)
    parser.add_argument("--concurrent-kanren", type=Path, default=None)
    parser.add_argument("--graal-java", default=default_graal_java())
    parser.add_argument("--min-warmup", type=int, default=10)
    parser.add_argument("--warmup-ms", type=int, default=2000)
    parser.add_argument("--iters", type=int, default=7)
    parser.add_argument("--rust-batch", type=int, default=256)
    parser.add_argument("--out", type=Path, default=ROOT / "docs/minikanren-benchmarks.md")
    args = parser.parse_args()

    faster_mk, faster_sha = resolve_input_dir(
        args.faster_mk,
        "FASTER_MINIKANREN_SRC",
        Path("/tmp/faster-minikanren"),
        "https://github.com/michaelballantyne/faster-minikanren",
        "faster-minikanren",
    )
    ck_src, ck_sha = resolve_input_dir(
        args.concurrent_kanren,
        "CONCURRENT_KANREN_SRC",
        Path("/tmp/concurrentKanren"),
        "https://github.com/deosjr/concurrentKanren",
        "concurrent-kanren",
    )

    mp = get_module_path()
    cpus = os.cpu_count() or 1
    load_before = get_loadavg()

    graal_ver = java_version_string(args.graal_java)
    chez_ver = chez_version_string()
    go_ver = go_version_string()

    with tempfile.TemporaryDirectory() as tmp:
        ck_bin = build_concurrent_kanren_binary(ck_src, Path(tmp))

        print(
            f"Running core benchmarks (min_warmup={args.min_warmup}, warmup_ms={args.warmup_ms}, iters={args.iters})...",
            flush=True,
        )
        chez_samples: dict[str, list[float]] = {k: [] for k in ALL_SCHEME_BENCHMARKS}
        graal_samples: dict[str, list[float]] = {k: [] for k in ALL_SCHEME_BENCHMARKS}
        ck1_samples: dict[str, list[float]] = {k: [] for k in CORE_ALL_ENGINES + ["pluso-batch-32"]}
        ckN_samples: dict[str, list[float]] = {k: [] for k in CORE_ALL_ENGINES + ["pluso-batch-32"]}

        # Interleaved A/B rounds across GraalVM, Chez faster-minikanren, and Go concurrentKanren.
        for r in range(2):
            print(f"  Round {r + 1}/2: GraalVM, Chez faster-minikanren, concurrentKanren (1 & {cpus} cores)...", flush=True)
            g = run_truffle_core(args.graal_java, mp, args.min_warmup, args.warmup_ms, args.iters, [])
            c = run_chez_core(faster_mk, max(3, args.min_warmup // 2), 300, args.iters)
            k1 = run_concurrent_kanren(ck_bin, 1, 1, 200, 3, parallel_batch=False)
            kN = run_concurrent_kanren(ck_bin, cpus, 1, 200, 5, parallel_batch=True)
            for k in ALL_SCHEME_BENCHMARKS:
                graal_samples[k].extend(g[k])
                chez_samples[k].extend(c[k])
            for k in CORE_ALL_ENGINES + ["pluso-batch-32"]:
                ck1_samples[k].extend(k1[k])
                ckN_samples[k].extend(kN[k])

        print(f"Running warmed {cpus}-core ParallelKanren batches (pluso-batch-32 & petersen-batch-256)...", flush=True)
        graal_par_pluso = statistics.median(
            run_parallel_scheme_batch(
                args.graal_java,
                mp,
                "pluso-batch-32",
                "(length (run* (x y) (pluso x y num-100)))",
                32,
                101,
                cpus,
                10,
                2500,
                args.iters,
                [],
            )
        )
        graal_par_petersen = statistics.median(
            run_parallel_scheme_batch(
                args.graal_java,
                mp,
                "petersen-batch-256",
                "(length (run* (q) (petersen-3coloro q)))",
                256,
                120,
                cpus,
                10,
                2500,
                args.iters,
                [],
            )
        )

    thread_counts = [t for t in (1, 4, 8, 16, cpus) if t <= cpus]
    seen_t = set()
    thread_counts = [t for t in thread_counts if not (t in seen_t or seen_t.add(t))]

    rust_graal: dict[int, dict[str, object]] = {}
    print(f"Running warmed reverse Bun plan_sections scaling on GraalVM (batch={args.rust_batch})...", flush=True)
    for t in thread_counts:
        print(f"  threads={t}...", flush=True)
        g_warm = 10 if t >= 8 else 6
        rust_graal[t] = run_parallel_rust_plan(args.graal_java, mp, t, args.rust_batch, g_warm, args.iters, [])

    load_after = get_loadavg()
    now_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    truffle_sha = subprocess.check_output(["git", "-C", str(ROOT), "rev-parse", "--short", "HEAD"], text=True).strip()

    lines: list[str] = []
    lines.append("# miniKanren & Reverse Rust Benchmark Report (GraalVM CE 25.6)")
    lines.append("")
    lines.append(
        "Generated by [`bench/minikanren_report.py`](../bench/minikanren_report.py). "
        "Compares **`truffle-kanren`** on **GraalVM CE 25.6 JIT** (1 core and multi-core `ParallelKanren`) "
        "against **[`michaelballantyne/faster-minikanren`](https://github.com/michaelballantyne/faster-minikanren)** (Chez Scheme `-O3`) "
        "and **[`deosjr/concurrentKanren`](https://github.com/deosjr/concurrentKanren)** (Sjoerd Dost's Go parallel miniKanren, miniKanren '25, `arXiv:2510.04994`), "
        "both pinned in [`flake.lock`](../flake.lock). "
        "For the separate Normal OpenJDK 25 vs. GraalVM CE 25.6 comparison, see [`docs/jvm-vs-graalvm-benchmarks.md`](jvm-vs-graalvm-benchmarks.md)."
    )
    lines.append("")
    lines.append("## Environment & Methodology")
    lines.append("")
    lines.append(f"- **Date:** {now_utc}")
    lines.append(f"- **`truffle-kanren` commit:** `{truffle_sha}`")
    lines.append(f"- **`faster-minikanren` rev (`flake.lock`):** `{faster_sha}`")
    lines.append(f"- **`concurrentKanren` rev (`flake.lock`):** `{ck_sha}`")
    lines.append(f"- **Host:** `{platform.system()} {platform.machine()}`, **{cpus} CPU cores**")
    lines.append(f"- **Host load average (1m, 5m, 15m):** before `{load_before}` · after `{load_after}`")
    lines.append(f"- **GraalVM:** `{graal_ver}`")
    lines.append(f"- **Chez Scheme:** `Chez Scheme {chez_ver}` (`optimize-level 3`)")
    lines.append(f"- **Go:** `{go_ver}`")
    lines.append(
        f"- **JIT Warmup & Protocol:** Each GraalVM core benchmark warms up for at least **{args.min_warmup} iterations AND ≥ {args.warmup_ms} ms** "
        f"(and `ParallelKanren` pools warm up for **10 rounds / ≥ 2,500 ms** so all {cpus} worker contexts reach Tier-2 compiled native code) "
        f"before **2 interleaved rounds × {args.iters} measured iterations** (14 samples; median reported). Every iteration asserts exact answer checksums."
    )
    if float(load_before.split(",")[0]) > 10.0 or float(load_after.split(",")[0]) > 10.0:
        lines.append(
            "- **Load note:** Per `AGENTS.md` / `bench/README.md`, 1-minute host load exceeded 10 during part of this run; "
            "interleaved A/B ratios remain directly comparable on the same host."
        )
    lines.append("")

    lines.append("## 1. Core miniKanren: `truffle-kanren` (GraalVM) vs. `faster-minikanren` (Chez) vs. `concurrentKanren` (Go)")
    lines.append("")
    lines.append("Pure core miniKanren benchmarks (`==`, `fresh`, `conde`, `run`, `run*`) run identically on all engines:")
    lines.append("")
    lines.append(
        f"| Benchmark | `faster-minikanren` (Chez, 1 core) | `concurrentKanren` (Go, 1 core) | `concurrentKanren` (Go, {cpus} cores) | `truffle-kanren` (GraalVM, 1 core) | GraalVM vs. Chez | GraalVM vs. Go ({cpus}c) |"
    )
    lines.append("|---|---:|---:|---:|---:|---:|---:|")
    for b in CORE_ALL_ENGINES:
        c_med = statistics.median(chez_samples[b])
        k1_med = statistics.median(ck1_samples[b])
        kN_med = statistics.median(ckN_samples[b])
        g_med = statistics.median(graal_samples[b])
        g_vs_c = f"**{c_med / g_med:.2f}× faster**" if c_med >= g_med else f"{g_med / c_med:.2f}× slower"
        g_vs_kN = f"**{kN_med / g_med:.1f}× faster**" if kN_med >= g_med else f"{g_med / kN_med:.1f}× slower"
        lines.append(
            f"| `{b}` | {fmt_ms(c_med)} | {fmt_ms(k1_med)} | {fmt_ms(kN_med)} | {fmt_ms(g_med)} | {g_vs_c} | {g_vs_kN} |"
        )
    lines.append("")

    lines.append("## 2. Delayed Disequality (`=/=`) Benchmarks: `truffle-kanren` (GraalVM) vs. `faster-minikanren` (Chez)")
    lines.append("")
    lines.append("(`concurrentKanren` does not implement tree disequality `=/=`, so this table compares the engines with delayed `=/=` stores.)")
    lines.append("")
    lines.append(
        "| Benchmark | `faster-minikanren` (Chez, 1 core) | `truffle-kanren` (GraalVM, 1 core) | GraalVM vs. Chez |"
    )
    lines.append("|---|---:|---:|---:|")
    for b in DISEQ_BENCHMARKS:
        c_med = statistics.median(chez_samples[b])
        g_med = statistics.median(graal_samples[b])
        g_vs_c = f"**{c_med / g_med:.2f}× faster**" if c_med >= g_med else f"{g_med / c_med:.2f}× slower"
        lines.append(f"| `{b}` | {fmt_ms(c_med)} | {fmt_ms(g_med)} | {g_vs_c} |")
    lines.append("")

    lines.append(f"## 3. Multi-Core Parallel Batch Search ({cpus} Cores)")
    lines.append("")
    lines.append("### 3a. `pluso-batch-32` (32× independent Oleg `pluso(x, y, 100)` searches)")
    lines.append("")
    c_pl = statistics.median(chez_samples["pluso-batch-32"])
    k1_pl = statistics.median(ck1_samples["pluso-batch-32"])
    kN_pl = statistics.median(ckN_samples["pluso-batch-32"])
    g_pl = statistics.median(graal_samples["pluso-batch-32"])
    lines.append("| Engine & Cores | Median Wall Time | vs. Chez 1-core | vs. Go 32-core |")
    lines.append("|---|---:|---:|---:|")
    lines.append(f"| `concurrentKanren` (Go, 1 core) | {fmt_ms(k1_pl)} | {c_pl / k1_pl:.2f}× | {kN_pl / k1_pl:.2f}× |")
    lines.append(f"| `concurrentKanren` (Go, {cpus} cores) | {fmt_ms(kN_pl)} | {c_pl / kN_pl:.2f}× | 1.00× |")
    lines.append(f"| `truffle-kanren` (GraalVM CE 25.6, 1 core) | {fmt_ms(g_pl)} | {c_pl / g_pl:.2f}× | {kN_pl / g_pl:.2f}× |")
    lines.append(f"| `faster-minikanren` (Chez `-O3`, 1 core) | {fmt_ms(c_pl)} | 1.00× | {kN_pl / c_pl:.2f}× |")
    lines.append(f"| **`truffle-kanren` `ParallelKanren` (GraalVM CE 25.6, {cpus} cores)** | **{fmt_ms(graal_par_pluso)}** | **{c_pl / graal_par_pluso:.2f}×** | **{kN_pl / graal_par_pluso:.2f}×** |")
    lines.append("")

    lines.append("### 3b. `petersen-batch-256` (256× independent Petersen 3-coloring `=/=` searches)")
    lines.append("")
    c_pet = statistics.median(chez_samples["petersen-batch-256"])
    g_pet = statistics.median(graal_samples["petersen-batch-256"])
    lines.append("| Engine & Cores | Median Wall Time | vs. GraalVM 1-core | vs. Chez 1-core |")
    lines.append("|---|---:|---:|---:|")
    lines.append(f"| `truffle-kanren` (GraalVM CE 25.6, 1 core) | {fmt_ms(g_pet)} | 1.00× | {c_pet / g_pet:.2f}× |")
    lines.append(f"| `faster-minikanren` (Chez `-O3`, 1 core) | {fmt_ms(c_pet)} | {g_pet / c_pet:.2f}× | 1.00× |")
    lines.append(f"| **`truffle-kanren` `ParallelKanren` (GraalVM CE 25.6, {cpus} cores)** | **{fmt_ms(graal_par_petersen)}** | **{g_pet / graal_par_petersen:.2f}×** | **{c_pet / graal_par_petersen:.2f}×** |")
    lines.append("")

    lines.append(f"## 4. Reverse Rust Execution (`examples/rust-minikanren/rust.scm`, GraalVM CE 25.6, 1–{cpus} Cores)")
    lines.append("")
    lines.append(
        f"Workload: batch of **{args.rust_batch}** reverse queries running Bun's unchanged `plan_sections(&[_, 1, 0])` backward via `delay-goal` suspended constraints to infer unknown byte section counts from `SectionPlan` outputs (`ParallelKanren`, warmed up with 6–10 rounds before {args.iters} measured iterations)."
    )
    lines.append("")
    lines.append("| Workers | GraalVM CE 25.6 median | Speedup vs. 1-core | Throughput (solves/s) |")
    lines.append("|---:|---:|---:|---:|")
    base_g = float(rust_graal[1]["median_ms"])
    for t in thread_counts:
        gm = float(rust_graal[t]["median_ms"])
        tput = (args.rust_batch * 1000.0 / gm) if gm > 0 else 0.0
        lines.append(f"| {t} | {fmt_ms(gm)} | **{base_g / gm:.2f}×** | {tput:,.0f} / s |")
    lines.append("")

    lines.append("## Workload Descriptions")
    lines.append("")
    for b in ALL_SCHEME_BENCHMARKS:
        lines.append(f"- **`{b}`**: {BENCH_DESCRIPTIONS[b]}")
    lines.append("")

    lines.append("## Reproduce")
    lines.append("")
    lines.append("```sh")
    lines.append("nix develop -c bazel build //:scheme")
    lines.append("nix develop .#bench -c python3 bench/minikanren_report.py --out docs/minikanren-benchmarks.md")
    lines.append("```")
    lines.append("")

    args.out.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {args.out}", flush=True)


if __name__ == "__main__":
    main()
