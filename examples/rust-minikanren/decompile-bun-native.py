"""Analyze native functions in a Linux x86-64 Bun AOT v6 executable."""

import argparse
import gzip
import json
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack, contextmanager
from itertools import islice
from pathlib import Path

from bun_aot_image import BunAotImage
from bun_aot_lift import lift
from bun_aot_native import NativeDecoder


METRICS = (
    "functions_analyzed",
    "functions_with_decode_issues",
    "functions_with_indirect_jumps",
    "functions_with_javascript",
    "blocks",
)


def cfg_record(function, result, recovered):
    return {
        "index": result.index,
        "address": result.address,
        "size": result.size,
        "code_offset": function.offset,
        "javascript_recovered": recovered,
        "issues": result.issues,
        "blocks": [
            {
                "address": block.address,
                "instructions": [
                    {"address": i.address, "size": i.size, "mnemonic": i.mnemonic, "operands": i.operands}
                    for i in block.instructions
                ],
                "edges": [{"kind": e.kind, "target": e.target, "source": e.source} for e in block.edges],
            }
            for block in result.blocks
        ],
    }


def analyze(indexes, image, decoder, emit_cfg, emit_js):
    counts = dict.fromkeys(METRICS, 0)
    counts["functions_analyzed"] = len(indexes)
    records = []
    javascript = []
    for index in indexes:
        function = image.function(index)
        result = decoder.decode(function)
        source = lift(result)
        counts["functions_with_decode_issues"] += bool(result.issues)
        counts["functions_with_indirect_jumps"] += any(
            edge.kind == "indirect-jump" for block in result.blocks for edge in block.edges
        )
        counts["functions_with_javascript"] += source is not None
        counts["blocks"] += len(result.blocks)
        if emit_cfg:
            record = cfg_record(function, result, source is not None)
            records.append(json.dumps(record, separators=(",", ":")) + "\n")
        if emit_js and source is not None:
            javascript.append(source + "\n")
    return counts, "".join(records), "".join(javascript)


def init_worker(path, emit_cfg, emit_js):
    global worker_args
    worker_args = BunAotImage.from_file(path), NativeDecoder(), emit_cfg, emit_js


def analyze_in_worker(indexes):
    return analyze(indexes, *worker_args)


def analyze_batches(indexes, image, decoder, args):
    index_iter = iter(indexes)
    batches = iter(lambda: tuple(islice(index_iter, 256)), ())
    emit_cfg, emit_js = bool(args.cfg), bool(args.javascript)
    if args.jobs == 1:
        for batch in batches:
            yield analyze(batch, image, decoder, emit_cfg, emit_js)
        return

    # Keep only a fixed number of batches in flight. A large function can
    # produce a substantial JSON record, and output stays in index order.
    with ProcessPoolExecutor(max_workers=args.jobs, initializer=init_worker,
                             initargs=(args.executable, emit_cfg, emit_js)) as pool:
        pending = deque(pool.submit(analyze_in_worker, b) for b in islice(batches, args.jobs * 2))
        while pending:
            yield pending.popleft().result()
            next_batch = next(batches, None)
            if next_batch is not None:
                pending.append(pool.submit(analyze_in_worker, next_batch))


@contextmanager
def open_output(path):
    if path.suffix == ".gz":
        output = gzip.open(path, "xt", compresslevel=1, encoding="utf-8")
    else:
        output = path.open("x", encoding="utf-8")
    try:
        with output:
            yield output
    except BaseException:
        path.unlink(missing_ok=True)
        raise


def run(args):
    image = BunAotImage.from_file(args.executable)
    indexes = sorted(set(args.function or ()))
    for index in indexes:
        if not 0 <= index < image.function_count:
            raise ValueError(f"function index {index} is outside 0..{image.function_count - 1}")
    indexes = indexes or range(image.function_count)
    decoder = NativeDecoder()
    summary = {"functions_in_image": image.function_count, **dict.fromkeys(METRICS, 0)}
    with ExitStack() as stack:
        cfg = stack.enter_context(open_output(args.cfg)) if args.cfg else None
        js = stack.enter_context(open_output(args.javascript)) if args.javascript else None
        for counts, records, javascript in analyze_batches(indexes, image, decoder, args):
            for key, count in counts.items():
                summary[key] += count
            if cfg is not None:
                cfg.write(records)
            if js is not None:
                js.write(javascript)
    print(json.dumps(summary, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--function", type=int, action="append", metavar="INDEX",
                        help="analyze this function table index (repeatable, default: all functions)")
    parser.add_argument("--cfg", type=Path, metavar="FILE",
                        help="write one JSON record per function (.gz enables compression)")
    parser.add_argument("--javascript", type=Path, metavar="FILE",
                        help="write an ES module containing the recovered functions")
    parser.add_argument("--jobs", type=int, default=1, metavar="N",
                        help="use N independent disassembly processes (default: 1)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    try:
        run(args)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()
