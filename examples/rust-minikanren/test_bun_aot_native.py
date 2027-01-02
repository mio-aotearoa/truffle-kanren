import gzip
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from bun_aot_image import Function
from bun_aot_native import NativeDecoder
from test_bun_aot_image import CODE_OFFSET, make_executable


class NativeDecoderTest(unittest.TestCase):
    def setUp(self):
        self.decoder = NativeDecoder()

    def decode(self, code):
        return self.decoder.decode(Function(4, 0x1000, 0, memoryview(bytes.fromhex(code))))

    def test_splits_a_join_and_tracks_calls_and_external_jumps(self):
        # jne .second; call .helper; jmp .join; .second: nop;
        # .join: jmp [rax]; .helper: ret (outside the function).
        result = self.decode("7507 e814000000 eb01 90 ff20")
        self.assertEqual(result.issues, ())
        self.assertEqual([block.address for block in result.blocks], [0x1000, 0x1002, 0x1009, 0x100A])
        self.assertEqual(
            [[(e.kind, e.target, e.source) for e in block.edges] for block in result.blocks],
            [
                [("branch", 0x1009, 0x1000), ("fallthrough", 0x1002, 0x1000)],
                [("call", 0x101B, 0x1002), ("jump", 0x100A, 0x1007)],
                [("fallthrough", 0x100A, 0x1009)],
                [("indirect-jump", None, 0x100A)],
            ],
        )

    def test_skips_unreachable_data_and_padding(self):
        result = self.decode("eb02 0f0f c3 cc")
        self.assertEqual(result.issues, ())
        self.assertEqual([[i.mnemonic for i in b.instructions] for b in result.blocks], [["jmp"], ["ret"]])

    def test_reaches_loop_and_reports_truncated_branch(self):
        result = self.decode("75fe eb03 90 90 90 0f")
        self.assertEqual([block.address for block in result.blocks], [0x1000, 0x1002])
        self.assertEqual(result.blocks[0].edges[0].target, 0x1000)
        self.assertEqual(result.issues, ("cannot decode instruction at 0x1007",))

    def test_detects_overlapping_instruction_streams(self):
        # One branch enters the one-byte instruction contained in the other's immediate.
        result = self.decode("7501 b8c3000000 c3")
        self.assertEqual(result.issues, ("overlapping instructions at 0x1002 and 0x1003",))

    def test_decodes_instruction_across_batch_boundary(self):
        result = self.decode("90" * 255 + "48b80000000000000000 c3")
        self.assertEqual(result.issues, ())
        self.assertEqual([i.mnemonic for i in result.blocks[0].instructions[-2:]], ["movabs", "ret"])

    def test_command_writes_control_flow_and_javascript(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            executable = root / "fixture"
            data = make_executable()
            # cmp rdi, 2; je .null; mov rax, rsi; ret;
            # .null: lea eax, [r14 + 6]; ret.
            branch = bytes.fromhex("4883ff02 7404 4889f0 c3 418d4606 c3")
            start = CODE_OFFSET + 0x1000
            data[start : start + len(branch)] = branch
            executable.write_bytes(data)
            cfg = root / "functions.jsonl.gz"
            javascript = root / "functions.mjs"
            command = Path(__file__).with_name("decompile-bun-native.py")
            completed = subprocess.run(
                [sys.executable, command, executable, "--function", "32", "--function", "0",
                 "--jobs", "2", "--cfg", cfg, "--javascript", javascript],
                capture_output=True, text=True, check=True,
            )
            self.assertEqual(json.loads(completed.stdout), {
                "functions_in_image": 34,
                "functions_analyzed": 2,
                "functions_with_decode_issues": 0,
                "functions_with_indirect_jumps": 0,
                "functions_with_javascript": 2,
                "blocks": 4,
            })
            with gzip.open(cfg, "rt", encoding="utf-8") as records:
                identity, conditional = map(json.loads, records)
            self.assertEqual((identity["index"], conditional["index"]), (0, 32))
            self.assertEqual(conditional["blocks"][0]["edges"][0]["kind"], "branch")
            source = javascript.read_text(encoding="utf-8")
            self.assertIn("export function fn_0(arg1) {\n  return arg1;", source)
            self.assertIn("if (arg1 === null) {\n    return false;", source)
            self.assertIn("} else {\n    return arg2;", source)


if __name__ == "__main__":
    unittest.main()
