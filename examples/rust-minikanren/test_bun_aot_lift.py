"""Instruction-lifter regression tests, independent of the disassembler."""

import unittest

from bun_aot_lift import lift
from bun_aot_native import Block, Edge, Instruction, NativeFunction


def block(address, instructions, *edges):
    return Block(
        address,
        tuple(
            Instruction(address + offset, 1, mnemonic, operands)
            for offset, (mnemonic, operands) in enumerate(instructions)
        ),
        tuple(Edge(kind, target, address + len(instructions) - 1) for kind, target in edges),
    )


def lift_blocks(*blocks, issues=()):
    return lift(NativeFunction(17, 0x100, 0x20, blocks, issues))


class LiftTest(unittest.TestCase):
    def test_return_identity(self):
        js = lift_blocks(block(0x100, [("mov", "rax, rsi"), ("ret", "")], ("return", None)))
        self.assertEqual("export function fn_17(arg1, arg2) {\n  return arg2;\n}", js)

    def test_join_after_two_distinct_register_writes(self):
        js = lift_blocks(
            block(0x100, [("cmp", "rdi, 0xa"), ("je", "0x110")],
                  ("branch", 0x110), ("fallthrough", 0x108)),
            block(0x108, [("mov", "rax, rsi"), ("jmp", "0x118")], ("jump", 0x118)),
            block(0x110, [("lea", "eax, [r14 + 2]")], ("fallthrough", 0x118)),
            block(0x118, [("ret", "")], ("return", None)),
        )
        self.assertEqual(
            "export function fn_17(arg1, arg2) {\n"
            "  if (arg1 === undefined) {\n    return null;\n"
            "  } else {\n    return arg2;\n  }\n}",
            js,
        )

    def test_boxed_boolean(self):
        js = lift_blocks(block(
            0x100,
            [("xor", "eax, eax"), ("cmp", "rdi, 2"), ("setne", "al"),
             ("or", "rax, 6"), ("ret", "")],
            ("return", None),
        ))
        self.assertIn("return (arg1 !== null);", js)

    def test_leaves_bare_tag_like_immediates_unresolved(self):
        for value in ("2", "6", "7", "10", "0xfffe000000000001"):
            with self.subTest(value=value):
                self.assertIsNone(lift_blocks(block(
                    0x100, [("mov", f"rax, {value}"), ("ret", "")], ("return", None),
                )))

    def test_specialized_integer_arguments_and_signed_boxing(self):
        js = lift_blocks(block(
            0x100,
            [("mov", "ecx, esi"), ("mov", "eax, edi"), ("sar", "eax, cl"),
             ("add", "rax, qword ptr [r13 + 0x60]"), ("ret", "")],
            ("return", None),
        ))
        self.assertIn("return (arg1 >> arg2);", js)
        const = lift_blocks(block(
            0x100,
            [("mov", "eax, 0xffffffff"), ("add", "rax, qword ptr [r13 + 0x60]"),
             ("ret", "")],
            ("return", None),
        ))
        self.assertIn("return -1;", const)

    def test_signed_comparison_of_known_32_bit_operands(self):
        js = lift_blocks(
            block(0x100, [("cmp", "esi, 6"), ("jl", "0x110")],
                  ("branch", 0x110), ("fallthrough", 0x108)),
            block(0x108, [("lea", "eax, [r14 + 6]"), ("ret", "")], ("return", None)),
            block(0x110, [("lea", "eax, [r14 + 7]"), ("ret", "")], ("return", None)),
        )
        self.assertIn("if (arg2 < 6)", js)

    def test_unsigned_comparison_preserves_unsigned_order(self):
        js = lift_blocks(
            block(0x100, [("cmp", "edi, 6"), ("ja", "0x110")],
                  ("branch", 0x110), ("fallthrough", 0x108)),
            block(0x108, [("lea", "eax, [r14 + 6]"), ("ret", "")], ("return", None)),
            block(0x110, [("lea", "eax, [r14 + 7]"), ("ret", "")], ("return", None)),
        )
        self.assertIn("if ((arg1 >>> 0) > (6 >>> 0))", js)

    def test_rejects_stale_comparison_flags(self):
        self.assertIsNone(lift_blocks(block(
            0x100,
            [("cmp", "rdi, 2"), ("xor", "eax, eax"), ("setne", "al"),
             ("or", "rax, 6"), ("ret", "")],
            ("return", None),
        )))

    def test_rejects_unsupported_effects_even_on_one_arm(self):
        self.assertIsNone(lift_blocks(
            block(0x100, [("cmp", "rdi, 2"), ("je", "0x110")],
                  ("branch", 0x110), ("fallthrough", 0x108)),
            block(0x108, [("mov", "rax, rsi"), ("ret", "")], ("return", None)),
            block(0x110, [("mov", "rax, qword ptr [rdi + 8]"), ("ret", "")], ("return", None)),
        ))

    def test_rejects_loops_indirect_transfers_and_incomplete_graphs(self):
        self.assertIsNone(lift_blocks(block(0x100, [("jmp", "0x100")], ("jump", 0x100))))
        self.assertIsNone(lift_blocks(block(0x100, [("jmp", "rax")], ("indirect-jump", None))))
        self.assertIsNone(lift_blocks(block(0x100, [("jmp", "0x108")], ("jump", 0x108))))
        self.assertIsNone(lift_blocks(
            block(0x100, [("mov", "rax, rsi"), ("ret", "")], ("return", None)),
            issues=("incomplete decoding",),
        ))


if __name__ == "__main__":
    unittest.main()
