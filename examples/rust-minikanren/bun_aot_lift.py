"""Recover a JSC native function's primary result for supported instruction paths.

The parameters describe the native entry registers. Integer operations assume
the entry's inputs are Int32 values, and 64-bit primitive comparisons assume
boxed JSValues. The original source signature may differ from the native entry.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from bun_aot_native import Instruction, NativeFunction


_ARGUMENTS = ("rdi", "rsi", "rdx", "rcx")
_REGISTERS = {
    name: (aliases[0], width)
    for aliases in (
        ("rax", "eax", "ax", "al"), ("rdi", "edi", "di", "dil"),
        ("rsi", "esi", "si", "sil"), ("rdx", "edx", "dx", "dl"),
        ("rcx", "ecx", "cx", "cl"),
        *((f"r{i}", f"r{i}d", f"r{i}w", f"r{i}b") for i in range(8, 12)),
    )
    for name, width in zip(aliases, (64, 32, 16, 8))
}
# Encoded JSValue primitives from Bun's src/jsc/JSValue.rs.
_PRIMITIVES = {2: "null", 6: "false", 7: "true", 10: "undefined"}
# The AOT instance in r13 supplies the NumberTag, and r14 holds the heap cage
# base. The cage base is aligned so its low 32 bits are zero.
_TAG_OPERAND = "qword ptr [r13 + 0x60]"
_CAGE_ADDRESS = re.compile(r"\[r14(?: ([+-]) (0x[0-9a-f]+|[0-9]+))?\]")
_CONDITIONS = {
    "e": "===", "ne": "!==", "l": "<", "le": "<=", "g": ">", "ge": ">=",
    "b": "<", "be": "<=", "a": ">", "ae": ">=",
}
_INTEGER_OPERATIONS = {
    "add": "+", "sub": "-", "and": "&", "or": "|", "xor": "^",
    "shl": "<<", "sal": "<<", "sar": ">>", "shr": ">>>",
}
_STEP_LIMIT = 256
_EXPRESSION_LIMIT = 1024


class _Unsupported(Exception):
    """The function has at least one path outside the lifter's subset."""


@dataclass(frozen=True, slots=True)
class _Value:
    kind: str
    value: int | str

    def __post_init__(self):
        if isinstance(self.value, str) and len(self.value) > _EXPRESSION_LIMIT:
            raise _Unsupported


def _literal(operand: str) -> _Value:
    try:
        return _Value("word", int(operand, 0) & 0xFFFFFFFFFFFFFFFF)
    except ValueError:
        raise _Unsupported from None


def _signed_int32(value: int) -> int:
    value &= 0xFFFFFFFF
    return value if value < 0x80000000 else value - 0x100000000


def _integer(value: _Value) -> str:
    if value.kind in ("word", "primitive"):
        return str(_signed_int32(value.value))
    if value.kind == "integer":
        return value.value
    raise _Unsupported


def _result(value: _Value) -> str:
    if value.kind in ("argument", "boxed"):
        return value.value
    if value.kind == "primitive":
        return _PRIMITIVES[value.value]
    # Direct entries can return raw words. A matching bit pattern alone
    # provides no evidence that one of those words is a boxed value.
    raise _Unsupported


@dataclass(frozen=True, slots=True)
class _Comparison:
    width: int
    left: _Value
    right: _Value

    def condition(self, suffix: str) -> str:
        symbol = _CONDITIONS.get(suffix)
        if symbol is None:
            raise _Unsupported
        if self.width == 64:
            if suffix not in ("e", "ne"):
                raise _Unsupported
            words = ("word", "primitive")
            if self.left.kind in words and self.right.kind in words:
                equal = self.left.value == self.right.value
                return "true" if equal == (suffix == "e") else "false"
            if self.left.kind == "argument" and self.right.kind in words:
                argument, primitive = self.left, self.right
            elif self.right.kind == "argument" and self.left.kind in words:
                argument, primitive = self.right, self.left
            else:
                raise _Unsupported
            if primitive.value not in _PRIMITIVES:
                raise _Unsupported
            return f"{argument.value} {symbol} {_PRIMITIVES[primitive.value]}"
        if self.width != 32:
            raise _Unsupported
        left, right = _integer(self.left), _integer(self.right)
        if suffix in ("a", "ae", "b", "be"):
            left, right = f"({left} >>> 0)", f"({right} >>> 0)"
        return f"{left} {symbol} {right}"


@dataclass(slots=True)
class _Registers:
    values: dict[str, _Value] = field(default_factory=dict)
    comparison: _Comparison | None = None

    def read(self, operand: str, arguments: set[int]) -> _Value:
        if operand not in _REGISTERS:
            return _literal(operand)
        register, width = _REGISTERS[operand]
        value = self.values.get(register)
        if value is None:
            if register not in _ARGUMENTS:
                raise _Unsupported
            index = _ARGUMENTS.index(register) + 1
            arguments.add(index)
            value = _Value("argument", f"arg{index}")
        if width == 64:
            return value
        if value.kind == "primitive" and width == 32:
            return value
        if value.kind in ("word", "primitive"):
            return _Value("word", value.value & ((1 << width) - 1))
        if value.kind == "bit":
            return value
        if value.kind in ("argument", "integer"):
            if width == 32:
                return _Value("integer", value.value)
            return _Value("integer", f"({value.value} & {(1 << width) - 1})")
        raise _Unsupported

    def write(self, destination: str, value: _Value):
        register, width = _REGISTERS.get(destination, (None, 0))
        if width == 32:
            if value.kind == "word":
                value = _Value("word", value.value & 0xFFFFFFFF)
            elif value.kind not in ("integer", "bit", "primitive"):
                raise _Unsupported
        elif width != 64:
            raise _Unsupported
        self.values[register] = value


class _Lifter:
    def __init__(self, function: NativeFunction):
        self.blocks = {block.address: block for block in function.blocks}
        self.arguments: set[int] = set()
        self.steps_left = _STEP_LIMIT

    def compare(self, state: _Registers, mnemonic: str, left: str, right: str):
        _, width = _REGISTERS.get(left, (None, 0))
        if width not in (32, 64):
            raise _Unsupported
        if right in _REGISTERS and _REGISTERS[right][1] != width:
            raise _Unsupported
        first = state.read(left, self.arguments)
        second = state.read(right, self.arguments)
        if mnemonic == "test":
            if width != 32:
                raise _Unsupported
            first = _Value("integer", f"({_integer(first)} & {_integer(second)})")
            second = _Value("word", 0)
        state.comparison = _Comparison(width, first, second)

    def integer_operation(self, state: _Registers, mnemonic: str, left: str, right: str):
        _, width = _REGISTERS.get(left, (None, 0))
        if mnemonic == "xor" and width == 32 and left == right:
            value = _Value("word", 0)
        elif width == 64 and mnemonic == "add" and right == _TAG_OPERAND:
            # The add is boxing only if the upper 32 bits were already zero.
            raw = state.read(left, self.arguments)
            if raw.kind == "word" and raw.value > 0xFFFFFFFF:
                raise _Unsupported
            value = _Value("boxed", _integer(raw))
        elif width == 64 and mnemonic == "or" and right in ("6", "0x6"):
            raw = state.read(left, self.arguments)
            if raw.kind == "word":
                value = _Value("word", raw.value | 6)
            elif raw.kind == "bit":
                value = _Value("boxed", f"({raw.value})")
            else:
                raise _Unsupported
        elif width == 32:
            first = _integer(state.read(left, self.arguments))
            second = _integer(state.read("ecx" if right == "cl" else right, self.arguments))
            operator = _INTEGER_OPERATIONS[mnemonic]
            expression = f"({first} {operator} {second})"
            if mnemonic in ("add", "sub", "shr"):
                expression = f"({expression} | 0)"
            value = _Value("integer", expression)
        else:
            raise _Unsupported
        state.write(left, value)
        state.comparison = None

    def execute(self, state: _Registers, instruction: Instruction):
        mnemonic = instruction.mnemonic
        left, _, right = instruction.operands.partition(",")
        left, right = left.strip(), right.strip()
        if mnemonic in ("nop", "endbr64"):
            return
        if mnemonic in ("cmp", "test"):
            self.compare(state, mnemonic, left, right)
        elif mnemonic in _INTEGER_OPERATIONS:
            self.integer_operation(state, mnemonic, left, right)
        elif mnemonic in ("mov", "movabs"):
            state.write(left, state.read(right, self.arguments))
        elif mnemonic == "movzx" and right in _REGISTERS and _REGISTERS[right][1] in (8, 16):
            state.write(left, state.read(right, self.arguments))
        elif mnemonic == "lea" and _REGISTERS.get(left, (None, 0))[1] == 32:
            address = _CAGE_ADDRESS.fullmatch(right)
            if address is None:
                raise _Unsupported
            displacement = int(address[2], 0) if address[2] is not None else 0
            if address[1] == "-":
                displacement = -displacement
            kind = "primitive" if displacement in _PRIMITIVES else "word"
            state.write(left, _Value(kind, displacement))
        elif mnemonic.startswith("set") and left == "al":
            # SETcc updates only the low byte. Preserve it as a 0/1 boolean
            # only when the rest of the register is known to be zero.
            if state.values.get("rax") != _Value("word", 0) or state.comparison is None:
                raise _Unsupported
            state.values["rax"] = _Value("bit", state.comparison.condition(mnemonic[3:]))
        else:
            raise _Unsupported

    def walk(self, address: int, state: _Registers, path: frozenset[int], indent: str) -> list[str]:
        if address in path or address not in self.blocks:
            raise _Unsupported
        block = self.blocks[address]
        self.steps_left -= len(block.instructions)
        if self.steps_left < 0 or not block.instructions:
            raise _Unsupported
        path |= {address}
        edges = {edge.kind: edge.target for edge in block.edges}
        tail = block.instructions[-1]
        if set(edges) == {"fallthrough"}:
            for instruction in block.instructions:
                self.execute(state, instruction)
            return self.walk(edges["fallthrough"], state, path, indent)
        for instruction in block.instructions[:-1]:
            self.execute(state, instruction)
        if set(edges) == {"return"} and tail.mnemonic == "ret" and not tail.operands:
            result = _result(state.read("rax", self.arguments))
            return [f"{indent}return {result};"]
        if set(edges) == {"jump"} and tail.mnemonic == "jmp":
            return self.walk(edges["jump"], state, path, indent)
        if set(edges) == {"branch", "fallthrough"} and tail.mnemonic.startswith("j"):
            if state.comparison is None:
                raise _Unsupported
            condition = state.comparison.condition(tail.mnemonic[1:])
            fork = _Registers(state.values.copy(), state.comparison)
            taken = self.walk(edges["branch"], fork, path, indent + "  ")
            untaken = self.walk(edges["fallthrough"], state, path, indent + "  ")
            return [f"{indent}if ({condition}) {{", *taken, f"{indent}}} else {{",
                    *untaken, f"{indent}}}"]
        raise _Unsupported


def lift(function: NativeFunction) -> str | None:
    """Return a JavaScript export for supported native paths, otherwise None."""
    if function.issues or not function.blocks:
        return None
    lifter = _Lifter(function)
    try:
        body = lifter.walk(function.address, _Registers(), frozenset(), "  ")
    except _Unsupported:
        return None
    count = max(lifter.arguments, default=0)
    parameters = ", ".join(f"arg{index}" for index in range(1, count + 1))
    return "\n".join([f"export function fn_{function.index}({parameters}) {{", *body, "}"])
