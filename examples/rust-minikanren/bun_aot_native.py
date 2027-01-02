"""Recover reachable x86-64 control flow inside a Bun AOT function extent."""

from dataclasses import dataclass

from bun_aot_image import Function


@dataclass(frozen=True, slots=True)
class Instruction:
    address: int
    size: int
    mnemonic: str
    operands: str

    @property
    def end(self):
        return self.address + self.size


@dataclass(frozen=True, slots=True)
class Edge:
    kind: str
    target: int | None
    source: int


@dataclass(frozen=True, slots=True)
class Block:
    address: int
    instructions: tuple[Instruction, ...]
    edges: tuple[Edge, ...]


@dataclass(frozen=True, slots=True)
class NativeFunction:
    index: int
    address: int
    size: int
    blocks: tuple[Block, ...]
    issues: tuple[str, ...]


def _transfer(insn):
    mnemonic = insn.mnemonic.split()[-1]
    if mnemonic in ("call", "lcall", "jmp", "ljmp"):
        kind = "call" if mnemonic in ("call", "lcall") else "jump"
        try:
            target = int(insn.operands, 0)
        except ValueError:
            return (Edge(f"indirect-{kind}", None, insn.address),), kind != "call"
        return (Edge(kind, target, insn.address),), kind != "call"
    if mnemonic.startswith(("j", "loop")) or mnemonic == "xbegin":
        return (
            Edge("branch", int(insn.operands, 0), insn.address),
            Edge("fallthrough", insn.end, insn.address),
        ), True
    if mnemonic in ("ret", "retf", "retfq", "iret", "iretd", "iretq", "sysret", "sysexit"):
        return (Edge("return", None, insn.address),), True
    if mnemonic in ("int", "int1", "int3", "into", "ud0", "ud1", "ud2", "hlt", "xabort"):
        return (Edge("trap", None, insn.address),), True
    if mnemonic in ("syscall", "sysenter"):
        return (Edge("indirect-call", None, insn.address),), False
    return (), False


class NativeDecoder:
    def __init__(self):
        try:
            from capstone import CS_ARCH_X86, CS_MODE_64, Cs
        except ImportError as error:
            raise ValueError("native disassembly requires the Capstone 5 Python package") from error
        self.disassembler = Cs(CS_ARCH_X86, CS_MODE_64)

    def decode(self, function: Function):
        start = function.address
        stop = start + len(function.code)
        leaders = {start}
        pending = [start]
        instructions = {}
        transfers = {}
        terminators = set()
        issues = []

        while pending:
            pc = pending.pop()
            while pc < stop and pc not in instructions:
                # Restart at the last decoded instruction boundary if the chunk
                # ends in the middle of a variable-width x86-64 instruction.
                offset = pc - start
                chunk = function.code[offset : offset + 256].tobytes()
                decoded = self.disassembler.disasm_lite(chunk, pc)
                previous = pc
                for fields in decoded:
                    insn = Instruction(*fields)
                    if insn.address in instructions:
                        break
                    instructions[insn.address] = insn
                    pc = insn.end
                    edges, terminal = _transfer(insn)
                    if edges:
                        transfers[insn.address] = edges
                    if terminal:
                        terminators.add(insn.address)
                        for edge in reversed(edges):
                            target = edge.target
                            if target is not None and start <= target < stop and target not in leaders:
                                leaders.add(target)
                                pending.append(target)
                            if edge.kind == "fallthrough" and target == stop:
                                issues.append(f"fallthrough leaves function at 0x{target:x}")
                        break
                    if pc in instructions:
                        break
                if pc == previous:
                    issues.append(f"cannot decode instruction at 0x{pc:x}")
                    break
                if insn.address in terminators:
                    break
                if pc == stop:
                    issues.append(f"fallthrough leaves function at 0x{pc:x}")

        blocks = _blocks(instructions, transfers, terminators, leaders, issues)
        return NativeFunction(function.index, start, stop - start, blocks, tuple(issues))


def _blocks(instructions, transfers, terminators, leaders, issues):
    blocks = []
    block = []
    edges = []
    previous = None
    for address in sorted(instructions):
        insn = instructions[address]
        if previous is not None and address < previous.end:
            issues.append(f"overlapping instructions at 0x{previous.address:x} and 0x{address:x}")
        if block and (address in leaders or address != previous.end):
            edges.append(Edge("fallthrough", previous.end, previous.address))
            blocks.append(Block(block[0].address, tuple(block), tuple(edges)))
            block.clear()
            edges.clear()
        block.append(insn)
        edges.extend(transfers.get(address, ()))
        if address in terminators:
            blocks.append(Block(block[0].address, tuple(block), tuple(edges)))
            block.clear()
            edges.clear()
        previous = insn
    if block:
        edges.append(Edge("fallthrough", previous.end, previous.address))
        blocks.append(Block(block[0].address, tuple(block), tuple(edges)))
    return tuple(blocks)
