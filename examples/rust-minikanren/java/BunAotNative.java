import java.lang.foreign.MemorySegment;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.TreeMap;
import java.util.function.IntFunction;

/** Recover reachable control flow within a native function's byte extent. */
final class BunAotNative {
    record Instruction(long address, int size, String mnemonic, String operands) {
        long end() {
            return address + size;
        }
    }

    record Edge(String kind, Long target, long source) {
    }

    record Block(long address, List<Instruction> instructions, List<Edge> edges) {
    }

    record Function(int index, long address, int size, List<Block> blocks, List<String> issues) {
    }

    private record Transfer(List<Edge> edges, boolean endsBlock) {
        private static final Transfer LINEAR = new Transfer(List.of(), false);
    }

    static Function decode(BunAotImage.Extent extent, BunAotCapstone.Decoder decoder) {
        var code = MemorySegment.ofBuffer(extent.code());
        return decode(extent.index(), extent.address(), extent.code().remaining(),
                        offset -> decoder.decode(code, offset, extent.address() + offset));
    }

    static Function decode(int index, long start, int size, IntFunction<Instruction> decodeInstruction) {
        long stop = start + size;
        var leaders = new HashSet<Long>();
        var pending = new ArrayDeque<Long>();
        var instructions = new TreeMap<Long, Instruction>();
        var transfers = new HashMap<Long, Transfer>();
        var issues = new ArrayList<String>();
        leaders.add(start);
        pending.push(start);
        while (!pending.isEmpty()) {
            long pc = pending.pop();
            while (pc < stop && !instructions.containsKey(pc)) {
                Instruction instruction = decodeInstruction.apply((int) (pc - start));
                if (instruction == null || instruction.address() != pc || instruction.size() <= 0 || instruction.end() > stop) {
                    issues.add("cannot decode instruction at 0x" + Long.toHexString(pc));
                    break;
                }
                instructions.put(pc, instruction);
                Transfer transfer = transfer(instruction);
                if (!transfer.edges().isEmpty()) {
                    transfers.put(pc, transfer);
                }
                pc = instruction.end();
                if (transfer.endsBlock()) {
                    for (Edge edge : transfer.edges().reversed()) {
                        Long target = edge.target();
                        if (target != null && target >= start && target < stop && leaders.add(target)) {
                            pending.push(target);
                        } else if (target != null && target == stop && edge.kind().equals("fallthrough")) {
                            issues.add(fallthroughIssue(target));
                        }
                    }
                    break;
                }
                if (pc == stop) {
                    issues.add(fallthroughIssue(pc));
                }
            }
        }

        var blocks = new ArrayList<Block>();
        var block = new ArrayList<Instruction>();
        var edges = new ArrayList<Edge>();
        Instruction previous = null;
        for (Instruction instruction : instructions.values()) {
            long address = instruction.address();
            if (previous != null && address < previous.end()) {
                issues.add("overlapping instructions at 0x" + Long.toHexString(previous.address()) + " and 0x" + Long.toHexString(address));
            }
            if (!block.isEmpty() && (leaders.contains(address) || address != previous.end())) {
                edges.add(fallthrough(previous));
                closeBlock(blocks, block, edges);
            }
            block.add(instruction);
            Transfer transfer = transfers.getOrDefault(address, Transfer.LINEAR);
            edges.addAll(transfer.edges());
            if (transfer.endsBlock()) {
                closeBlock(blocks, block, edges);
            }
            previous = instruction;
        }
        if (!block.isEmpty()) {
            edges.add(fallthrough(previous));
            closeBlock(blocks, block, edges);
        }
        return new Function(index, start, size, List.copyOf(blocks), List.copyOf(issues));
    }

    private static void closeBlock(List<Block> blocks, List<Instruction> block, List<Edge> edges) {
        blocks.add(new Block(block.getFirst().address(), List.copyOf(block), List.copyOf(edges)));
        block.clear();
        edges.clear();
    }

    private static String fallthroughIssue(long address) {
        return "fallthrough leaves function at 0x" + Long.toHexString(address);
    }

    private static Edge fallthrough(Instruction instruction) {
        return new Edge("fallthrough", instruction.end(), instruction.address());
    }

    private static Transfer transfer(Instruction instruction) {
        String mnemonic = instruction.mnemonic();
        mnemonic = mnemonic.substring(mnemonic.lastIndexOf(' ') + 1);
        long source = instruction.address();
        return switch (mnemonic) {
            case "call", "lcall" -> callOrJump(instruction, "call", false);
            case "jmp", "ljmp" -> callOrJump(instruction, "jump", true);
            case "ret", "retf", "retfq", "iret", "iretd", "iretq", "sysret", "sysexit" ->
                new Transfer(List.of(new Edge("return", null, source)), true);
            case "int", "int1", "int3", "into", "ud0", "ud1", "ud2", "hlt", "xabort" ->
                new Transfer(List.of(new Edge("trap", null, source)), true);
            case "syscall", "sysenter" -> new Transfer(List.of(new Edge("indirect-call", null, source)), false);
            default -> mnemonic.startsWith("j") || mnemonic.startsWith("loop") || mnemonic.equals("xbegin")
                            ? new Transfer(List.of(new Edge("branch", target(instruction.operands()), source), fallthrough(instruction)), true)
                            : Transfer.LINEAR;
        };
    }

    private static Transfer callOrJump(Instruction instruction, String kind, boolean terminal) {
        Long target = target(instruction.operands());
        return new Transfer(List.of(new Edge(target == null ? "indirect-" + kind : kind, target, instruction.address())), terminal);
    }

    private static Long target(String operand) {
        try {
            return operand.startsWith("0x") ? Long.parseUnsignedLong(operand.substring(2), 16) : Long.parseLong(operand);
        } catch (NumberFormatException ex) {
            return null;
        }
    }
}
