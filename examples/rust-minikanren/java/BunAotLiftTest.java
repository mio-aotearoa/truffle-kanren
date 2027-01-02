import java.util.ArrayList;
import java.util.List;

public final class BunAotLiftTest {
    private static final long ABSENT = 0xFFFF_FFFFL;

    private BunAotLiftTest() {
    }

    public static void main(String[] args) {
        var identity = function(block(0x100, List.of("mov rax, rsi", "ret"), edge("return", null)));
        expect("export function fn_17(arg1, arg2) {\n  return arg2;\n}", liftJavaScript(identity));
        expect(new BunAotLift.Body(2, List.of(0L, ABSENT, 2L, 0L, ABSENT, ABSENT, 1L, ABSENT, 0L, 1L)),
                        liftBody(identity));

        var signed = function(block(0x100, List.of("mov eax,0x80000000", "add rax,QWORD PTR [r13+0x60]", "ret"), edge("return", null)));
        expect("export function fn_17() {\n  return -2147483648;\n}", liftJavaScript(signed));
        expect(new BunAotLift.Body(0, List.of(0L, ABSENT, 0L, 1L, 1L, ABSENT, 0x8000_0000L, 1L, ABSENT, 0L, 0L)),
                        liftBody(signed));

        var wrapped = function(block(0x100, List.of("mov eax, edi", "add eax, esi", "shr eax, 3", "add rax, qword ptr [r13 + 0x60]", "ret"), edge("return", null)));
        expect(new BunAotLift.Body(2, List.of(
                        0L, ABSENT, 2L, 7L, ABSENT, ABSENT,
                        10L, ABSENT, 0L, 1L,
                        1L, ABSENT, 0L,
                        16L, ABSENT, 2L, 3L,
                        1L, ABSENT, 3L,
                        27L, ABSENT, 4L, 5L,
                        1L, ABSENT, 0L,
                        16L, ABSENT, 6L, 7L,
                        1L, ABSENT, 0L, 8L)), liftBody(wrapped));

        var booleanResult = function(block(0x100, List.of("xor eax,eax", "cmp rdi,2", "setne al", "or rax,6", "ret"), edge("return", null)));
        expect("export function fn_17(arg1) {\n  return (arg1 !== null);\n}", liftJavaScript(booleanResult));
        expect(null, liftBody(booleanResult));

        checkComparisonBodies();

        var branching = function(
                        block(0x100, List.of("cmp rdi,0xa", "je 0x110"), edge("branch", 0x110L), edge("fallthrough", 0x108L)),
                        block(0x108, List.of("mov rax,rsi", "jmp 0x118"), edge("jump", 0x118L)),
                        block(0x110, List.of("lea eax,[r14+2]"), edge("fallthrough", 0x118L)),
                        block(0x118, List.of("ret"), edge("return", null)));
        expect("export function fn_17(arg1, arg2) {\n  if (arg1 === undefined) {\n    return null;\n  } else {\n    return arg2;\n  }\n}",
                        liftJavaScript(branching));
        expect(null, liftBody(branching));

        checkComparisons();
        checkUnsupported();
    }

    private static void checkComparisons() {
        for (String jump : List.of("jl", "jb")) {
            var result = function(
                            block(0x100, List.of("cmp esi,6", jump + " 0x110"), edge("branch", 0x110L), edge("fallthrough", 0x108L)),
                            block(0x108, List.of("lea eax,[r14+6]", "ret"), edge("return", null)),
                            block(0x110, List.of("lea eax,[r14+7]", "ret"), edge("return", null)));
            String comparison = jump.equals("jl") ? "arg2 < 6" : "(arg2 >>> 0) < (6 >>> 0)";
            expect("export function fn_17(arg1, arg2) {\n  if (" + comparison + ") {\n    return true;\n  } else {\n    return false;\n  }\n}",
                            liftJavaScript(result));
        }
    }

    private static void checkComparisonBodies() {
        var unequal = function(block(0x100, List.of("xor eax,eax", "cmp edi,esi", "setne al", "or rax,6", "ret"), edge("return", null)));
        expect(new BunAotLift.Body(2, List.of(
                        0L, ABSENT, 2L, 2L, ABSENT, ABSENT,
                        24L, ABSENT, 0L, 1L,
                        5L, ABSENT, 2L,
                        1L, ABSENT, 0L, 3L)), liftBody(unequal));

        var unsigned = function(block(0x100, List.of("xor eax,eax", "cmp edi,esi", "setb al", "or rax,6", "ret"), edge("return", null)));
        expect(new BunAotLift.Body(2, List.of(
                        0L, ABSENT, 2L, 5L, ABSENT, ABSENT,
                        1L, ABSENT, 0L,
                        27L, ABSENT, 0L, 2L,
                        1L, ABSENT, 0L,
                        27L, ABSENT, 1L, 4L,
                        20L, ABSENT, 3L, 5L,
                        1L, ABSENT, 0L, 6L)), liftBody(unsigned));
    }

    private static void checkUnsupported() {
        for (String literal : List.of("2", "6", "7", "10", "0xfffe000000000001")) {
            reject(function(block(0x100, List.of("mov rax," + literal, "ret"), edge("return", null))));
        }
        reject(function(block(0x100, List.of("cmp rdi,2", "xor eax,eax", "setne al", "or rax,6", "ret"), edge("return", null))));
        reject(function(
                        block(0x100, List.of("cmp rdi,2", "je 0x110"), edge("branch", 0x110L), edge("fallthrough", 0x108L)),
                        block(0x108, List.of("mov rax,rsi", "ret"), edge("return", null)),
                        block(0x110, List.of("mov rax,qword ptr [rdi+8]", "ret"), edge("return", null))));
        var loop = function(block(0x100, List.of("jmp 0x100"), edge("jump", 0x100L)));
        reject(loop);
        reject(function(block(0x100, List.of("jmp rax"), edge("indirect-jump", null))));
        reject(function(block(0x100, List.of("jmp 0x110"), edge("jump", 0x110L))));
        var partial = new BunAotNative.Function(17, 0x100, 4,
                        List.of(block(0x100, List.of("mov rax,rsi", "ret"), edge("return", null))), List.of("incomplete decoding"));
        reject(partial);
    }

    private static void reject(BunAotNative.Function function) {
        expect(null, liftJavaScript(function));
        expect(null, liftBody(function));
    }

    private static BunAotNative.Function function(BunAotNative.Block... blocks) {
        return new BunAotNative.Function(17, 0x100, 0x40, List.of(blocks), List.of());
    }

    private static BunAotNative.Block block(long address, List<String> assembly, BunAotNative.Edge... edges) {
        var instructions = new ArrayList<BunAotNative.Instruction>();
        for (String line : assembly) {
            String[] parts = line.split(" ", 2);
            instructions.add(new BunAotNative.Instruction(address + instructions.size(), 1, parts[0], parts.length == 1 ? "" : parts[1]));
        }
        return new BunAotNative.Block(address, instructions, List.of(edges));
    }

    private static BunAotNative.Edge edge(String kind, Long target) {
        return new BunAotNative.Edge(kind, target, 0);
    }

    private static String liftJavaScript(BunAotNative.Function function) {
        var lifted = BunAotLift.lift(function);
        return lifted == null ? null : lifted.javascript();
    }

    private static BunAotLift.Body liftBody(BunAotNative.Function function) {
        var lifted = BunAotLift.lift(function);
        return lifted == null ? null : lifted.body();
    }

    private static void expect(Object expected, Object actual) {
        if (!java.util.Objects.equals(expected, actual)) {
            throw new AssertionError("Expected " + expected + ", got " + actual);
        }
    }
}
