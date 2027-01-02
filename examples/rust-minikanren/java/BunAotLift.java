import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.regex.Pattern;

/**
 * Lifts a subset of Bun x86-64 native code under the JSC calling convention.
 *
 * <p>
 * Parameters describe the native entry registers, so the original source signature may differ.
 * Integer operations assume the entry's inputs are Int32 values, and 64-bit primitive comparisons
 * assume boxed JSValues.
 */
final class BunAotLift {
    private static final long ABSENT = 0xFFFF_FFFFL;
    private static final int STEP_LIMIT = 256;
    private static final int EXPRESSION_LIMIT = 1024;
    private static final List<String> ARGUMENTS = List.of("rdi", "rsi", "rdx", "rcx");
    private static final Map<String, Register> REGISTERS = registers();
    // Encoded JSValue primitives from Bun's src/jsc/JSValue.rs.
    private static final Map<Long, String> PRIMITIVES = Map.of(2L, "null", 6L, "false", 7L, "true", 10L, "undefined");
    // The AOT instance in r13 supplies the NumberTag, and r14 holds the heap cage base. The cage base
    // is aligned so its low 32 bits are zero.
    private static final Pattern TAG = Pattern.compile("(?:qword\\s+ptr\\s*)?\\[\\s*r13\\s*\\+\\s*0x60\\s*\\]");
    private static final Pattern CAGE = Pattern.compile("\\[\\s*r14(?:\\s*([+-])\\s*(0x[0-9a-f]+|[0-9]+))?\\s*\\]");
    private static final Map<String, String> CONDITIONS = Map.of(
                    "e", "===", "ne", "!==", "l", "<", "le", "<=", "g", ">", "ge", ">=", "b", "<", "be", "<=", "a", ">", "ae", ">=");
    private static final Map<String, Operation> OPERATIONS = Map.of(
                    "add", Operation.ADD, "sub", Operation.SUB, "and", Operation.AND, "or", Operation.OR, "xor", Operation.XOR,
                    "shl", Operation.SHL, "sal", Operation.SHL, "sar", Operation.SHR, "shr", Operation.USHR);

    private BunAotLift() {
    }

    /** A local portable Bun Body whose 32-bit wire words are stored unsigned in Java longs. */
    record Body(int arity, List<Long> words) {
        Body {
            words = List.copyOf(words);
        }
    }

    static Lifted lift(BunAotNative.Function function) {
        if (!function.issues().isEmpty() || function.blocks().isEmpty()) {
            return null;
        }
        try {
            var interpreter = new Interpreter(function.blocks());
            Flow result = interpreter.walk(function.address(), new Registers(), new HashSet<>());
            return new Lifted(function.index(), interpreter.arity, result);
        } catch (Unsupported unsupported) {
            return null;
        }
    }

    private static void appendJavaScript(StringBuilder source, Flow flow, String indent) {
        if (flow instanceof Return result) {
            source.append(indent).append("return ").append(result.source()).append(";\n");
        } else if (flow instanceof Branch branch) {
            source.append(indent).append("if (").append(branch.condition()).append(") {\n");
            appendJavaScript(source, branch.taken(), indent + "  ");
            source.append(indent).append("} else {\n");
            appendJavaScript(source, branch.fallthrough(), indent + "  ");
            source.append(indent).append("}\n");
        }
    }

    private static Map<String, Register> registers() {
        var registers = new HashMap<String, Register>();
        aliases(registers, "rax", "eax", "ax", "al");
        aliases(registers, "rdi", "edi", "di", "dil");
        aliases(registers, "rsi", "esi", "si", "sil");
        aliases(registers, "rdx", "edx", "dx", "dl");
        aliases(registers, "rcx", "ecx", "cx", "cl");
        for (int index = 8; index <= 11; index++) {
            String base = "r" + index;
            aliases(registers, base, base + "d", base + "w", base + "b");
        }
        return Map.copyOf(registers);
    }

    private static void aliases(Map<String, Register> registers, String base, String dword, String word, String lowByte) {
        registers.put(base, new Register(base, 64));
        registers.put(dword, new Register(base, 32));
        registers.put(word, new Register(base, 16));
        registers.put(lowByte, new Register(base, 8));
    }

    private static long parseWord(String operand) {
        boolean negative = operand.startsWith("-");
        String digits = negative ? operand.substring(1) : operand;
        try {
            long word = digits.startsWith("0x") ? Long.parseUnsignedLong(digits.substring(2), 16) : Long.parseUnsignedLong(digits);
            return negative ? -word : word;
        } catch (NumberFormatException malformed) {
            throw new Unsupported();
        }
    }

    private static Expression integer(Value value) {
        if (value instanceof Word word) {
            return new Int32((int) word.bits());
        }
        if (value instanceof ExpressionValue expression && expression.representation() == Representation.INT32) {
            return expression.expression();
        }
        throw new Unsupported();
    }

    private record Register(String base, int width) {
    }

    record Lifted(int functionIndex, int arity, Flow flow) {
        String javascript() {
            var source = new StringBuilder("export function fn_").append(functionIndex).append('(');
            for (int index = 0; index < arity; index++) {
                if (index != 0) {
                    source.append(", ");
                }
                source.append(new Parameter(index).javascript());
            }
            source.append(") {\n");
            appendJavaScript(source, flow, "  ");
            return source.append('}').toString();
        }

        Body body() {
            if (flow instanceof Return result) {
                try {
                    Expression expression = result.bunExpression();
                    if (expression != null) {
                        return new BodyWriter(arity).finish(expression);
                    }
                } catch (Unsupported unsupported) {
                    return null;
                }
            }
            return null;
        }
    }

    private sealed interface Flow permits Return, Branch {
    }

    private record Return(Value value) implements Flow {
        Return {
            // Reject an unrenderable result while lifting, so every Lifted has JavaScript.
            render(value);
        }

        Expression bunExpression() {
            if (value instanceof ExpressionValue expression && expression.representation() != Representation.INT32) {
                return expression.expression();
            }
            if (value instanceof ConditionValue condition && condition.boxed()) {
                return condition.comparison().bunExpression(condition.suffix());
            }
            return null;
        }

        String source() {
            return render(value);
        }

        private static String render(Value value) {
            if (value instanceof ExpressionValue expression && expression.representation() != Representation.INT32) {
                return expression.expression().javascript();
            }
            if (value instanceof ConditionValue condition && condition.boxed()) {
                return '(' + condition.source() + ')';
            }
            if (value instanceof Word word && word.primitive()) {
                return PRIMITIVES.get(word.bits());
            }
            // Matching the bits of a boxed value does not identify a raw word as a JSValue.
            throw new Unsupported();
        }
    }

    private record Branch(String condition, Flow taken, Flow fallthrough) implements Flow {
    }

    private enum Representation {
        ARGUMENT,
        INT32,
        BOXED
    }

    private sealed interface Value permits Word, ExpressionValue, ConditionValue {
    }

    private record Word(long bits, boolean primitive) implements Value {
        Word(long bits) {
            this(bits, false);
        }
    }

    private record ExpressionValue(Expression expression, Representation representation) implements Value {
    }

    private record ConditionValue(Comparison comparison, String suffix, boolean boxed) implements Value {
        ConditionValue {
            if (comparison.condition(suffix).length() > EXPRESSION_LIMIT) {
                throw new Unsupported();
            }
        }

        String source() {
            return comparison.condition(suffix);
        }
    }

    private enum Operation {
        ADD(10, "+", true),
        SUB(11, "-", true),
        AND(15, "&", false),
        OR(16, "|", false),
        XOR(17, "^", false),
        SHL(18, "<<", false),
        SHR(19, ">>", false),
        USHR(27, ">>>", true),
        LESS(20, "<", false),
        LESS_EQ(21, "<=", false),
        GREATER(22, ">", false),
        GREATER_EQ(23, ">=", false),
        STRICT_EQ(24, "===", false);

        private final long opcode;
        private final String symbol;
        private final boolean wraps;

        Operation(long opcode, String symbol, boolean wraps) {
            this.opcode = opcode;
            this.symbol = symbol;
            this.wraps = wraps;
        }
    }

    private sealed interface Expression permits Parameter, Int32, LogicalNot, Binary {
        String javascript();
    }

    private record Parameter(int id) implements Expression {
        @Override
        public String javascript() {
            return "arg" + (id + 1);
        }
    }

    private record Int32(int value) implements Expression {
        @Override
        public String javascript() {
            return Integer.toString(value);
        }
    }

    private record LogicalNot(Expression operand) implements Expression {
        @Override
        public String javascript() {
            return "!(" + operand.javascript() + ')';
        }
    }

    private record Binary(Operation operation, Expression left, Expression right, String javascript) implements Expression {
        Binary(Operation operation, Expression left, Expression right) {
            this(operation, left, right, '(' + left.javascript() + ' ' + operation.symbol + ' ' + right.javascript() + ')');
            if (javascript().length() > EXPRESSION_LIMIT) {
                throw new Unsupported();
            }
        }
    }

    private record Comparison(int width, Value left, Value right) {
        Expression bunExpression(String suffix) {
            if (width != 32) {
                // A 64-bit compare can be a tagged-value test rather than an Int32 operation.
                return null;
            }
            Operation operation = switch (suffix) {
                case "e", "ne" -> Operation.STRICT_EQ;
                case "l", "b" -> Operation.LESS;
                case "le", "be" -> Operation.LESS_EQ;
                case "g", "a" -> Operation.GREATER;
                case "ge", "ae" -> Operation.GREATER_EQ;
                default -> throw new Unsupported();
            };
            Expression lhs = integer(left);
            Expression rhs = integer(right);
            if (unsigned(suffix)) {
                // JavaScript's >>> 0 exposes the unsigned Int32 bit pattern as a number.
                lhs = new Binary(Operation.USHR, lhs, new Int32(0));
                rhs = new Binary(Operation.USHR, rhs, new Int32(0));
            }
            Expression compare = new Binary(operation, lhs, rhs);
            return suffix.equals("ne") ? new LogicalNot(compare) : compare;
        }

        String condition(String suffix) {
            String operator = CONDITIONS.get(suffix);
            if (operator == null) {
                throw new Unsupported();
            }
            if (width == 64) {
                if (!suffix.equals("e") && !suffix.equals("ne")) {
                    throw new Unsupported();
                }
                if (left instanceof Word a && right instanceof Word b) {
                    return Boolean.toString((a.bits() == b.bits()) == suffix.equals("e"));
                }
                if (left instanceof Word word && right instanceof ExpressionValue argument) {
                    return taggedComparison(argument, operator, word);
                }
                if (right instanceof Word word && left instanceof ExpressionValue argument) {
                    return taggedComparison(argument, operator, word);
                }
                throw new Unsupported();
            }
            String lhs = integer(left).javascript();
            String rhs = integer(right).javascript();
            if (unsigned(suffix)) {
                lhs = '(' + lhs + " >>> 0)";
                rhs = '(' + rhs + " >>> 0)";
            }
            return lhs + ' ' + operator + ' ' + rhs;
        }

        private static boolean unsigned(String suffix) {
            return suffix.startsWith("a") || suffix.startsWith("b");
        }

        private static String taggedComparison(ExpressionValue argument, String operator, Word word) {
            String primitive = PRIMITIVES.get(word.bits());
            if (argument.representation() != Representation.ARGUMENT || primitive == null) {
                throw new Unsupported();
            }
            return argument.expression().javascript() + ' ' + operator + ' ' + primitive;
        }
    }

    private static final class Registers {
        private final Map<String, Value> values = new HashMap<>();
        private Comparison comparison;

        Registers copy() {
            var fork = new Registers();
            fork.values.putAll(values);
            fork.comparison = comparison;
            return fork;
        }

        void write(Register register, Value value) {
            if (register == null || register.width() < 32) {
                throw new Unsupported();
            }
            if (register.width() == 32) {
                if (value instanceof Word word) {
                    value = new Word(word.bits() & ABSENT, word.primitive());
                } else if (!(value instanceof ExpressionValue expression && expression.representation() == Representation.INT32) &&
                                !(value instanceof ConditionValue condition && !condition.boxed())) {
                    throw new Unsupported();
                }
            }
            values.put(register.base(), value);
        }
    }

    private static final class Interpreter {
        private final Map<Long, BunAotNative.Block> blocks = new HashMap<>();
        private int steps = STEP_LIMIT;
        private int arity;

        Interpreter(List<BunAotNative.Block> source) {
            for (BunAotNative.Block block : source) {
                blocks.put(block.address(), block);
            }
        }

        Flow walk(long address, Registers state, Set<Long> path) {
            BunAotNative.Block block = blocks.get(address);
            if (block == null || block.instructions().isEmpty() || !path.add(address)) {
                throw new Unsupported();
            }
            steps -= block.instructions().size();
            if (steps < 0) {
                throw new Unsupported();
            }
            try {
                var edges = new HashMap<String, Long>();
                for (BunAotNative.Edge edge : block.edges()) {
                    edges.put(edge.kind(), edge.target());
                }
                List<BunAotNative.Instruction> instructions = block.instructions();
                int last = instructions.size() - 1;
                for (int index = 0; index < last; index++) {
                    execute(state, instructions.get(index));
                }
                BunAotNative.Instruction tail = instructions.get(last);
                if (edges.size() == 1) {
                    if (tail.mnemonic().equals("ret") && tail.operands().isBlank() && edges.containsKey("return")) {
                        return new Return(read(state, "rax"));
                    }
                    if (tail.mnemonic().equals("jmp") && edges.get("jump") != null) {
                        return walk(edges.get("jump"), state, path);
                    }
                    if (edges.get("fallthrough") != null) {
                        execute(state, tail);
                        return walk(edges.get("fallthrough"), state, path);
                    }
                }
                if (edges.size() == 2 && edges.get("branch") != null && edges.get("fallthrough") != null &&
                                tail.mnemonic().startsWith("j") && state.comparison != null) {
                    String condition = state.comparison.condition(tail.mnemonic().substring(1));
                    Flow taken = walk(edges.get("branch"), state.copy(), path);
                    return new Branch(condition, taken, walk(edges.get("fallthrough"), state, path));
                }
                throw new Unsupported();
            } finally {
                path.remove(address);
            }
        }

        private Value read(Registers state, String operand) {
            Register register = REGISTERS.get(operand);
            if (register == null) {
                return new Word(parseWord(operand));
            }
            Value value = state.values.get(register.base());
            if (value == null) {
                int index = ARGUMENTS.indexOf(register.base());
                if (index < 0) {
                    throw new Unsupported();
                }
                arity = Math.max(arity, index + 1);
                value = new ExpressionValue(new Parameter(index), Representation.ARGUMENT);
            }
            int width = register.width();
            if (width == 64) {
                return value;
            }
            long mask = (1L << width) - 1;
            if (value instanceof Word word) {
                return new Word(word.bits() & mask, word.primitive() && width == 32);
            }
            if (value instanceof ConditionValue condition && !condition.boxed()) {
                return condition;
            }
            if (value instanceof ExpressionValue expression && expression.representation() != Representation.BOXED) {
                Expression narrowed = expression.expression();
                if (width < 32) {
                    narrowed = new Binary(Operation.AND, narrowed, new Int32((int) mask));
                }
                return new ExpressionValue(narrowed, Representation.INT32);
            }
            throw new Unsupported();
        }

        private void execute(Registers state, BunAotNative.Instruction instruction) {
            String mnemonic = instruction.mnemonic();
            String operands = instruction.operands().toLowerCase(Locale.ROOT);
            int split = operands.indexOf(',');
            String left = (split < 0 ? operands : operands.substring(0, split)).strip();
            String right = split < 0 ? "" : operands.substring(split + 1).strip();
            Register destination = REGISTERS.get(left);
            switch (mnemonic) {
                case "nop", "endbr64" -> {
                    return;
                }
                case "cmp", "test" -> compare(state, mnemonic, left, right);
                case "mov", "movabs" -> state.write(destination, read(state, right));
                case "movzx" -> {
                    Register source = REGISTERS.get(right);
                    if (source == null || source.width() > 16) {
                        throw new Unsupported();
                    }
                    state.write(destination, read(state, right));
                }
                case "lea" -> {
                    var address = CAGE.matcher(right);
                    if (destination == null || destination.width() != 32 || !address.matches()) {
                        throw new Unsupported();
                    }
                    long displacement = address.group(2) == null ? 0 : parseWord(address.group(2));
                    if ("-".equals(address.group(1))) {
                        displacement = -displacement;
                    }
                    state.write(destination, new Word(displacement, PRIMITIVES.containsKey(displacement)));
                }
                default -> {
                    Operation operation = OPERATIONS.get(mnemonic);
                    if (operation != null) {
                        operate(state, operation, left, right);
                    } else if (mnemonic.startsWith("set") && left.equals("al") &&
                                    state.comparison != null && new Word(0).equals(state.values.get("rax"))) {
                        // SETcc changes the low byte. The other bits must already be known zero.
                        state.values.put("rax", new ConditionValue(state.comparison, mnemonic.substring(3), false));
                    } else {
                        throw new Unsupported();
                    }
                }
            }
        }

        private void compare(Registers state, String mnemonic, String left, String right) {
            Register register = REGISTERS.get(left);
            if (register == null || register.width() < 32) {
                throw new Unsupported();
            }
            Register other = REGISTERS.get(right);
            if (other != null && other.width() != register.width()) {
                throw new Unsupported();
            }
            Value lhs = read(state, left);
            Value rhs = read(state, right);
            if (mnemonic.equals("test")) {
                if (register.width() != 32) {
                    throw new Unsupported();
                }
                lhs = new ExpressionValue(new Binary(Operation.AND, integer(lhs), integer(rhs)), Representation.INT32);
                rhs = new Word(0);
            }
            state.comparison = new Comparison(register.width(), lhs, rhs);
        }

        private void operate(Registers state, Operation operation, String left, String right) {
            Register destination = REGISTERS.get(left);
            if (destination == null) {
                throw new Unsupported();
            }
            Value value;
            if (destination.width() == 32 && operation == Operation.XOR && left.equals(right)) {
                value = new Word(0);
            } else if (destination.width() == 64 && operation == Operation.ADD && TAG.matcher(right).matches()) {
                // The add is boxing only if the upper 32 bits were already zero.
                Value raw = read(state, left);
                if (raw instanceof Word word && (word.bits() & ~ABSENT) != 0) {
                    throw new Unsupported();
                }
                value = new ExpressionValue(integer(raw), Representation.BOXED);
            } else if (destination.width() == 64 && operation == Operation.OR && (right.equals("6") || right.equals("0x6"))) {
                Value raw = read(state, left);
                if (raw instanceof Word word && !word.primitive()) {
                    value = new Word(word.bits() | 6);
                } else if (raw instanceof ConditionValue condition && !condition.boxed()) {
                    value = new ConditionValue(condition.comparison(), condition.suffix(), true);
                } else {
                    throw new Unsupported();
                }
            } else if (destination.width() == 32) {
                Expression first = integer(read(state, left));
                Expression second = integer(read(state, right.equals("cl") ? "ecx" : right));
                Expression result = new Binary(operation, first, second);
                if (operation.wraps) {
                    result = new Binary(Operation.OR, result, new Int32(0));
                }
                value = new ExpressionValue(result, Representation.INT32);
            } else {
                throw new Unsupported();
            }
            state.write(destination, value);
            state.comparison = null;
        }
    }

    private static final class BodyWriter {
        private final int arity;
        private final List<Long> instructions = new ArrayList<>();
        private long nextId;

        BodyWriter(int arity) {
            this.arity = arity;
            nextId = arity;
        }

        Body finish(Expression expression) {
            long result = emit(expression);
            var words = new ArrayList<>(List.of(0L, ABSENT, (long) arity, nextId - arity));
            for (int index = 0; index < arity; index++) {
                words.add(ABSENT);
            }
            words.addAll(instructions);
            words.addAll(List.of(1L, ABSENT, 0L, result));
            return new Body(arity, words);
        }

        private long emit(Expression expression) {
            return switch (expression) {
                case Parameter parameter -> parameter.id();
                case Int32 integer -> {
                    instructions.addAll(List.of(1L, ABSENT, Integer.toUnsignedLong(integer.value())));
                    yield nextId++;
                }
                case LogicalNot not -> {
                    long inner = emit(not.operand());
                    instructions.addAll(List.of(5L, ABSENT, inner));
                    yield nextId++;
                }
                case Binary binary -> {
                    long left = emit(binary.left());
                    long right = emit(binary.right());
                    instructions.addAll(List.of(binary.operation().opcode, ABSENT, left, right));
                    yield nextId++;
                }
            };
        }
    }

    private static final class Unsupported extends RuntimeException {
        private static final long serialVersionUID = 1L;

        Unsupported() {
            super(null, null, false, false);
        }
    }
}
