package scheme.builtins;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicLong;
import java.util.function.Supplier;

import com.oracle.truffle.api.CompilerDirectives.TruffleBoundary;
import com.oracle.truffle.api.interop.TruffleObject;

import scheme.runtime.PrimitiveNode;
import scheme.runtime.PrimitiveSpec;
import scheme.runtime.PrimitiveSpec.Result;
import scheme.runtime.SchemeContext;
import scheme.runtime.SchemeError;
import scheme.runtime.staticobject.SRecord;
import scheme.runtime.value.SConstant;
import scheme.runtime.value.SPair;
import scheme.runtime.value.SRecordType;
import scheme.runtime.value.SSymbol;
import scheme.runtime.value.SVector;

/**
 * The miniKanren engine's core (Java/Truffle): logic variables, walking a substitution,
 * unification with an occurs check, and reification.
 *
 * <p>A logic variable is an immutable two-element vector whose tag is the default object, so it
 * needs no new runtime value type. A substitution is an association list of {@code (variable .
 * value)} pairs. A search state carries a separate store only while a disequality is pending.
 * Records are transparent terms here: records of the same type unify field by field and are
 * rebuilt during reification.
 * Scheme's {@code equal?} remains identity-based for records.
 */
final class MiniKanrenPrimitives {

    private MiniKanrenPrimitives() {
    }

    /** This engine's primitives, as {@code Builtins} registers them. */
    static List<PrimitiveSpec> primitives() {
        List<PrimitiveSpec> specs = new ArrayList<>();
        for (Primitive primitive : Primitive.values()) {
            specs.add(primitive.spec);
        }
        return specs;
    }

    enum Primitive implements Supplier<PrimitiveNode> {
        VAR("%mk-var", 0, 0, Result.NEW_OBJECT),
        IS_VAR("%mk-var?", 1, 1),
        VAR_ID("%mk-var-id", 1, 1),
        WALK("%mk-walk", 2, 2),
        DEEP_WALK("%mk-deep-walk", 2, 2, Result.NEW_OBJECT),
        UNIFY("%mk-unify", 3, 3, Result.NEW_LIST),
        DISEQUAL("%mk-disequal", 3, 3, Result.NEW_OBJECT),
        DISEQUALITY_RESIDUALS("%mk-disequality-residuals", 2, 2, Result.NEW_LIST),
        REIFY("%mk-reify", 2, 2, Result.NEW_OBJECT),
        GROUND_NOT_EQUAL("%mk-ground-not-equal?", 3, 3);

        final PrimitiveSpec spec;

        Primitive(String name, int minArgs, int maxArgs) {
            this(name, minArgs, maxArgs, Result.VALUE);
        }

        Primitive(String name, int minArgs, int maxArgs, Result result) {
            this.spec = new PrimitiveSpec(name, minArgs, maxArgs, this, result);
        }

        @Override
        public PrimitiveNode get() {
            return (PrimitiveNode) node();
        }

        private Object node() {
            switch (this) {
                case VAR:
                    return new MakeVar();
                case IS_VAR:
                    return new IsVar();
                case VAR_ID:
                    return new VarId();
                case WALK:
                    return new Walk();
                case DEEP_WALK:
                    return new DeepWalk();
                case UNIFY:
                    return new Unify();
                case DISEQUAL:
                    return new Disequal();
                case DISEQUALITY_RESIDUALS:
                    return new DisequalityResiduals();
                case REIFY:
                    return new Reify();
                case GROUND_NOT_EQUAL:
                    return new GroundNotEqual();
                default:
                    throw new AssertionError(this);
            }
        }
    }

    private static final AtomicLong NEXT_ID = new AtomicLong();

    /** A fresh logic variable: the tag is the default object, which no program can write. */
    @TruffleBoundary
    private static SVector newVariable() {
        long id = NEXT_ID.getAndIncrement();
        return new SVector(new Object[]{SConstant.DEFAULT, id}, true);
    }

    static boolean isVar(Object value) {
        if (value instanceof SVector v && v.length == 2 && v.get(0) == SConstant.DEFAULT) {
            return v.get(1) instanceof Long;
        }
        return false;
    }

    private static long varId(SVector var) {
        return (Long) var.get(1);
    }

    private static boolean sameVar(Object a, Object b) {
        if (a == b) {
            return true;
        }
        return isVar(a) && isVar(b) && varId((SVector) a) == varId((SVector) b);
    }

    private static SchemeError badSubstitution(String who, int position, Object subst) {
        return SchemeError.argument(who, position, "substitution (a list of (variable . value) pairs)", subst);
    }

    private static void checkSubstitution(Object subst, String who, int position) {
        if (subst != SConstant.EMPTY_LIST && SPair.asPair(subst) == null) {
            throw badSubstitution(who, position, subst);
        }
    }

    private static Object substitution(Object state) {
        return state instanceof DisequalityState constrained ? constrained.substitution : state;
    }

    /** The pair whose car is {@code var}, or null; walks the substitution list iteratively. */
    private static SPair findBinding(Object var, Object subst, String who, int position) {
        Object rest = subst;
        while (rest != SConstant.EMPTY_LIST) {
            SPair p = SPair.asPair(rest);
            if (p == null) {
                throw badSubstitution(who, position, subst);
            }
            SPair entry = SPair.asPair(p.car);
            if (entry == null) {
                throw badSubstitution(who, position, subst);
            }
            if (sameVar(entry.car, var)) {
                return entry;
            }
            rest = p.cdr;
        }
        return null;
    }

    /** Walks {@code value} through {@code subst} until it is no longer a bound variable. */
    private static Object walk(Object value, Object subst, String who, int position) {
        checkSubstitution(subst, who, position);
        Object current = value;
        while (isVar(current)) {
            SPair entry = findBinding(current, subst, who, position);
            if (entry == null) {
                return current;
            }
            current = entry.cdr;
        }
        return current;
    }

    /** Whether {@code var} occurs in {@code term} under {@code subst}; iterative, with a stack. */
    private static boolean occurs(Object var, Object term, Object subst, String who, int position) {
        Deque<Object> stack = new ArrayDeque<>();
        IdentityHashMap<Object, Boolean> seen = new IdentityHashMap<>();
        stack.push(term);
        while (!stack.isEmpty()) {
            Object value = walk(stack.pop(), subst, who, position);
            if (isVar(value)) {
                if (sameVar(value, var)) {
                    return true;
                }
            } else if (value instanceof SPair p) {
                if (seen.put(value, Boolean.TRUE) != null) {
                    continue;
                }
                stack.push(p.car);
                stack.push(p.cdr);
            } else if (value instanceof SVector v) {
                if (seen.put(value, Boolean.TRUE) != null) {
                    continue;
                }
                for (int i = v.length - 1; i >= 0; i--) {
                    stack.push(v.get(i));
                }
            } else if (value instanceof SRecord record) {
                if (seen.put(value, Boolean.TRUE) != null) {
                    continue;
                }
                for (int i = record.type.fieldNames.length - 1; i >= 0; i--) {
                    stack.push(record.get(i));
                }
            }
        }
        return false;
    }

    /** Extends a branch's substitution and checks its outstanding disequalities. */
    @TruffleBoundary
    private static Object unify(Object u, Object v, Object state) {
        Object subst = substitution(state);
        Object extended = unifyTerms(u, v, subst, "%mk-unify");
        if (extended == subst) {
            return state;
        }
        if (extended == Boolean.FALSE || !(state instanceof DisequalityState constrained)) {
            return extended;
        }
        return verifyDisequalities(constrained, extended);
    }

    private static Object unifyTerms(Object u, Object v, Object subst, String who) {
        Deque<Object> stack = new ArrayDeque<>();
        stack.push(v);
        stack.push(u);
        return unifyPairs(stack, subst, who);
    }

    /** Tentatively unifies the worklist's equations, without checking the constraint store. */
    private static Object unifyPairs(Deque<Object> stack, Object subst, String who) {
        checkSubstitution(subst, who, 3);
        Object s = subst;
        IdentityHashMap<Object, IdentityHashMap<Object, Boolean>> seen = new IdentityHashMap<>();
        while (!stack.isEmpty()) {
            Object a = stack.pop();
            Object b = stack.pop();
            Object x = walk(a, s, who, 3);
            Object y = walk(b, s, who, 3);
            if (x == y) {
                continue;
            }
            if (isVar(x) && isVar(y) && sameVar(x, y)) {
                continue;
            }
            if (isVar(x)) {
                if (occurs(x, y, s, who, 3)) {
                    return Boolean.FALSE;
                }
                s = new SPair(new SPair(x, y), s);
            } else if (isVar(y)) {
                if (occurs(y, x, s, who, 3)) {
                    return Boolean.FALSE;
                }
                s = new SPair(new SPair(y, x), s);
            } else if (x instanceof SPair px && y instanceof SPair py) {
                if (alreadyCompared(x, y, seen)) {
                    continue;
                }
                stack.push(py.cdr);
                stack.push(px.cdr);
                stack.push(py.car);
                stack.push(px.car);
            } else if (x instanceof SVector vx && y instanceof SVector vy) {
                if (vx.length != vy.length) {
                    return Boolean.FALSE;
                }
                if (alreadyCompared(x, y, seen)) {
                    continue;
                }
                for (int i = vx.length - 1; i >= 0; i--) {
                    stack.push(vy.get(i));
                    stack.push(vx.get(i));
                }
            } else if (x instanceof SRecord rx && y instanceof SRecord ry) {
                if (rx.type != ry.type) {
                    return Boolean.FALSE;
                }
                if (alreadyCompared(x, y, seen)) {
                    continue;
                }
                for (int i = rx.type.fieldNames.length - 1; i >= 0; i--) {
                    stack.push(ry.get(i));
                    stack.push(rx.get(i));
                }
            } else if (x instanceof SRecord || y instanceof SRecord) {
                return Boolean.FALSE;
            } else if (!ControlPrimitives.Equal.equal(x, y)) {
                return Boolean.FALSE;
            }
        }
        return s;
    }

    private static boolean alreadyCompared(Object left, Object right,
                    IdentityHashMap<Object, IdentityHashMap<Object, Boolean>> seen) {
        IdentityHashMap<Object, Boolean> rights = seen.computeIfAbsent(left, _ -> new IdentityHashMap<>());
        return rights.put(right, Boolean.TRUE) != null;
    }

    private record Binding(Object variable, Object value) {
    }

    /**
     * A conjunction of bindings that must never all hold. See Rozplokhas and Boulytchev,
     * <a href="https://minikanren.org/workshop/2020/minikanren-2020-paper6.pdf">Certified Semantics
     * for Disequality</a>, section 4.2.
     */
    private record Disequality(List<Binding> bindings, Disequality next) {
    }

    private record DisequalityState(Object substitution, Disequality disequalities, SSymbol setTag) implements TruffleObject {
    }

    @TruffleBoundary
    private static Object disequal(Object left, Object right, Object state, SchemeContext context) {
        Object subst = substitution(state);
        SSymbol setTag = context.symbols.intern("set");
        IdentityHashMap<Object, TreeVisit> visited = new IdentityHashMap<>();
        requireTree(left, subst, setTag, visited);
        requireTree(right, subst, setTag, visited);
        Object trial = unifyTerms(left, right, subst, "%mk-disequal");
        if (trial == Boolean.FALSE) {
            return state;
        }
        if (trial == subst) {
            return Boolean.FALSE;
        }
        Disequality previous = state instanceof DisequalityState constrained ? constrained.disequalities : null;
        return new DisequalityState(subst, new Disequality(bindingDelta(trial, subst), previous), setTag);
    }

    private static List<Binding> bindingDelta(Object extended, Object subst) {
        ArrayList<Binding> bindings = new ArrayList<>();
        for (Object current = extended; current != subst; current = ((SPair) current).cdr) {
            SPair entry = (SPair) ((SPair) current).car;
            bindings.add(new Binding(entry.car, entry.cdr));
        }
        return List.copyOf(bindings.reversed());
    }

    private static Object verifyDisequalities(DisequalityState state, Object subst) {
        Deque<List<Binding>> outstanding = new ArrayDeque<>();
        Deque<Object> equations = new ArrayDeque<>();
        IdentityHashMap<Object, TreeVisit> visited = new IdentityHashMap<>();
        for (Disequality clause = state.disequalities; clause != null; clause = clause.next) {
            for (Binding binding : clause.bindings.reversed()) {
                requireTree(binding.variable, subst, state.setTag, visited);
                requireTree(binding.value, subst, state.setTag, visited);
                equations.push(binding.value);
                equations.push(binding.variable);
            }
            Object trial = unifyPairs(equations, subst, "=/=");
            equations.clear();
            if (trial == subst) {
                return Boolean.FALSE;
            }
            if (trial != Boolean.FALSE) {
                outstanding.push(bindingDelta(trial, subst));
            }
        }
        Disequality remaining = null;
        for (List<Binding> bindings : outstanding) {
            remaining = new Disequality(bindings, remaining);
        }
        return remaining == null ? subst : new DisequalityState(subst, remaining, state.setTag);
    }

    private record TreeVisited(Object term) {
    }

    private enum TreeVisit {
        ACTIVE,
        DONE
    }

    /** The Scheme layer has separate extensional set equality. A tree constraint excludes sets. */
    private static void requireTree(Object term, Object subst, SSymbol setTag, IdentityHashMap<Object, TreeVisit> visited) {
        Deque<Object> stack = new ArrayDeque<>();
        stack.push(term);
        while (!stack.isEmpty()) {
            Object current = stack.pop();
            if (current instanceof TreeVisited finished) {
                visited.put(finished.term, TreeVisit.DONE);
                continue;
            }
            Object value = walk(current, subst, "%mk-disequal", 3);
            if (isVar(value) || !isContainer(value)) {
                continue;
            }
            TreeVisit previous = visited.putIfAbsent(value, TreeVisit.ACTIVE);
            if (previous == TreeVisit.DONE) {
                continue;
            }
            if (previous == TreeVisit.ACTIVE || value instanceof SVector vector && vector.length != 0 && walk(vector.get(0), subst, "%mk-disequal", 3) == setTag) {
                throw SchemeError.of("=/=: expected a finite tree without sets", term);
            }
            stack.push(new TreeVisited(value));
            pushChildren(value, stack);
        }
    }

    private static boolean isContainer(Object value) {
        return value instanceof SPair || value instanceof SVector || value instanceof SRecord;
    }

    private static void pushChildren(Object value, Deque<Object> stack) {
        if (value instanceof SPair pair) {
            stack.push(pair.cdr);
            stack.push(pair.car);
        } else if (value instanceof SVector vector) {
            for (int i = vector.length - 1; i >= 0; i--) {
                stack.push(vector.get(i));
            }
        } else if (value instanceof SRecord record) {
            for (int i = record.type.fieldNames.length - 1; i >= 0; i--) {
                stack.push(record.get(i));
            }
        }
    }

    private static Set<Long> collectVariables(Deque<Object> stack, Object subst) {
        Set<Long> variables = new HashSet<>();
        Set<Object> visited = Collections.newSetFromMap(new IdentityHashMap<>());
        while (!stack.isEmpty()) {
            Object value = walk(stack.pop(), subst, "%mk-disequality-residuals", 2);
            if (isVar(value)) {
                variables.add(varId((SVector) value));
            } else if (isContainer(value) && visited.add(value)) {
                pushChildren(value, stack);
            }
        }
        return variables;
    }

    @TruffleBoundary
    private static Object disequalityResiduals(Object query, DisequalityState constrained) {
        Deque<Object> terms = new ArrayDeque<>();
        terms.push(query);
        Set<Long> visible = collectVariables(terms, constrained.substitution);
        Object residuals = SConstant.EMPTY_LIST;
        for (Disequality clause = constrained.disequalities; clause != null; clause = clause.next) {
            for (Binding binding : clause.bindings) {
                terms.push(binding.variable);
                terms.push(binding.value);
            }
            // A hidden variable can always take a fresh symbol that falsifies its equation.
            if (visible.containsAll(collectVariables(terms, constrained.substitution))) {
                Object bindings = SConstant.EMPTY_LIST;
                for (Binding binding : clause.bindings.reversed()) {
                    Object equation = new SPair(binding.variable, new SPair(binding.value, SConstant.EMPTY_LIST));
                    bindings = new SPair(equation, bindings);
                }
                residuals = new SPair(bindings, residuals);
            }
        }
        return residuals;
    }

    private record BuildPair() {
    }

    private record BuildVector(int length) {
    }

    private record BuildRecord(SRecordType type) {
    }

    /** Walks pairs and vectors iteratively, preserving record identity for the set and alist predicates. */
    @TruffleBoundary
    private static Object deepWalk(Object term, Object subst) {
        return deepWalk(term, subst, "%mk-deep-walk");
    }

    @TruffleBoundary
    private static Object deepWalk(Object term, Object subst, String who) {
        checkSubstitution(subst, who, 2);
        Deque<Object> tasks = new ArrayDeque<>();
        Deque<Object> results = new ArrayDeque<>();
        tasks.push(term);
        while (!tasks.isEmpty()) {
            Object task = tasks.pop();
            if (task instanceof BuildPair) {
                Object cdr = results.pop();
                Object car = results.pop();
                results.push(new SPair(car, cdr));
            } else if (task instanceof BuildVector build) {
                Object[] elements = new Object[build.length];
                for (int i = build.length - 1; i >= 0; i--) {
                    elements[i] = results.pop();
                }
                results.push(new SVector(elements, false));
            } else {
                Object value = walk(task, subst, who, 2);
                if (value instanceof SPair p) {
                    tasks.push(new BuildPair());
                    tasks.push(p.cdr);
                    tasks.push(p.car);
                } else if (value instanceof SVector v) {
                    tasks.push(new BuildVector(v.length));
                    for (int i = v.length - 1; i >= 0; i--) {
                        tasks.push(v.get(i));
                    }
                } else {
                    results.push(value);
                }
            }
        }
        return results.pop();
    }

    /** Disequality for terms whose set-specific equality has already been excluded by Scheme. */
    @TruffleBoundary
    private static boolean groundNotEqual(Object left, Object right, Object subst) {
        checkSubstitution(subst, "%mk-ground-not-equal?", 3);
        return !ControlPrimitives.Equal.equal(deepWalk(left, subst, "%mk-ground-not-equal?"),
                        deepWalk(right, subst, "%mk-ground-not-equal?"));
    }

    /** Reifies {@code term} under {@code subst}: unbound variables become symbols _.0, _.1, ... */
    @TruffleBoundary
    private static Object reify(Object term, Object subst, SchemeContext context) {
        checkSubstitution(subst, "%mk-reify", 2);
        Map<Long, Long> canonical = new HashMap<>();
        Deque<Object> tasks = new ArrayDeque<>();
        Deque<Object> results = new ArrayDeque<>();
        tasks.push(term);
        while (!tasks.isEmpty()) {
            Object task = tasks.pop();
            if (task instanceof BuildPair) {
                Object cdr = results.pop();
                Object car = results.pop();
                results.push(new SPair(car, cdr));
            } else if (task instanceof BuildVector build) {
                Object[] elements = new Object[build.length];
                for (int i = build.length - 1; i >= 0; i--) {
                    elements[i] = results.pop();
                }
                results.push(new SVector(elements, false));
            } else if (task instanceof BuildRecord build) {
                SRecord record = build.type.factory.create(build.type);
                for (int i = build.type.fieldNames.length - 1; i >= 0; i--) {
                    record.set(i, results.pop());
                }
                results.push(record);
            } else {
                Object value = walk(task, subst, "%mk-reify", 2);
                if (isVar(value)) {
                    long id = varId((SVector) value);
                    Long index = canonical.get(id);
                    if (index == null) {
                        index = (long) canonical.size();
                        canonical.put(id, index);
                    }
                    results.push(context.symbols.intern("_." + index));
                } else if (value instanceof SPair p) {
                    tasks.push(new BuildPair());
                    tasks.push(p.cdr);
                    tasks.push(p.car);
                } else if (value instanceof SVector v) {
                    tasks.push(new BuildVector(v.length));
                    for (int i = v.length - 1; i >= 0; i--) {
                        tasks.push(v.get(i));
                    }
                } else if (value instanceof SRecord record) {
                    tasks.push(new BuildRecord(record.type));
                    for (int i = record.type.fieldNames.length - 1; i >= 0; i--) {
                        tasks.push(record.get(i));
                    }
                } else {
                    results.push(value);
                }
            }
        }
        return results.pop();
    }

    static final class MakeVar extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return newVariable();
        }
    }

    static final class IsVar extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return isVar(args[1]);
        }
    }

    static final class VarId extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            if (!isVar(args[1])) {
                throw SchemeError.argument("%mk-var-id", 1, "logic variable", args[1]);
            }
            return varId((SVector) args[1]);
        }
    }

    static final class Walk extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return walk(args[1], substitution(args[2]), "%mk-walk", 2);
        }
    }

    static final class DeepWalk extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return deepWalk(args[1], substitution(args[2]));
        }
    }

    static final class Unify extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return unify(args[1], args[2], args[3]);
        }
    }

    static final class Disequal extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return disequal(args[1], args[2], args[3], SchemeContext.get(this));
        }
    }

    static final class DisequalityResiduals extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return args[2] instanceof DisequalityState constrained ? disequalityResiduals(args[1], constrained) : SConstant.EMPTY_LIST;
        }
    }

    static final class Reify extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return reify(args[1], substitution(args[2]), SchemeContext.get(this));
        }
    }

    static final class GroundNotEqual extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return groundNotEqual(args[1], args[2], substitution(args[3]));
        }
    }
}
