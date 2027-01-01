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
 * The miniKanren engine's core (Java/Truffle): logic variables, persistent AVL-tree substitutions,
 * occurs-checked unification, variable-indexed tree disequalities, suspended-goal watchlists, and
 * reification.
 *
 * <p>A logic variable is an immutable two-element vector whose tag is the default object, so it
 * needs no new runtime value type. Search states are immutable {@link KanrenState} objects backed
 * by a persistent AVL tree keyed by variable ID (for O(log n) lookup and safe structural sharing);
 * the empty list {@code ()} and manual association lists of {@code (variable . value)} pairs remain
 * accepted for backward compatibility. Records are transparent terms here: records of the same type
 * unify field by field and are rebuilt during reification. Scheme's {@code equal?} remains
 * identity-based for records.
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
        UNIFY("%mk-unify", 3, 3, Result.NEW_OBJECT),
        DISEQUAL("%mk-disequal", 3, 3, Result.NEW_OBJECT),
        DISEQUALITY_RESIDUALS("%mk-disequality-residuals", 2, 2, Result.NEW_LIST),
        SUSPEND("%mk-suspend", 3, 3, Result.NEW_OBJECT),
        POP_WOKEN("%mk-pop-woken", 1, 1, Result.NEW_LIST),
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
                case SUSPEND:
                    return new Suspend();
                case POP_WOKEN:
                    return new PopWoken();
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

    /** Immutable persistent AVL-tree node mapping a logic variable ID to its bound value. */
    private static final class SubstNode {
        final long key;
        final Object variable;
        final Object value;
        final SubstNode left;
        final SubstNode right;
        final int height;

        SubstNode(long key, Object variable, Object value, SubstNode left, SubstNode right) {
            this.key = key;
            this.variable = variable;
            this.value = value;
            this.left = left;
            this.right = right;
            this.height = 1 + Math.max(height(left), height(right));
        }

        static int height(SubstNode node) {
            return node == null ? 0 : node.height;
        }

        static SubstNode find(SubstNode node, long key) {
            SubstNode current = node;
            while (current != null) {
                if (key == current.key) {
                    return current;
                }
                current = key < current.key ? current.left : current.right;
            }
            return null;
        }

        private static SubstNode rotateRight(SubstNode y) {
            SubstNode x = y.left;
            SubstNode updatedY = new SubstNode(y.key, y.variable, y.value, x.right, y.right);
            return new SubstNode(x.key, x.variable, x.value, x.left, updatedY);
        }

        private static SubstNode rotateLeft(SubstNode x) {
            SubstNode y = x.right;
            SubstNode updatedX = new SubstNode(x.key, x.variable, x.value, x.left, y.left);
            return new SubstNode(y.key, y.variable, y.value, updatedX, y.right);
        }

        private static SubstNode balance(long key, Object variable, Object value, SubstNode left, SubstNode right) {
            int diff = height(left) - height(right);
            if (diff > 1) {
                SubstNode adjustedLeft = height(left.left) >= height(left.right) ? left : rotateLeft(left);
                return rotateRight(new SubstNode(key, variable, value, adjustedLeft, right));
            }
            if (diff < -1) {
                SubstNode adjustedRight = height(right.right) >= height(right.left) ? right : rotateRight(right);
                return rotateLeft(new SubstNode(key, variable, value, left, adjustedRight));
            }
            return new SubstNode(key, variable, value, left, right);
        }

        /** Persistent iterative insertion; AVL height is O(log N) <= 91 for all 64-bit IDs. */
        static SubstNode insert(SubstNode root, long key, Object variable, Object value) {
            SubstNode[] path = new SubstNode[96];
            boolean[] wentLeft = new boolean[96];
            int depth = 0;
            SubstNode current = root;
            while (current != null) {
                if (key == current.key) {
                    SubstNode updated = new SubstNode(key, variable, value, current.left, current.right);
                    for (int i = depth - 1; i >= 0; i--) {
                        SubstNode parent = path[i];
                        updated = wentLeft[i]
                                        ? new SubstNode(parent.key, parent.variable, parent.value, updated, parent.right)
                                        : new SubstNode(parent.key, parent.variable, parent.value, parent.left, updated);
                    }
                    return updated;
                }
                path[depth] = current;
                if (key < current.key) {
                    wentLeft[depth] = true;
                    current = current.left;
                } else {
                    wentLeft[depth] = false;
                    current = current.right;
                }
                depth++;
            }
            SubstNode updated = new SubstNode(key, variable, value, null, null);
            for (int i = depth - 1; i >= 0; i--) {
                SubstNode parent = path[i];
                updated = wentLeft[i]
                                ? balance(parent.key, parent.variable, parent.value, updated, parent.right)
                                : balance(parent.key, parent.variable, parent.value, parent.left, updated);
            }
            return updated;
        }
    }

    private record Binding(Object variable, Object value) {
    }

    /**
     * A conjunction of bindings that must never all hold, indexed by all free variable IDs
     * referenced anywhere in its bindings. See Rozplokhas and Boulytchev,
     * <a href="https://minikanren.org/workshop/2020/minikanren-2020-paper6.pdf">Certified Semantics
     * for Disequality</a>, section 4.2.
     */
    private record Disequality(List<Binding> bindings, long[] watchedVarIds, Disequality next) {
    }

    /**
     * A suspended Scheme goal waiting until any watched variable becomes bound. The Java runtime
     * treats {@code goal} as an opaque object and never invokes it; Scheme pops woken goals via
     * {@code %mk-pop-woken} and runs them in miniKanren's search stream.
     */
    private record Suspension(long[] watchedVarIds, Object goal, Suspension next) {
    }

    private record KanrenState(
                    SubstNode bindings,
                    Disequality disequalities,
                    Suspension suspensions,
                    Object woken,
                    SSymbol setTag) implements TruffleObject {
    }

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

    /** Extracts the persistent substitution tree from a state, empty list, or manual alist. */
    private static SubstNode toBindings(Object state, String who, int position) {
        if (state == SConstant.EMPTY_LIST) {
            return null;
        }
        if (state instanceof KanrenState ks) {
            return ks.bindings;
        }
        if (SPair.asPair(state) == null) {
            throw badSubstitution(who, position, state);
        }
        ArrayList<SPair> entries = new ArrayList<>();
        Object rest = state;
        while (rest != SConstant.EMPTY_LIST) {
            SPair p = SPair.asPair(rest);
            if (p == null) {
                throw badSubstitution(who, position, state);
            }
            SPair entry = SPair.asPair(p.car);
            if (entry == null) {
                throw badSubstitution(who, position, state);
            }
            entries.add(entry);
            rest = p.cdr;
        }
        // Insert from tail to head so earlier alist entries shadow later ones.
        SubstNode root = null;
        for (int i = entries.size() - 1; i >= 0; i--) {
            SPair entry = entries.get(i);
            if (isVar(entry.car)) {
                root = SubstNode.insert(root, varId((SVector) entry.car), entry.car, entry.cdr);
            }
        }
        return root;
    }

    /** Walks {@code value} through {@code bindings} until it is no longer a bound variable. */
    private static Object walkBindings(Object value, SubstNode bindings) {
        Object current = value;
        while (isVar(current)) {
            SubstNode node = SubstNode.find(bindings, varId((SVector) current));
            if (node == null) {
                return current;
            }
            current = node.value;
        }
        return current;
    }

    @TruffleBoundary
    private static Object walkState(Object value, Object state, String who, int position) {
        return walkBindings(value, toBindings(state, who, position));
    }

    /** Whether {@code var} occurs in {@code term} under {@code bindings}; iterative, with a stack. */
    private static boolean occurs(Object var, Object term, SubstNode bindings) {
        long targetId = varId((SVector) var);
        Deque<Object> stack = new ArrayDeque<>();
        IdentityHashMap<Object, Boolean> seen = new IdentityHashMap<>();
        stack.push(term);
        while (!stack.isEmpty()) {
            Object value = walkBindings(stack.pop(), bindings);
            if (isVar(value)) {
                if (varId((SVector) value) == targetId) {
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

    private record UnifyOutcome(SubstNode bindings, List<Binding> delta) {
    }

    /** Tentatively unifies the worklist's equations, without checking the constraint store. */
    private static UnifyOutcome unifyPairs(Deque<Object> stack, SubstNode initial) {
        SubstNode s = initial;
        ArrayList<Binding> delta = null;
        IdentityHashMap<Object, IdentityHashMap<Object, Boolean>> seen = new IdentityHashMap<>();
        while (!stack.isEmpty()) {
            Object a = stack.pop();
            Object b = stack.pop();
            Object x = walkBindings(a, s);
            Object y = walkBindings(b, s);
            if (x == y) {
                continue;
            }
            if (isVar(x) && isVar(y) && sameVar(x, y)) {
                continue;
            }
            if (isVar(x)) {
                if (occurs(x, y, s)) {
                    return null;
                }
                s = SubstNode.insert(s, varId((SVector) x), x, y);
                if (delta == null) {
                    delta = new ArrayList<>();
                }
                delta.add(new Binding(x, y));
            } else if (isVar(y)) {
                if (occurs(y, x, s)) {
                    return null;
                }
                s = SubstNode.insert(s, varId((SVector) y), y, x);
                if (delta == null) {
                    delta = new ArrayList<>();
                }
                delta.add(new Binding(y, x));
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
                    return null;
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
                    return null;
                }
                if (alreadyCompared(x, y, seen)) {
                    continue;
                }
                for (int i = rx.type.fieldNames.length - 1; i >= 0; i--) {
                    stack.push(ry.get(i));
                    stack.push(rx.get(i));
                }
            } else if (x instanceof SRecord || y instanceof SRecord) {
                return null;
            } else if (!ControlPrimitives.Equal.equal(x, y)) {
                return null;
            }
        }
        return new UnifyOutcome(s, delta == null ? List.of() : List.copyOf(delta));
    }

    private static UnifyOutcome unifyTerms(Object u, Object v, SubstNode bindings) {
        Deque<Object> stack = new ArrayDeque<>();
        stack.push(v);
        stack.push(u);
        return unifyPairs(stack, bindings);
    }

    private static boolean alreadyCompared(Object left, Object right,
                    IdentityHashMap<Object, IdentityHashMap<Object, Boolean>> seen) {
        IdentityHashMap<Object, Boolean> rights = seen.computeIfAbsent(left, _ -> new IdentityHashMap<>());
        return rights.put(right, Boolean.TRUE) != null;
    }

    private static long[] toVarIdArray(Set<Long> ids) {
        long[] result = new long[ids.size()];
        int i = 0;
        for (Long id : ids) {
            result[i++] = id;
        }
        return result;
    }

    private static long[] watchedVariablesForBindings(List<Binding> bindings, SubstNode subst) {
        Deque<Object> stack = new ArrayDeque<>();
        for (Binding binding : bindings) {
            stack.push(binding.variable);
            stack.push(binding.value);
        }
        return toVarIdArray(collectVariables(stack, subst));
    }

    private static boolean watchesAny(long[] watchedVarIds, Set<Long> boundVarIds) {
        for (long id : watchedVarIds) {
            if (boundVarIds.contains(id)) {
                return true;
            }
        }
        return false;
    }

    /** Extends a branch's substitution, verifies touched disequalities, and queues woken goals. */
    @TruffleBoundary
    private static Object unify(Object u, Object v, Object state) {
        SubstNode subst = toBindings(state, "%mk-unify", 3);
        UnifyOutcome outcome = unifyTerms(u, v, subst);
        if (outcome == null) {
            return Boolean.FALSE;
        }
        if (outcome.delta.isEmpty()) {
            return state;
        }
        SubstNode extended = outcome.bindings;
        if (!(state instanceof KanrenState ks)) {
            return new KanrenState(extended, null, null, SConstant.EMPTY_LIST, null);
        }
        Set<Long> boundVarIds = null;
        if (ks.disequalities != null || ks.suspensions != null) {
            boundVarIds = new HashSet<>(outcome.delta.size() * 2);
            for (Binding binding : outcome.delta) {
                boundVarIds.add(varId((SVector) binding.variable));
            }
        }
        Disequality remainingDisequalities = null;
        if (ks.disequalities != null) {
            DisequalityResult verified = verifyDisequalities(ks.disequalities, extended, ks.setTag, boundVarIds);
            if (!verified.valid) {
                return Boolean.FALSE;
            }
            remainingDisequalities = verified.remaining;
        }
        Suspension remainingSuspensions = null;
        Object woken = ks.woken;
        if (ks.suspensions != null) {
            ArrayList<Suspension> kept = new ArrayList<>();
            ArrayList<Object> newlyWoken = new ArrayList<>();
            for (Suspension s = ks.suspensions; s != null; s = s.next) {
                if (watchesAny(s.watchedVarIds, boundVarIds)) {
                    newlyWoken.add(s.goal);
                } else {
                    kept.add(s);
                }
            }
            for (int i = kept.size() - 1; i >= 0; i--) {
                Suspension s = kept.get(i);
                remainingSuspensions = new Suspension(s.watchedVarIds, s.goal, remainingSuspensions);
            }
            for (int i = newlyWoken.size() - 1; i >= 0; i--) {
                woken = new SPair(newlyWoken.get(i), woken);
            }
        }
        return new KanrenState(extended, remainingDisequalities, remainingSuspensions, woken, ks.setTag);
    }

    private record DisequalityResult(boolean valid, Disequality remaining) {
    }

    private static DisequalityResult verifyDisequalities(
                    Disequality head, SubstNode subst, SSymbol setTag, Set<Long> boundVarIds) {
        ArrayList<Disequality> outstanding = new ArrayList<>();
        Deque<Object> equations = new ArrayDeque<>();
        IdentityHashMap<Object, TreeVisit> visited = new IdentityHashMap<>();
        for (Disequality clause = head; clause != null; clause = clause.next) {
            if (!watchesAny(clause.watchedVarIds, boundVarIds)) {
                outstanding.add(clause);
                continue;
            }
            for (Binding binding : clause.bindings.reversed()) {
                requireTree(binding.variable, subst, setTag, visited);
                requireTree(binding.value, subst, setTag, visited);
                equations.push(binding.value);
                equations.push(binding.variable);
            }
            UnifyOutcome trial = unifyPairs(equations, subst);
            equations.clear();
            if (trial == null) {
                // Disproved: this disequality is now permanently satisfied.
                continue;
            }
            if (trial.delta.isEmpty()) {
                // Violated: all bindings in the disequality hold under subst.
                return new DisequalityResult(false, null);
            }
            long[] watched = watchedVariablesForBindings(trial.delta, subst);
            outstanding.add(new Disequality(trial.delta, watched, null));
        }
        Disequality remaining = null;
        for (int i = outstanding.size() - 1; i >= 0; i--) {
            Disequality clause = outstanding.get(i);
            remaining = new Disequality(clause.bindings, clause.watchedVarIds, remaining);
        }
        return new DisequalityResult(true, remaining);
    }

    @TruffleBoundary
    private static Object disequal(Object left, Object right, Object state, SchemeContext context) {
        SubstNode subst = toBindings(state, "%mk-disequal", 3);
        SSymbol setTag = context.symbols.intern("set");
        IdentityHashMap<Object, TreeVisit> visited = new IdentityHashMap<>();
        requireTree(left, subst, setTag, visited);
        requireTree(right, subst, setTag, visited);
        UnifyOutcome trial = unifyTerms(left, right, subst);
        if (trial == null) {
            return state;
        }
        if (trial.delta.isEmpty()) {
            return Boolean.FALSE;
        }
        long[] watched = watchedVariablesForBindings(trial.delta, subst);
        Disequality previous = state instanceof KanrenState ks ? ks.disequalities : null;
        Suspension suspensions = state instanceof KanrenState ks ? ks.suspensions : null;
        Object woken = state instanceof KanrenState ks ? ks.woken : SConstant.EMPTY_LIST;
        return new KanrenState(subst, new Disequality(trial.delta, watched, previous), suspensions, woken, setTag);
    }

    @TruffleBoundary
    private static Object suspend(Object watchedTerms, Object goal, Object state) {
        SubstNode subst = toBindings(state, "%mk-suspend", 3);
        Deque<Object> stack = new ArrayDeque<>();
        stack.push(watchedTerms);
        Set<Long> freeVars = collectVariables(stack, subst);
        if (freeVars.isEmpty()) {
            return Boolean.FALSE;
        }
        long[] watched = toVarIdArray(freeVars);
        Disequality disequalities = state instanceof KanrenState ks ? ks.disequalities : null;
        Suspension previous = state instanceof KanrenState ks ? ks.suspensions : null;
        Object woken = state instanceof KanrenState ks ? ks.woken : SConstant.EMPTY_LIST;
        SSymbol setTag = state instanceof KanrenState ks ? ks.setTag : null;
        return new KanrenState(subst, disequalities, new Suspension(watched, goal, previous), woken, setTag);
    }

    @TruffleBoundary
    private static Object popWoken(Object state) {
        toBindings(state, "%mk-pop-woken", 1);
        if (state instanceof KanrenState ks && ks.woken != SConstant.EMPTY_LIST) {
            KanrenState clean = new KanrenState(ks.bindings, ks.disequalities, ks.suspensions, SConstant.EMPTY_LIST, ks.setTag);
            return new SPair(ks.woken, clean);
        }
        return Boolean.FALSE;
    }

    private record TreeVisited(Object term) {
    }

    private enum TreeVisit {
        ACTIVE,
        DONE
    }

    /** The Scheme layer has separate extensional set equality. A tree constraint excludes sets. */
    private static void requireTree(Object term, SubstNode subst, SSymbol setTag, IdentityHashMap<Object, TreeVisit> visited) {
        Deque<Object> stack = new ArrayDeque<>();
        stack.push(term);
        while (!stack.isEmpty()) {
            Object current = stack.pop();
            if (current instanceof TreeVisited finished) {
                visited.put(finished.term, TreeVisit.DONE);
                continue;
            }
            Object value = walkBindings(current, subst);
            if (isVar(value) || !isContainer(value)) {
                continue;
            }
            TreeVisit previous = visited.putIfAbsent(value, TreeVisit.ACTIVE);
            if (previous == TreeVisit.DONE) {
                continue;
            }
            if (previous == TreeVisit.ACTIVE || value instanceof SVector vector && vector.length != 0 && walkBindings(vector.get(0), subst) == setTag) {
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

    private static Set<Long> collectVariables(Deque<Object> stack, SubstNode subst) {
        Set<Long> variables = new HashSet<>();
        Set<Object> visited = Collections.newSetFromMap(new IdentityHashMap<>());
        while (!stack.isEmpty()) {
            Object value = walkBindings(stack.pop(), subst);
            if (isVar(value)) {
                variables.add(varId((SVector) value));
            } else if (isContainer(value) && visited.add(value)) {
                pushChildren(value, stack);
            }
        }
        return variables;
    }

    @TruffleBoundary
    private static Object disequalityResiduals(Object query, Object state) {
        toBindings(state, "%mk-disequality-residuals", 2);
        if (!(state instanceof KanrenState ks) || ks.disequalities == null) {
            return SConstant.EMPTY_LIST;
        }
        Deque<Object> terms = new ArrayDeque<>();
        terms.push(query);
        Set<Long> visible = collectVariables(terms, ks.bindings);
        Object residuals = SConstant.EMPTY_LIST;
        for (Disequality clause = ks.disequalities; clause != null; clause = clause.next) {
            for (Binding binding : clause.bindings) {
                terms.push(binding.variable);
                terms.push(binding.value);
            }
            // A hidden variable can always take a fresh symbol that falsifies its equation.
            if (visible.containsAll(collectVariables(terms, ks.bindings))) {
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
    private static Object deepWalk(Object term, Object state) {
        return deepWalkBindings(term, toBindings(state, "%mk-deep-walk", 2));
    }

    private static Object deepWalkBindings(Object term, SubstNode subst) {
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
                Object value = walkBindings(task, subst);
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
    private static boolean groundNotEqual(Object left, Object right, Object state) {
        SubstNode subst = toBindings(state, "%mk-ground-not-equal?", 3);
        return !ControlPrimitives.Equal.equal(deepWalkBindings(left, subst), deepWalkBindings(right, subst));
    }

    /** Reifies {@code term} under {@code state}: unbound variables become symbols _.0, _.1, ... */
    @TruffleBoundary
    private static Object reify(Object term, Object state, SchemeContext context) {
        SubstNode subst = toBindings(state, "%mk-reify", 2);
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
                Object value = walkBindings(task, subst);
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
            return walkState(args[1], args[2], "%mk-walk", 2);
        }
    }

    static final class DeepWalk extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return deepWalk(args[1], args[2]);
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
            return disequalityResiduals(args[1], args[2]);
        }
    }

    static final class Suspend extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return suspend(args[1], args[2], args[3]);
        }
    }

    static final class PopWoken extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return popWoken(args[1]);
        }
    }

    static final class Reify extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return reify(args[1], args[2], SchemeContext.get(this));
        }
    }

    static final class GroundNotEqual extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return groundNotEqual(args[1], args[2], args[3]);
        }
    }
}
