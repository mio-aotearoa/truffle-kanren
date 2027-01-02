package scheme.builtins;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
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
 * The miniKanren engine's core (Java/Truffle): dedicated {@link LogicVar} objects with scoped
 * {@code set-var-val!} in-place binding (Ballantyne &amp; Byrd, faster-minikanren), direct
 * {@code Object[]} 16-way persistent trie substitutions, PE-friendly pair-spine unification with
 * rollback, Bloom-indexed flat single-binding disequalities, suspended-goal watchlists, extensional
 * set unification, and iterative reification with inline set canonicalization.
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
        VAR("%mk-var", 0, 1, Result.NEW_OBJECT),
        SCOPE("%mk-scope", 1, 1, Result.NEW_OBJECT),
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
                case SCOPE:
                    return new NewScope();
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

    private static final long VAR_BLOCK_SIZE = 65536L;
    private static final AtomicLong NEXT_ID = new AtomicLong();
    private static final Object BUILD_PAIR = new Object();
    private static final DisequalityResult DISEQ_FAILED = new DisequalityResult(false, null, 0L);

    /**
     * Compact logic variable: unique monotonic {@code id}, creation {@code scope} (0 means
     * non-local / never mutated), and an optional in-place bound {@code val} written only when no
     * disjunction has occurred since creation and no constraint watches this variable.
     */
    private static final class LogicVar implements TruffleObject {
        final long id;
        final long scope;
        Object val;

        LogicVar(long id, long scope) {
            this.id = id;
            this.scope = scope;
        }

        @Override
        public String toString() {
            return "#<var " + id + ">";
        }
    }

    /**
     * Immutable 16-way persistent trie mapping {@code long} variable IDs to their bound terms.
     * Nodes are either {@code null}, a {@link SubstLeaf}, or a direct {@code Object[]} branch
     * array (length 1..16, no wrapper object). Maximum depth is 16 (64 / 4 bits), independent of
     * Scheme stack depth.
     */
    private record SubstLeaf(long key, Object value) {
    }

    private static Object findValue(Object map, long key) {
        Object current = map;
        long k = key;
        while (current != null) {
            if (current instanceof SubstLeaf leaf) {
                return leaf.key == key ? leaf.value : null;
            }
            Object[] branch = (Object[]) current;
            int idx = (int) (k & 15L);
            if (idx >= branch.length) {
                return null;
            }
            current = branch[idx];
            k >>>= 4;
        }
        return null;
    }

    private static Object[] putSlot(Object[] old, int idx, Object child) {
        int len = old.length;
        Object[] next = Arrays.copyOf(old, idx >= len ? idx + 1 : len);
        next[idx] = child;
        return next;
    }

    private static Object[] makeTwoSlot(int i1, Object c1, int i2, Object c2) {
        Object[] arr = new Object[(i1 > i2 ? i1 : i2) + 1];
        arr[i1] = c1;
        arr[i2] = c2;
        return arr;
    }

    private static Object insert(Object map, long key, Object value) {
        if (map == null) {
            return new SubstLeaf(key, value);
        }
        if (map instanceof SubstLeaf leaf) {
            if (leaf.key == key) {
                return new SubstLeaf(key, value);
            }
            int i1 = (int) (leaf.key & 15L);
            int i2 = (int) (key & 15L);
            if (i1 != i2) {
                return makeTwoSlot(i1, leaf, i2, new SubstLeaf(key, value));
            }
            return insertDeep(map, key, value, 0);
        }
        Object[] b0 = (Object[]) map;
        int i0 = (int) (key & 15L);
        Object c0 = i0 < b0.length ? b0[i0] : null;
        if (c0 == null) {
            return putSlot(b0, i0, new SubstLeaf(key, value));
        }
        if (c0 instanceof SubstLeaf leaf0) {
            if (leaf0.key == key) {
                return putSlot(b0, i0, new SubstLeaf(key, value));
            }
            int j1 = (int) ((leaf0.key >>> 4) & 15L);
            int j2 = (int) ((key >>> 4) & 15L);
            if (j1 != j2) {
                return putSlot(b0, i0, makeTwoSlot(j1, leaf0, j2, new SubstLeaf(key, value)));
            }
            return insertDeep(map, key, value, 0);
        }
        // Depth 2 inline (handles up to 4,096 variables without crossing @TruffleBoundary).
        Object[] b1 = (Object[]) c0;
        int i1 = (int) ((key >>> 4) & 15L);
        Object c1 = i1 < b1.length ? b1[i1] : null;
        if (c1 == null) {
            return putSlot(b0, i0, putSlot(b1, i1, new SubstLeaf(key, value)));
        }
        if (c1 instanceof SubstLeaf leaf1) {
            if (leaf1.key == key) {
                return putSlot(b0, i0, putSlot(b1, i1, new SubstLeaf(key, value)));
            }
            int j1 = (int) ((leaf1.key >>> 8) & 15L);
            int j2 = (int) ((key >>> 8) & 15L);
            if (j1 != j2) {
                return putSlot(b0, i0, putSlot(b1, i1, makeTwoSlot(j1, leaf1, j2, new SubstLeaf(key, value))));
            }
        }
        return insertDeep(map, key, value, 0);
    }

    @TruffleBoundary
    private static Object insertDeep(Object map, long key, Object value, int shift) {
        if (map == null) {
            return new SubstLeaf(key, value);
        }
        if (map instanceof SubstLeaf leaf) {
            if (leaf.key == key) {
                return new SubstLeaf(key, value);
            }
            return splitLeaves(leaf, new SubstLeaf(key, value), shift);
        }
        Object[] branch = (Object[]) map;
        int idx = (int) ((key >>> shift) & 15L);
        Object child = idx < branch.length ? branch[idx] : null;
        return putSlot(branch, idx, insertDeep(child, key, value, shift + 4));
    }

    private static Object splitLeaves(SubstLeaf existing, SubstLeaf inserted, int shift) {
        int i1 = (int) ((existing.key >>> shift) & 15L);
        int i2 = (int) ((inserted.key >>> shift) & 15L);
        if (i1 != i2) {
            return makeTwoSlot(i1, existing, i2, inserted);
        }
        Object[] arr = new Object[i1 + 1];
        arr[i1] = splitLeaves(existing, inserted, shift + 4);
        return arr;
    }

    private record Binding(LogicVar variable, Object value) {
    }

    /**
     * A conjunction of bindings that must never all hold, indexed by a 64-bit Bloom mask and exact
     * watched variable IDs. Single-binding clauses store {@code (var, val, id1, id2)} directly with
     * zero {@code List} or {@code long[]} allocation.
     */
    private static final class Disequality {
        final LogicVar var;
        final Object val;
        final long id1;
        final long id2;
        final List<Binding> multiBindings;
        final long[] multiWatched;
        final long watchMask;
        final Disequality next;

        Disequality(LogicVar var, Object val, long id1, long id2, long watchMask, Disequality next) {
            this.var = var;
            this.val = val;
            this.id1 = id1;
            this.id2 = id2;
            this.multiBindings = null;
            this.multiWatched = null;
            this.watchMask = watchMask;
            this.next = next;
        }

        Disequality(List<Binding> bindings, long[] watched, long watchMask, Disequality next) {
            this.var = null;
            this.val = null;
            this.id1 = -1L;
            this.id2 = -1L;
            this.multiBindings = bindings;
            this.multiWatched = watched;
            this.watchMask = watchMask;
            this.next = next;
        }

        Disequality withNext(Disequality newNext) {
            if (newNext == this.next) {
                return this;
            }
            if (multiBindings == null) {
                return new Disequality(var, val, id1, id2, watchMask, newNext);
            }
            return new Disequality(multiBindings, multiWatched, watchMask, newNext);
        }

        boolean watchesId(long id) {
            if (multiBindings == null) {
                return id1 == id || id2 == id;
            }
            for (long w : multiWatched) {
                if (w == id) {
                    return true;
                }
            }
            return false;
        }

        boolean watchesAny(Set<Long> ids) {
            if (multiBindings == null) {
                return ids.contains(id1) || (id2 >= 0 && ids.contains(id2));
            }
            for (long w : multiWatched) {
                if (ids.contains(w)) {
                    return true;
                }
            }
            return false;
        }
    }

    /**
     * A suspended Scheme goal waiting until any watched variable becomes bound. The Java runtime
     * treats {@code goal} as an opaque object and never invokes it; Scheme pops woken goals via
     * {@code %mk-pop-woken} and runs them in miniKanren's search stream.
     */
    private record Suspension(long[] watchedVarIds, long watchMask, Object goal, Suspension next) {
    }

    private record KanrenState(
                    Object bindings,
                    long scope,
                    Disequality disequalities,
                    long disequalityMask,
                    Suspension suspensions,
                    long suspensionMask,
                    Object woken,
                    SSymbol setTag) implements TruffleObject {
    }

    private static SSymbol setTag(SchemeContext context) {
        SSymbol tag = context.mkSetSymbol;
        if (tag == null) {
            tag = internSetTag(context);
        }
        return tag;
    }

    @TruffleBoundary
    private static SSymbol internSetTag(SchemeContext context) {
        SSymbol tag = context.symbols.intern("set");
        context.mkSetSymbol = tag;
        return tag;
    }

    @TruffleBoundary
    private static long refillVarBlock(SchemeContext context) {
        long base = NEXT_ID.getAndAdd(VAR_BLOCK_SIZE);
        context.mkVarLimit = base + VAR_BLOCK_SIZE;
        return base;
    }

    private static LogicVar newVariable(SchemeContext context, long scope) {
        long id = context.mkNextVarId;
        if (id >= context.mkVarLimit) {
            id = refillVarBlock(context);
        }
        context.mkNextVarId = id + 1;
        return new LogicVar(id, scope);
    }

    private static long scopeOf(Object state) {
        if (state instanceof KanrenState ks) {
            return ks.scope;
        }
        if (state == SConstant.EMPTY_LIST) {
            return 0L;
        }
        alistToBindings(state, "%mk-var", 1);
        return 0L;
    }

    private static KanrenState newScope(Object state, SchemeContext context) {
        long nextScope = ++context.mkNextScopeId;
        if (state instanceof KanrenState ks) {
            return new KanrenState(ks.bindings, nextScope, ks.disequalities, ks.disequalityMask, ks.suspensions, ks.suspensionMask, ks.woken, ks.setTag);
        }
        if (state == SConstant.EMPTY_LIST) {
            return new KanrenState(null, nextScope, null, 0L, null, 0L, SConstant.EMPTY_LIST, null);
        }
        Object subst = alistToBindings(state, "%mk-scope", 1);
        return new KanrenState(subst, nextScope, null, 0L, null, 0L, SConstant.EMPTY_LIST, null);
    }

    static boolean isVar(Object value) {
        return value instanceof LogicVar;
    }

    /** Atoms cannot contain logic variables, cycles, records, or set vectors. */
    private static boolean isAtom(Object value) {
        return value instanceof Long || value instanceof SSymbol || value instanceof Boolean || value instanceof SConstant || value instanceof String;
    }

    private static boolean atomsEqual(Object a, Object b) {
        if (a == b) {
            return true;
        }
        if (a instanceof Long la && b instanceof Long lb) {
            return la.longValue() == lb.longValue();
        }
        if (a instanceof Boolean ba && b instanceof Boolean bb) {
            return ba.booleanValue() == bb.booleanValue();
        }
        if (a instanceof String sa && b instanceof String sb) {
            return sa.equals(sb);
        }
        return false;
    }

    private static long maskOf(long varId) {
        return 1L << (varId & 63);
    }

    private static long maskOfArray(long[] varIds) {
        long mask = 0L;
        for (long id : varIds) {
            mask |= maskOf(id);
        }
        return mask;
    }

    private static boolean isSetVector(Object value, SSymbol setTag) {
        return value instanceof SVector v && v.length >= 1 && v.get(0) == setTag;
    }

    @TruffleBoundary
    private static SchemeError badSubstitution(String who, int position, Object subst) {
        return SchemeError.argument(who, position, "substitution (a list of (variable . value) pairs)", subst);
    }

    /** Extracts the persistent substitution map from a state, empty list, or manual alist. */
    private static Object toBindings(Object state, String who, int position) {
        if (state instanceof KanrenState ks) {
            return ks.bindings;
        }
        if (state == SConstant.EMPTY_LIST) {
            return null;
        }
        return alistToBindings(state, who, position);
    }

    @TruffleBoundary
    private static Object alistToBindings(Object state, String who, int position) {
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
        Object root = null;
        for (int i = entries.size() - 1; i >= 0; i--) {
            SPair entry = entries.get(i);
            if (entry.car instanceof LogicVar v) {
                root = insert(root, v.id, entry.cdr);
            }
        }
        return root;
    }

    /** Walks {@code value} through in-place scoped bindings and {@code bindings}. */
    private static Object walkBindings(Object value, Object bindings) {
        Object current = value;
        while (current instanceof LogicVar v) {
            Object next = v.val;
            if (next == null) {
                if (bindings == null) {
                    return current;
                }
                next = findValue(bindings, v.id);
                if (next == null) {
                    return current;
                }
            }
            current = next;
        }
        return current;
    }

    private static Object walkState(Object value, Object state, String who, int position) {
        return walkBindings(value, toBindings(state, who, position));
    }

    /** Fast occurs check: skips allocations for atoms and shallow pairs. */
    private static boolean occurs(long targetId, Object term, Object bindings) {
        if (isAtom(term)) {
            return false;
        }
        if (term instanceof LogicVar v) {
            return v.id == targetId;
        }
        if (term instanceof SPair p) {
            Object car = walkBindings(p.car, bindings);
            Object cdr = walkBindings(p.cdr, bindings);
            if (car instanceof LogicVar vc && vc.id == targetId) {
                return true;
            }
            if (cdr instanceof LogicVar vd && vd.id == targetId) {
                return true;
            }
            boolean carLeaf = isAtom(car) || car instanceof LogicVar;
            boolean cdrLeaf = isAtom(cdr) || cdr instanceof LogicVar;
            if (carLeaf && cdrLeaf) {
                return false;
            }
            if (carLeaf && cdr instanceof SPair p2) {
                Object c2 = walkBindings(p2.car, bindings);
                Object d2 = walkBindings(p2.cdr, bindings);
                if (c2 instanceof LogicVar vc2 && vc2.id == targetId) {
                    return true;
                }
                if (d2 instanceof LogicVar vd2 && vd2.id == targetId) {
                    return true;
                }
                if ((isAtom(c2) || c2 instanceof LogicVar) && (isAtom(d2) || d2 instanceof LogicVar)) {
                    return false;
                }
            }
        }
        return occursSlow(targetId, term, bindings);
    }

    @TruffleBoundary
    private static boolean occursSlow(long targetId, Object term, Object bindings) {
        Object[] stack = new Object[16];
        int sp = 0;
        stack[sp++] = term;
        IdentityHashMap<Object, Boolean> seen = null;
        int steps = 0;
        while (sp > 0) {
            Object value = walkBindings(stack[--sp], bindings);
            if (value instanceof LogicVar v) {
                if (v.id == targetId) {
                    return true;
                }
            } else if (value instanceof SPair p) {
                if (++steps > 32) {
                    if (seen == null) {
                        seen = new IdentityHashMap<>();
                    }
                    if (seen.put(value, Boolean.TRUE) != null) {
                        continue;
                    }
                }
                if (sp + 2 > stack.length) {
                    stack = Arrays.copyOf(stack, stack.length * 2);
                }
                stack[sp++] = p.cdr;
                stack[sp++] = p.car;
            } else if (value instanceof SVector v) {
                if (++steps > 32) {
                    if (seen == null) {
                        seen = new IdentityHashMap<>();
                    }
                    if (seen.put(value, Boolean.TRUE) != null) {
                        continue;
                    }
                }
                if (sp + v.length > stack.length) {
                    stack = Arrays.copyOf(stack, Math.max(stack.length * 2, sp + v.length));
                }
                for (int i = v.length - 1; i >= 0; i--) {
                    stack[sp++] = v.get(i);
                }
            } else if (value instanceof SRecord record) {
                if (++steps > 32) {
                    if (seen == null) {
                        seen = new IdentityHashMap<>();
                    }
                    if (seen.put(value, Boolean.TRUE) != null) {
                        continue;
                    }
                }
                int len = record.type.fieldNames.length;
                if (sp + len > stack.length) {
                    stack = Arrays.copyOf(stack, Math.max(stack.length * 2, sp + len));
                }
                for (int i = len - 1; i >= 0; i--) {
                    stack[sp++] = record.get(i);
                }
            }
        }
        return false;
    }

    /**
     * PE-friendly fast unification path: handles identical terms, atomic comparisons, single
     * variable bindings (using scoped {@code set-var-val!} when possible), and pair-spine
     * unifications without crossing a {@code @TruffleBoundary} or allocating worklists.
     */
    private static Object unifyFast(Object u, Object v, Object state, SchemeContext context) {
        if (u == v && (state instanceof KanrenState || state == SConstant.EMPTY_LIST)) {
            return state;
        }
        KanrenState ks = state instanceof KanrenState k ? k : null;
        Object subst = ks != null ? ks.bindings : (state == SConstant.EMPTY_LIST ? null : alistToBindings(state, "%mk-unify", 3));
        long stateScope = ks != null ? ks.scope : 0L;
        long watchMask = ks != null ? (ks.disequalityMask | ks.suspensionMask) : 0L;
        Object x = walkBindings(u, subst);
        Object y = walkBindings(v, subst);
        if (x == y) {
            return state;
        }
        if (isAtom(x) && isAtom(y)) {
            return atomsEqual(x, y) ? state : Boolean.FALSE;
        }
        if (x instanceof LogicVar vx) {
            if (y instanceof LogicVar vy) {
                return vx.id > vy.id
                                ? bindSingleVar(vx, vy, subst, ks, stateScope, watchMask)
                                : bindSingleVar(vy, vx, subst, ks, stateScope, watchMask);
            }
            if (isAtom(y) || !occurs(vx.id, y, subst)) {
                return bindSingleVar(vx, y, subst, ks, stateScope, watchMask);
            }
            return Boolean.FALSE;
        }
        if (y instanceof LogicVar vy) {
            if (isAtom(x) || !occurs(vy.id, x, subst)) {
                return bindSingleVar(vy, x, subst, ks, stateScope, watchMask);
            }
            return Boolean.FALSE;
        }
        if (x instanceof SPair px && y instanceof SPair py) {
            return unifyPairFast(px, py, subst, state, ks, stateScope, watchMask, context);
        }
        return unifySlow(x, y, subst, state, context);
    }

    private static Object bindSingleVar(LogicVar v, Object val, Object subst, KanrenState ks, long stateScope, long watchMask) {
        long bit = maskOf(v.id);
        if ((watchMask & bit) == 0L) {
            if (v.scope != 0L && v.scope == stateScope) {
                v.val = val;
                return ks;
            }
            Object extended = insert(subst, v.id, val);
            if (ks == null) {
                return new KanrenState(extended, 0L, null, 0L, null, 0L, SConstant.EMPTY_LIST, null);
            }
            return new KanrenState(extended, ks.scope, ks.disequalities, ks.disequalityMask, ks.suspensions, ks.suspensionMask, ks.woken, ks.setTag);
        }
        Object extended = insert(subst, v.id, val);
        return finishStateUpdateSingle(extended, v.id, bit, ks);
    }

    private static void rollback(LogicVar m0, LogicVar m1, LogicVar m2, LogicVar m3) {
        if (m0 != null) {
            m0.val = null;
        }
        if (m1 != null) {
            m1.val = null;
        }
        if (m2 != null) {
            m2.val = null;
        }
        if (m3 != null) {
            m3.val = null;
        }
    }

    private static Object finishPairFast(Object s, Object origSubst, Object state, KanrenState ks) {
        if (s == origSubst) {
            return state;
        }
        if (ks == null) {
            return new KanrenState(s, 0L, null, 0L, null, 0L, SConstant.EMPTY_LIST, null);
        }
        return new KanrenState(s, ks.scope, ks.disequalities, ks.disequalityMask, ks.suspensions, ks.suspensionMask, ks.woken, ks.setTag);
    }

    /**
     * Unifies a pair spine (including 1-level nested pairs in {@code car}, e.g. alist entries
     * {@code ((y . v) . rest)}) directly without allocating worklists or crossing a boundary.
     * Mutated in-scope variables are rolled back cleanly on failure or fallback to
     * {@link #unifySlow}.
     */
    private static Object unifyPairFast(
                    SPair px, SPair py, Object origSubst, Object state, KanrenState ks, long stateScope, long watchMask, SchemeContext context) {
        Object s = origSubst;
        LogicVar m0 = null;
        LogicVar m1 = null;
        LogicVar m2 = null;
        LogicVar m3 = null;
        int mCount = 0;
        Object curX = px;
        Object curY = py;
        for (int step = 0; step < 16; step++) {
            if (curX instanceof SPair a && curY instanceof SPair b) {
                Object ca = walkBindings(a.car, s);
                Object cb = walkBindings(b.car, s);
                if (ca != cb) {
                    if (isAtom(ca) && isAtom(cb)) {
                        if (!atomsEqual(ca, cb)) {
                            rollback(m0, m1, m2, m3);
                            return Boolean.FALSE;
                        }
                    } else if (ca instanceof LogicVar || cb instanceof LogicVar) {
                        LogicVar target;
                        Object val;
                        if (ca instanceof LogicVar va && cb instanceof LogicVar vb) {
                            if (va.id > vb.id) {
                                target = va;
                                val = vb;
                            } else {
                                target = vb;
                                val = va;
                            }
                        } else if (ca instanceof LogicVar va) {
                            if (!isAtom(cb) && occurs(va.id, cb, s)) {
                                rollback(m0, m1, m2, m3);
                                return Boolean.FALSE;
                            }
                            target = va;
                            val = cb;
                        } else {
                            LogicVar vb = (LogicVar) cb;
                            if (!isAtom(ca) && occurs(vb.id, ca, s)) {
                                rollback(m0, m1, m2, m3);
                                return Boolean.FALSE;
                            }
                            target = vb;
                            val = ca;
                        }
                        if ((watchMask & maskOf(target.id)) != 0L) {
                            rollback(m0, m1, m2, m3);
                            return unifySlow(px, py, origSubst, state, context);
                        }
                        if (target.scope != 0L && target.scope == stateScope && mCount < 4) {
                            target.val = val;
                            switch (mCount++) {
                                case 0 -> m0 = target;
                                case 1 -> m1 = target;
                                case 2 -> m2 = target;
                                default -> m3 = target;
                            }
                        } else {
                            s = insert(s, target.id, val);
                        }
                    } else if (ca instanceof SPair paa && cb instanceof SPair pab) {
                        // 1-level nested pair in car (common in lookupo / alist patterns).
                        for (int part = 0; part < 2; part++) {
                            Object pa = walkBindings(part == 0 ? paa.car : paa.cdr, s);
                            Object pb = walkBindings(part == 0 ? pab.car : pab.cdr, s);
                            if (pa == pb) {
                                continue;
                            }
                            if (isAtom(pa) && isAtom(pb)) {
                                if (!atomsEqual(pa, pb)) {
                                    rollback(m0, m1, m2, m3);
                                    return Boolean.FALSE;
                                }
                            } else if (pa instanceof LogicVar || pb instanceof LogicVar) {
                                LogicVar target;
                                Object val;
                                if (pa instanceof LogicVar va && pb instanceof LogicVar vb) {
                                    if (va.id > vb.id) {
                                        target = va;
                                        val = vb;
                                    } else {
                                        target = vb;
                                        val = va;
                                    }
                                } else if (pa instanceof LogicVar va) {
                                    if (!isAtom(pb) && occurs(va.id, pb, s)) {
                                        rollback(m0, m1, m2, m3);
                                        return Boolean.FALSE;
                                    }
                                    target = va;
                                    val = pb;
                                } else {
                                    LogicVar vb = (LogicVar) pb;
                                    if (!isAtom(pa) && occurs(vb.id, pa, s)) {
                                        rollback(m0, m1, m2, m3);
                                        return Boolean.FALSE;
                                    }
                                    target = vb;
                                    val = pa;
                                }
                                if ((watchMask & maskOf(target.id)) != 0L) {
                                    rollback(m0, m1, m2, m3);
                                    return unifySlow(px, py, origSubst, state, context);
                                }
                                if (target.scope != 0L && target.scope == stateScope && mCount < 4) {
                                    target.val = val;
                                    switch (mCount++) {
                                        case 0 -> m0 = target;
                                        case 1 -> m1 = target;
                                        case 2 -> m2 = target;
                                        default -> m3 = target;
                                    }
                                } else {
                                    s = insert(s, target.id, val);
                                }
                            } else {
                                rollback(m0, m1, m2, m3);
                                return unifySlow(px, py, origSubst, state, context);
                            }
                        }
                    } else {
                        rollback(m0, m1, m2, m3);
                        return unifySlow(px, py, origSubst, state, context);
                    }
                }
                curX = walkBindings(a.cdr, s);
                curY = walkBindings(b.cdr, s);
                if (curX == curY) {
                    return finishPairFast(s, origSubst, state, ks);
                }
                continue;
            }
            if (isAtom(curX) && isAtom(curY)) {
                if (!atomsEqual(curX, curY)) {
                    rollback(m0, m1, m2, m3);
                    return Boolean.FALSE;
                }
                return finishPairFast(s, origSubst, state, ks);
            }
            if (curX instanceof LogicVar || curY instanceof LogicVar) {
                LogicVar target;
                Object val;
                if (curX instanceof LogicVar va && curY instanceof LogicVar vb) {
                    if (va.id > vb.id) {
                        target = va;
                        val = vb;
                    } else {
                        target = vb;
                        val = va;
                    }
                } else if (curX instanceof LogicVar va) {
                    if (!isAtom(curY) && occurs(va.id, curY, s)) {
                        rollback(m0, m1, m2, m3);
                        return Boolean.FALSE;
                    }
                    target = va;
                    val = curY;
                } else {
                    LogicVar vb = (LogicVar) curY;
                    if (!isAtom(curX) && occurs(vb.id, curX, s)) {
                        rollback(m0, m1, m2, m3);
                        return Boolean.FALSE;
                    }
                    target = vb;
                    val = curX;
                }
                if ((watchMask & maskOf(target.id)) != 0L) {
                    rollback(m0, m1, m2, m3);
                    return unifySlow(px, py, origSubst, state, context);
                }
                if (target.scope != 0L && target.scope == stateScope && mCount < 4) {
                    target.val = val;
                } else {
                    s = insert(s, target.id, val);
                }
                return finishPairFast(s, origSubst, state, ks);
            }
            rollback(m0, m1, m2, m3);
            return unifySlow(px, py, origSubst, state, context);
        }
        rollback(m0, m1, m2, m3);
        return unifySlow(px, py, origSubst, state, context);
    }

    /**
     * PE-friendly single-variable constraint verification: handles single-binding atomic/var
     * disequalities without crossing a {@code @TruffleBoundary} when no suspensions or complex
     * tree clauses are triggered.
     */
    private static Object finishStateUpdateSingle(Object extended, long boundId, long boundBit, KanrenState ks) {
        if ((ks.suspensionMask & boundBit) == 0L && ks.disequalities != null && (ks.disequalityMask & boundBit) != 0L) {
            // Fast pass: check if all touched clauses are single-binding atomic/var clauses.
            boolean anyTouched = false;
            boolean needSlow = false;
            int count = 0;
            for (Disequality c = ks.disequalities; c != null; c = c.next) {
                count++;
                if ((c.watchMask & boundBit) == 0L || !c.watchesId(boundId)) {
                    continue;
                }
                anyTouched = true;
                if (c.multiBindings != null) {
                    needSlow = true;
                    break;
                }
                Object wx = walkBindings(c.var, extended);
                Object wy = walkBindings(c.val, extended);
                if (wx == wy) {
                    return Boolean.FALSE;
                }
                if (isAtom(wx) && isAtom(wy)) {
                    if (atomsEqual(wx, wy)) {
                        return Boolean.FALSE;
                    }
                    continue;
                }
                boolean xOk = wx instanceof LogicVar || isAtom(wx);
                boolean yOk = wy instanceof LogicVar || isAtom(wy);
                if (!xOk || !yOk) {
                    needSlow = true;
                    break;
                }
            }
            if (!anyTouched) {
                return new KanrenState(extended, ks.scope, ks.disequalities, ks.disequalityMask, ks.suspensions, ks.suspensionMask, ks.woken, ks.setTag);
            }
            if (!needSlow && count <= 16) {
                Disequality[] kept = new Disequality[count];
                int n = 0;
                for (Disequality c = ks.disequalities; c != null; c = c.next) {
                    if ((c.watchMask & boundBit) == 0L || !c.watchesId(boundId)) {
                        kept[n++] = c;
                        continue;
                    }
                    Object wx = walkBindings(c.var, extended);
                    Object wy = walkBindings(c.val, extended);
                    if (isAtom(wx) && isAtom(wy)) {
                        // Already verified non-equal in pass 1; satisfied, drop clause.
                        continue;
                    }
                    if (wx instanceof LogicVar vx && isAtom(wy)) {
                        kept[n++] = new Disequality(vx, wy, vx.id, -1L, maskOf(vx.id), null);
                    } else if (isAtom(wx) && wy instanceof LogicVar vy) {
                        kept[n++] = new Disequality(vy, wx, vy.id, -1L, maskOf(vy.id), null);
                    } else {
                        LogicVar vx = (LogicVar) wx;
                        LogicVar vy = (LogicVar) wy;
                        kept[n++] = new Disequality(vx, vy, vx.id, vy.id, maskOf(vx.id) | maskOf(vy.id), null);
                    }
                }
                Disequality remaining = null;
                long mask = 0L;
                for (int i = n - 1; i >= 0; i--) {
                    Disequality c = kept[i];
                    remaining = c.withNext(remaining);
                    mask |= c.watchMask;
                }
                return new KanrenState(extended, ks.scope, remaining, mask, ks.suspensions, ks.suspensionMask, ks.woken, ks.setTag);
            }
        }
        return finishStateUpdateSingleSlow(extended, boundId, boundBit, ks);
    }

    @TruffleBoundary
    private static Object finishStateUpdateSingleSlow(Object extended, long boundId, long boundBit, KanrenState ks) {
        Disequality remainingDisequalities = ks.disequalities;
        long remainingDiseqMask = ks.disequalityMask;
        if (ks.disequalities != null && (ks.disequalityMask & boundBit) != 0L) {
            DisequalityResult verified = verifyDisequalitiesSingle(ks.disequalities, extended, ks.setTag, boundId, boundBit);
            if (!verified.valid) {
                return Boolean.FALSE;
            }
            remainingDisequalities = verified.remaining;
            remainingDiseqMask = verified.mask;
        }
        Suspension remainingSuspensions = ks.suspensions;
        long remainingSuspMask = ks.suspensionMask;
        Object woken = ks.woken;
        if (ks.suspensions != null && (ks.suspensionMask & boundBit) != 0L) {
            SuspensionResult wokenResult = wakeSuspensionsSingle(ks.suspensions, boundId, boundBit, woken);
            remainingSuspensions = wokenResult.remaining;
            remainingSuspMask = wokenResult.mask;
            woken = wokenResult.woken;
        }
        return new KanrenState(extended, ks.scope, remainingDisequalities, remainingDiseqMask, remainingSuspensions, remainingSuspMask, woken, ks.setTag);
    }

    private record UnifyOutcome(Object bindings, List<Binding> delta) {
    }

    @TruffleBoundary
    private static Object unifySlow(Object x, Object y, Object subst, Object state, SchemeContext context) {
        SSymbol setTag = setTag(context);
        boolean xSet = isSetVector(x, setTag);
        boolean ySet = isSetVector(y, setTag);
        if (xSet || ySet) {
            if (xSet && ySet) {
                return setsEqual(deepWalkBindings(x, subst), deepWalkBindings(y, subst), setTag) ? state : Boolean.FALSE;
            }
            return Boolean.FALSE;
        }
        Object[] stack = new Object[16];
        int sp = 0;
        stack[sp++] = y;
        stack[sp++] = x;
        UnifyOutcome outcome = unifyPairs(stack, sp, subst);
        if (outcome == null) {
            return Boolean.FALSE;
        }
        if (outcome.delta.isEmpty()) {
            return state;
        }
        Object extended = outcome.bindings;
        if (!(state instanceof KanrenState ks)) {
            return new KanrenState(extended, 0L, null, 0L, null, 0L, SConstant.EMPTY_LIST, null);
        }
        long boundMask = 0L;
        for (Binding binding : outcome.delta) {
            boundMask |= maskOf(binding.variable.id);
        }
        if ((ks.disequalityMask & boundMask) == 0L && (ks.suspensionMask & boundMask) == 0L) {
            return new KanrenState(extended, ks.scope, ks.disequalities, ks.disequalityMask, ks.suspensions, ks.suspensionMask, ks.woken, ks.setTag);
        }
        Set<Long> boundVarIds = new HashSet<>(outcome.delta.size() * 2);
        for (Binding binding : outcome.delta) {
            boundVarIds.add(binding.variable.id);
        }
        Disequality remainingDisequalities = ks.disequalities;
        long remainingDiseqMask = ks.disequalityMask;
        if (ks.disequalities != null && (ks.disequalityMask & boundMask) != 0L) {
            DisequalityResult verified = verifyDisequalities(ks.disequalities, extended, ks.setTag, boundVarIds, boundMask);
            if (!verified.valid) {
                return Boolean.FALSE;
            }
            remainingDisequalities = verified.remaining;
            remainingDiseqMask = verified.mask;
        }
        Suspension remainingSuspensions = ks.suspensions;
        long remainingSuspMask = ks.suspensionMask;
        Object woken = ks.woken;
        if (ks.suspensions != null && (ks.suspensionMask & boundMask) != 0L) {
            SuspensionResult wokenResult = wakeSuspensions(ks.suspensions, boundVarIds, boundMask, woken);
            remainingSuspensions = wokenResult.remaining;
            remainingSuspMask = wokenResult.mask;
            woken = wokenResult.woken;
        }
        return new KanrenState(extended, ks.scope, remainingDisequalities, remainingDiseqMask, remainingSuspensions, remainingSuspMask, woken, ks.setTag);
    }

    /** Tentatively unifies the worklist's equations, without mutating {@code LogicVar.val}. */
    private static UnifyOutcome unifyPairs(Object[] initialStack, int initialSp, Object initial) {
        Object[] stack = initialStack;
        int sp = initialSp;
        Object s = initial;
        ArrayList<Binding> delta = null;
        IdentityHashMap<Object, IdentityHashMap<Object, Boolean>> seen = null;
        int steps = 0;
        while (sp > 0) {
            Object a = stack[--sp];
            Object b = stack[--sp];
            Object x = walkBindings(a, s);
            Object y = walkBindings(b, s);
            if (x == y) {
                continue;
            }
            if (isAtom(x) && isAtom(y)) {
                if (!atomsEqual(x, y)) {
                    return null;
                }
                continue;
            }
            if (x instanceof LogicVar vx) {
                if (y instanceof LogicVar vy && vx.id == vy.id) {
                    continue;
                }
                if (occurs(vx.id, y, s)) {
                    return null;
                }
                s = insert(s, vx.id, y);
                if (delta == null) {
                    delta = new ArrayList<>(4);
                }
                delta.add(new Binding(vx, y));
            } else if (y instanceof LogicVar vy) {
                if (occurs(vy.id, x, s)) {
                    return null;
                }
                s = insert(s, vy.id, x);
                if (delta == null) {
                    delta = new ArrayList<>(4);
                }
                delta.add(new Binding(vy, x));
            } else if (x instanceof SPair px && y instanceof SPair py) {
                if (++steps > 32) {
                    if (seen == null) {
                        seen = new IdentityHashMap<>();
                    }
                    if (alreadyCompared(x, y, seen)) {
                        continue;
                    }
                }
                if (sp + 4 > stack.length) {
                    stack = Arrays.copyOf(stack, stack.length * 2);
                }
                stack[sp++] = py.cdr;
                stack[sp++] = px.cdr;
                stack[sp++] = py.car;
                stack[sp++] = px.car;
            } else if (x instanceof SVector vx && y instanceof SVector vy) {
                if (vx.length != vy.length) {
                    return null;
                }
                if (++steps > 32) {
                    if (seen == null) {
                        seen = new IdentityHashMap<>();
                    }
                    if (alreadyCompared(x, y, seen)) {
                        continue;
                    }
                }
                if (sp + vx.length * 2 > stack.length) {
                    stack = Arrays.copyOf(stack, Math.max(stack.length * 2, sp + vx.length * 2));
                }
                for (int i = vx.length - 1; i >= 0; i--) {
                    stack[sp++] = vy.get(i);
                    stack[sp++] = vx.get(i);
                }
            } else if (x instanceof SRecord rx && y instanceof SRecord ry) {
                if (rx.type != ry.type) {
                    return null;
                }
                if (++steps > 32) {
                    if (seen == null) {
                        seen = new IdentityHashMap<>();
                    }
                    if (alreadyCompared(x, y, seen)) {
                        continue;
                    }
                }
                int len = rx.type.fieldNames.length;
                if (sp + len * 2 > stack.length) {
                    stack = Arrays.copyOf(stack, Math.max(stack.length * 2, sp + len * 2));
                }
                for (int i = len - 1; i >= 0; i--) {
                    stack[sp++] = ry.get(i);
                    stack[sp++] = rx.get(i);
                }
            } else if (x instanceof SRecord || y instanceof SRecord) {
                return null;
            } else if (!ControlPrimitives.Equal.equal(x, y)) {
                return null;
            }
        }
        return new UnifyOutcome(s, delta == null ? List.of() : List.copyOf(delta));
    }

    private static UnifyOutcome unifyTerms(Object u, Object v, Object bindings) {
        Object[] stack = new Object[16];
        stack[0] = v;
        stack[1] = u;
        return unifyPairs(stack, 2, bindings);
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

    private static long[] watchedVariablesForBindings(List<Binding> bindings, Object subst) {
        if (bindings.size() == 1) {
            Binding b = bindings.get(0);
            Object v = walkBindings(b.variable, subst);
            Object val = walkBindings(b.value, subst);
            if (v instanceof LogicVar lv) {
                if (isAtom(val)) {
                    return new long[]{lv.id};
                }
                if (val instanceof LogicVar rv) {
                    return lv.id == rv.id ? new long[]{lv.id} : new long[]{lv.id, rv.id};
                }
            }
        }
        Deque<Object> stack = new ArrayDeque<>();
        for (Binding binding : bindings) {
            stack.push(binding.variable);
            stack.push(binding.value);
        }
        return toVarIdArray(collectVariables(stack, subst));
    }

    private static boolean watchesId(long[] watchedVarIds, long id) {
        for (long w : watchedVarIds) {
            if (w == id) {
                return true;
            }
        }
        return false;
    }

    private static boolean watchesAny(long[] watchedVarIds, Set<Long> boundVarIds) {
        for (long id : watchedVarIds) {
            if (boundVarIds.contains(id)) {
                return true;
            }
        }
        return false;
    }

    private record DisequalityResult(boolean valid, Disequality remaining, long mask) {
    }

    private record SuspensionResult(Suspension remaining, long mask, Object woken) {
    }

    private static SuspensionResult wakeSuspensionsSingle(Suspension head, long boundId, long boundBit, Object wokenIn) {
        ArrayList<Suspension> kept = new ArrayList<>();
        ArrayList<Object> newlyWoken = new ArrayList<>();
        for (Suspension s = head; s != null; s = s.next) {
            if ((s.watchMask & boundBit) != 0L && watchesId(s.watchedVarIds, boundId)) {
                newlyWoken.add(s.goal);
            } else {
                kept.add(s);
            }
        }
        Suspension remaining = null;
        long mask = 0L;
        for (int i = kept.size() - 1; i >= 0; i--) {
            Suspension s = kept.get(i);
            remaining = new Suspension(s.watchedVarIds, s.watchMask, s.goal, remaining);
            mask |= s.watchMask;
        }
        Object woken = wokenIn;
        for (int i = newlyWoken.size() - 1; i >= 0; i--) {
            woken = new SPair(newlyWoken.get(i), woken);
        }
        return new SuspensionResult(remaining, mask, woken);
    }

    private static SuspensionResult wakeSuspensions(Suspension head, Set<Long> boundVarIds, long boundMask, Object wokenIn) {
        ArrayList<Suspension> kept = new ArrayList<>();
        ArrayList<Object> newlyWoken = new ArrayList<>();
        for (Suspension s = head; s != null; s = s.next) {
            if ((s.watchMask & boundMask) != 0L && watchesAny(s.watchedVarIds, boundVarIds)) {
                newlyWoken.add(s.goal);
            } else {
                kept.add(s);
            }
        }
        Suspension remaining = null;
        long mask = 0L;
        for (int i = kept.size() - 1; i >= 0; i--) {
            Suspension s = kept.get(i);
            remaining = new Suspension(s.watchedVarIds, s.watchMask, s.goal, remaining);
            mask |= s.watchMask;
        }
        Object woken = wokenIn;
        for (int i = newlyWoken.size() - 1; i >= 0; i--) {
            woken = new SPair(newlyWoken.get(i), woken);
        }
        return new SuspensionResult(remaining, mask, woken);
    }

    private static Disequality makeClauseFromDelta(List<Binding> delta, Object subst) {
        if (delta.size() == 1) {
            Binding b = delta.get(0);
            Object wx = walkBindings(b.variable, subst);
            Object wy = walkBindings(b.value, subst);
            if (wx instanceof LogicVar vx) {
                if (isAtom(wy)) {
                    return new Disequality(vx, wy, vx.id, -1L, maskOf(vx.id), null);
                }
                if (wy instanceof LogicVar vy) {
                    return new Disequality(vx, vy, vx.id, vy.id, maskOf(vx.id) | maskOf(vy.id), null);
                }
            }
        }
        long[] watched = watchedVariablesForBindings(delta, subst);
        return new Disequality(delta, watched, maskOfArray(watched), null);
    }

    private static DisequalityResult verifyDisequalitiesSingle(
                    Disequality head, Object subst, SSymbol setTag, long boundId, long boundBit) {
        ArrayList<Disequality> outstanding = new ArrayList<>();
        IdentityHashMap<Object, TreeVisit> visited = null;
        for (Disequality clause = head; clause != null; clause = clause.next) {
            if ((clause.watchMask & boundBit) == 0L || !clause.watchesId(boundId)) {
                outstanding.add(clause);
                continue;
            }
            if (clause.multiBindings == null) {
                Object wx = walkBindings(clause.var, subst);
                Object wy = walkBindings(clause.val, subst);
                if (wx == wy) {
                    return DISEQ_FAILED;
                }
                if (isAtom(wx) && isAtom(wy)) {
                    if (atomsEqual(wx, wy)) {
                        return DISEQ_FAILED;
                    }
                    continue;
                }
                if (wx instanceof LogicVar vx && isAtom(wy)) {
                    outstanding.add(new Disequality(vx, wy, vx.id, -1L, maskOf(vx.id), null));
                    continue;
                }
                if (isAtom(wx) && wy instanceof LogicVar vy) {
                    outstanding.add(new Disequality(vy, wx, vy.id, -1L, maskOf(vy.id), null));
                    continue;
                }
                if (wx instanceof LogicVar vx && wy instanceof LogicVar vy) {
                    outstanding.add(new Disequality(vx, vy, vx.id, vy.id, maskOf(vx.id) | maskOf(vy.id), null));
                    continue;
                }
                if (visited == null) {
                    visited = new IdentityHashMap<>();
                }
                requireTree(wx, subst, setTag, visited);
                requireTree(wy, subst, setTag, visited);
                UnifyOutcome trial = unifyTerms(wx, wy, subst);
                if (trial == null) {
                    continue;
                }
                if (trial.delta.isEmpty()) {
                    return DISEQ_FAILED;
                }
                outstanding.add(makeClauseFromDelta(trial.delta, subst));
                continue;
            }
            if (visited == null) {
                visited = new IdentityHashMap<>();
            }
            Object[] eqStack = new Object[Math.max(16, clause.multiBindings.size() * 2)];
            int sp = 0;
            for (Binding binding : clause.multiBindings.reversed()) {
                requireTree(binding.variable, subst, setTag, visited);
                requireTree(binding.value, subst, setTag, visited);
                eqStack[sp++] = binding.value;
                eqStack[sp++] = binding.variable;
            }
            UnifyOutcome trial = unifyPairs(eqStack, sp, subst);
            if (trial == null) {
                continue;
            }
            if (trial.delta.isEmpty()) {
                return DISEQ_FAILED;
            }
            outstanding.add(makeClauseFromDelta(trial.delta, subst));
        }
        Disequality remaining = null;
        long mask = 0L;
        for (int i = outstanding.size() - 1; i >= 0; i--) {
            Disequality clause = outstanding.get(i);
            remaining = clause.withNext(remaining);
            mask |= clause.watchMask;
        }
        return new DisequalityResult(true, remaining, mask);
    }

    private static DisequalityResult verifyDisequalities(
                    Disequality head, Object subst, SSymbol setTag, Set<Long> boundVarIds, long boundMask) {
        ArrayList<Disequality> outstanding = new ArrayList<>();
        IdentityHashMap<Object, TreeVisit> visited = null;
        for (Disequality clause = head; clause != null; clause = clause.next) {
            if ((clause.watchMask & boundMask) == 0L || !clause.watchesAny(boundVarIds)) {
                outstanding.add(clause);
                continue;
            }
            if (clause.multiBindings == null) {
                Object wx = walkBindings(clause.var, subst);
                Object wy = walkBindings(clause.val, subst);
                if (wx == wy) {
                    return DISEQ_FAILED;
                }
                if (isAtom(wx) && isAtom(wy)) {
                    if (atomsEqual(wx, wy)) {
                        return DISEQ_FAILED;
                    }
                    continue;
                }
                if (wx instanceof LogicVar vx && isAtom(wy)) {
                    outstanding.add(new Disequality(vx, wy, vx.id, -1L, maskOf(vx.id), null));
                    continue;
                }
                if (isAtom(wx) && wy instanceof LogicVar vy) {
                    outstanding.add(new Disequality(vy, wx, vy.id, -1L, maskOf(vy.id), null));
                    continue;
                }
                if (wx instanceof LogicVar vx && wy instanceof LogicVar vy) {
                    outstanding.add(new Disequality(vx, vy, vx.id, vy.id, maskOf(vx.id) | maskOf(vy.id), null));
                    continue;
                }
                if (visited == null) {
                    visited = new IdentityHashMap<>();
                }
                requireTree(wx, subst, setTag, visited);
                requireTree(wy, subst, setTag, visited);
                UnifyOutcome trial = unifyTerms(wx, wy, subst);
                if (trial == null) {
                    continue;
                }
                if (trial.delta.isEmpty()) {
                    return DISEQ_FAILED;
                }
                outstanding.add(makeClauseFromDelta(trial.delta, subst));
                continue;
            }
            if (visited == null) {
                visited = new IdentityHashMap<>();
            }
            Object[] eqStack = new Object[Math.max(16, clause.multiBindings.size() * 2)];
            int sp = 0;
            for (Binding binding : clause.multiBindings.reversed()) {
                requireTree(binding.variable, subst, setTag, visited);
                requireTree(binding.value, subst, setTag, visited);
                eqStack[sp++] = binding.value;
                eqStack[sp++] = binding.variable;
            }
            UnifyOutcome trial = unifyPairs(eqStack, sp, subst);
            if (trial == null) {
                continue;
            }
            if (trial.delta.isEmpty()) {
                return DISEQ_FAILED;
            }
            outstanding.add(makeClauseFromDelta(trial.delta, subst));
        }
        Disequality remaining = null;
        long mask = 0L;
        for (int i = outstanding.size() - 1; i >= 0; i--) {
            Disequality clause = outstanding.get(i);
            remaining = clause.withNext(remaining);
            mask |= clause.watchMask;
        }
        return new DisequalityResult(true, remaining, mask);
    }

    /** PE-friendly fast path for {@code =/=}; falls back to full tree verification for containers. */
    private static Object disequalFast(Object left, Object right, Object state, SchemeContext context) {
        Object subst = toBindings(state, "%mk-disequal", 3);
        Object x = walkBindings(left, subst);
        Object y = walkBindings(right, subst);
        if (x == y) {
            return Boolean.FALSE;
        }
        if (isAtom(x) && isAtom(y)) {
            return atomsEqual(x, y) ? Boolean.FALSE : state;
        }
        if (x instanceof LogicVar vx && isAtom(y)) {
            return addSingleDisequality(vx, y, vx.id, -1L, subst, state, context);
        }
        if (isAtom(x) && y instanceof LogicVar vy) {
            return addSingleDisequality(vy, x, vy.id, -1L, subst, state, context);
        }
        if (x instanceof LogicVar vx && y instanceof LogicVar vy) {
            return addSingleDisequality(vx, vy, vx.id, vy.id, subst, state, context);
        }
        return disequalSlow(x, y, subst, state, context);
    }

    private static Object addSingleDisequality(
                    LogicVar var, Object val, long id1, long id2, Object subst, Object state, SchemeContext context) {
        SSymbol setTag = setTag(context);
        long mask = id2 < 0 ? maskOf(id1) : (maskOf(id1) | maskOf(id2));
        if (state instanceof KanrenState ks) {
            Disequality clause = new Disequality(var, val, id1, id2, mask, ks.disequalities);
            return new KanrenState(subst, ks.scope, clause, ks.disequalityMask | mask, ks.suspensions, ks.suspensionMask, ks.woken, setTag);
        }
        Disequality clause = new Disequality(var, val, id1, id2, mask, null);
        return new KanrenState(subst, 0L, clause, mask, null, 0L, SConstant.EMPTY_LIST, setTag);
    }

    @TruffleBoundary
    private static Object disequalSlow(Object left, Object right, Object subst, Object state, SchemeContext context) {
        SSymbol setTag = setTag(context);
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
        Disequality clauseBase = makeClauseFromDelta(trial.delta, subst);
        if (state instanceof KanrenState ks) {
            Disequality clause = clauseBase.withNext(ks.disequalities);
            return new KanrenState(subst, ks.scope, clause, ks.disequalityMask | clause.watchMask, ks.suspensions, ks.suspensionMask, ks.woken, setTag);
        }
        return new KanrenState(subst, 0L, clauseBase, clauseBase.watchMask, null, 0L, SConstant.EMPTY_LIST, setTag);
    }

    @TruffleBoundary
    private static Object suspend(Object watchedTerms, Object goal, Object state) {
        Object subst = toBindings(state, "%mk-suspend", 3);
        Deque<Object> stack = new ArrayDeque<>();
        stack.push(watchedTerms);
        Set<Long> freeVars = collectVariables(stack, subst);
        if (freeVars.isEmpty()) {
            return Boolean.FALSE;
        }
        long[] watched = toVarIdArray(freeVars);
        long mask = maskOfArray(watched);
        if (state instanceof KanrenState ks) {
            return new KanrenState(subst, ks.scope, ks.disequalities, ks.disequalityMask, new Suspension(watched, mask, goal, ks.suspensions), ks.suspensionMask | mask, ks.woken, ks.setTag);
        }
        return new KanrenState(subst, 0L, null, 0L, new Suspension(watched, mask, goal, null), mask, SConstant.EMPTY_LIST, null);
    }

    /** PE-friendly fast path for checking woken suspended goals. */
    private static Object popWokenFast(Object state) {
        if (state instanceof KanrenState ks) {
            if (ks.woken == SConstant.EMPTY_LIST) {
                return Boolean.FALSE;
            }
            KanrenState clean = new KanrenState(ks.bindings, ks.scope, ks.disequalities, ks.disequalityMask, ks.suspensions, ks.suspensionMask, SConstant.EMPTY_LIST, ks.setTag);
            return new SPair(ks.woken, clean);
        }
        if (state == SConstant.EMPTY_LIST) {
            return Boolean.FALSE;
        }
        toBindings(state, "%mk-pop-woken", 1);
        return Boolean.FALSE;
    }

    /** Extensional equality for {@code #(set elements [tail])} vectors, preserving record identity. */
    private static boolean setsEqual(Object a, Object b, SSymbol setTag) {
        List<Object> elemsA = collectSetElements(a, setTag);
        List<Object> elemsB = collectSetElements(b, setTag);
        for (Object e : elemsA) {
            if (!listContainsSetElem(elemsB, e, setTag)) {
                return false;
            }
        }
        for (Object e : elemsB) {
            if (!listContainsSetElem(elemsA, e, setTag)) {
                return false;
            }
        }
        return true;
    }

    private static List<Object> collectSetElements(Object st, SSymbol setTag) {
        ArrayList<Object> out = new ArrayList<>();
        Object cur = st;
        while (cur instanceof SVector v && v.length >= 2 && v.get(0) == setTag) {
            Object elems = v.get(1);
            while (elems instanceof SPair p) {
                if (!listContainsSetElem(out, p.car, setTag)) {
                    out.add(p.car);
                }
                elems = p.cdr;
            }
            cur = v.length >= 3 ? v.get(2) : SConstant.EMPTY_LIST;
        }
        return out;
    }

    private static SVector canonicalizeSetVector(SVector v, SSymbol setTag) {
        List<Object> elems = collectSetElements(v, setTag);
        Object list = SConstant.EMPTY_LIST;
        for (int i = elems.size() - 1; i >= 0; i--) {
            list = new SPair(elems.get(i), list);
        }
        return new SVector(new Object[]{setTag, list}, false);
    }

    private static boolean listContainsSetElem(List<Object> list, Object item, SSymbol setTag) {
        for (Object existing : list) {
            if (setElementEqual(existing, item, setTag)) {
                return true;
            }
        }
        return false;
    }

    private static boolean setElementEqual(Object a, Object b, SSymbol setTag) {
        if (isSetVector(a, setTag) && isSetVector(b, setTag)) {
            return setsEqual(a, b, setTag);
        }
        return ControlPrimitives.Equal.equal(a, b);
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
            Object value = walkBindings(current, subst);
            if (value instanceof LogicVar || !isContainer(value)) {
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

    private static Set<Long> collectVariables(Deque<Object> stack, Object subst) {
        Set<Long> variables = new HashSet<>();
        Set<Object> visited = Collections.newSetFromMap(new IdentityHashMap<>());
        while (!stack.isEmpty()) {
            Object value = walkBindings(stack.pop(), subst);
            if (value instanceof LogicVar v) {
                variables.add(v.id);
            } else if (isContainer(value) && visited.add(value)) {
                pushChildren(value, stack);
            }
        }
        return variables;
    }

    private static Object disequalityResidualsFast(Object query, Object state) {
        if (state instanceof KanrenState ks) {
            if (ks.disequalities == null) {
                return SConstant.EMPTY_LIST;
            }
            return disequalityResidualsSlow(query, ks);
        }
        if (state == SConstant.EMPTY_LIST) {
            return SConstant.EMPTY_LIST;
        }
        toBindings(state, "%mk-disequality-residuals", 2);
        return SConstant.EMPTY_LIST;
    }

    @TruffleBoundary
    private static Object disequalityResidualsSlow(Object query, KanrenState ks) {
        Deque<Object> terms = new ArrayDeque<>();
        terms.push(query);
        Set<Long> visible = collectVariables(terms, ks.bindings);
        Object residuals = SConstant.EMPTY_LIST;
        for (Disequality clause = ks.disequalities; clause != null; clause = clause.next) {
            if (clause.multiBindings == null) {
                terms.push(clause.var);
                terms.push(clause.val);
                if (visible.containsAll(collectVariables(terms, ks.bindings))) {
                    Object equation = new SPair(clause.var, new SPair(clause.val, SConstant.EMPTY_LIST));
                    residuals = new SPair(new SPair(equation, SConstant.EMPTY_LIST), residuals);
                }
            } else {
                for (Binding binding : clause.multiBindings) {
                    terms.push(binding.variable);
                    terms.push(binding.value);
                }
                if (visible.containsAll(collectVariables(terms, ks.bindings))) {
                    Object bindings = SConstant.EMPTY_LIST;
                    for (Binding binding : clause.multiBindings.reversed()) {
                        Object equation = new SPair(binding.variable, new SPair(binding.value, SConstant.EMPTY_LIST));
                        bindings = new SPair(equation, bindings);
                    }
                    residuals = new SPair(bindings, residuals);
                }
            }
        }
        return residuals;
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

    private static Object deepWalkBindings(Object term, Object subst) {
        Object[] tasks = new Object[32];
        Object[] results = new Object[32];
        int tsp = 0;
        int rsp = 0;
        tasks[tsp++] = term;
        while (tsp > 0) {
            Object task = tasks[--tsp];
            if (task == BUILD_PAIR) {
                Object cdr = results[--rsp];
                Object car = results[--rsp];
                results[rsp++] = new SPair(car, cdr);
            } else if (task instanceof BuildVector build) {
                Object[] elements = new Object[build.length];
                for (int i = build.length - 1; i >= 0; i--) {
                    elements[i] = results[--rsp];
                }
                if (rsp >= results.length) {
                    results = Arrays.copyOf(results, results.length * 2);
                }
                results[rsp++] = new SVector(elements, false);
            } else {
                Object value = walkBindings(task, subst);
                if (value instanceof SPair p) {
                    if (tsp + 3 > tasks.length) {
                        tasks = Arrays.copyOf(tasks, tasks.length * 2);
                    }
                    tasks[tsp++] = BUILD_PAIR;
                    tasks[tsp++] = p.cdr;
                    tasks[tsp++] = p.car;
                } else if (value instanceof SVector v) {
                    if (tsp + 1 + v.length > tasks.length) {
                        tasks = Arrays.copyOf(tasks, Math.max(tasks.length * 2, tsp + 1 + v.length));
                    }
                    tasks[tsp++] = new BuildVector(v.length);
                    for (int i = v.length - 1; i >= 0; i--) {
                        tasks[tsp++] = v.get(i);
                    }
                } else {
                    if (rsp >= results.length) {
                        results = Arrays.copyOf(results, results.length * 2);
                    }
                    results[rsp++] = value;
                }
            }
        }
        return results[0];
    }

    /** Disequality for terms whose set-specific equality has already been excluded by Scheme. */
    @TruffleBoundary
    private static boolean groundNotEqual(Object left, Object right, Object state) {
        Object subst = toBindings(state, "%mk-ground-not-equal?", 3);
        return !ControlPrimitives.Equal.equal(deepWalkBindings(left, subst), deepWalkBindings(right, subst));
    }

    /** Reifies {@code term} under {@code state}: unbound variables become symbols _.0, _.1, ... */
    private static Object reifyFast(Object term, Object state, SchemeContext context) {
        Object subst = toBindings(state, "%mk-reify", 2);
        Object value = walkBindings(term, subst);
        if (isAtom(value)) {
            return value;
        }
        if (value instanceof SPair p) {
            Object flat = tryReifyFlatList(p, subst);
            if (flat != null) {
                return flat;
            }
        }
        return reifySlow(value, subst, context);
    }

    /**
     * Single-pass, O(1)-auxiliary-space reification for flat lists of atoms (or variables bound to
     * atoms): avoids worklist/result stacks and {@code HashMap} allocation completely.
     */
    @TruffleBoundary
    private static Object tryReifyFlatList(SPair head, Object subst) {
        Object cur = head;
        SPair outHead = null;
        SPair outTail = null;
        int steps = 0;
        while (cur instanceof SPair p) {
            if (++steps > 4096) {
                return null;
            }
            Object car = walkBindings(p.car, subst);
            if (!isAtom(car)) {
                return null;
            }
            SPair node = new SPair(car, SConstant.EMPTY_LIST);
            if (outHead == null) {
                outHead = node;
            } else {
                outTail.cdr = node;
            }
            outTail = node;
            cur = walkBindings(p.cdr, subst);
        }
        if (!isAtom(cur)) {
            return null;
        }
        outTail.cdr = cur;
        return outHead;
    }

    @TruffleBoundary
    private static Object reifySlow(Object term, Object subst, SchemeContext context) {
        SSymbol setTag = setTag(context);
        Map<Long, SSymbol> canonical = null;
        Object[] tasks = new Object[32];
        Object[] results = new Object[32];
        int tsp = 0;
        int rsp = 0;
        tasks[tsp++] = term;
        while (tsp > 0) {
            Object task = tasks[--tsp];
            if (task == BUILD_PAIR) {
                Object cdr = results[--rsp];
                Object car = results[--rsp];
                results[rsp++] = new SPair(car, cdr);
            } else if (task instanceof BuildVector build) {
                Object[] elements = new Object[build.length];
                for (int i = build.length - 1; i >= 0; i--) {
                    elements[i] = results[--rsp];
                }
                SVector vec = new SVector(elements, false);
                if (elements.length >= 1 && elements[0] == setTag) {
                    vec = canonicalizeSetVector(vec, setTag);
                }
                if (rsp >= results.length) {
                    results = Arrays.copyOf(results, results.length * 2);
                }
                results[rsp++] = vec;
            } else if (task instanceof BuildRecord build) {
                SRecord record = build.type.factory.create(build.type);
                for (int i = build.type.fieldNames.length - 1; i >= 0; i--) {
                    record.set(i, results[--rsp]);
                }
                if (rsp >= results.length) {
                    results = Arrays.copyOf(results, results.length * 2);
                }
                results[rsp++] = record;
            } else {
                Object value = walkBindings(task, subst);
                if (value instanceof LogicVar v) {
                    if (canonical == null) {
                        canonical = new HashMap<>();
                    }
                    SSymbol sym = canonical.get(v.id);
                    if (sym == null) {
                        sym = context.symbols.intern("_." + canonical.size());
                        canonical.put(v.id, sym);
                    }
                    if (rsp >= results.length) {
                        results = Arrays.copyOf(results, results.length * 2);
                    }
                    results[rsp++] = sym;
                } else if (value instanceof SPair p) {
                    if (tsp + 3 > tasks.length) {
                        tasks = Arrays.copyOf(tasks, tasks.length * 2);
                    }
                    tasks[tsp++] = BUILD_PAIR;
                    tasks[tsp++] = p.cdr;
                    tasks[tsp++] = p.car;
                } else if (value instanceof SVector v) {
                    if (tsp + 1 + v.length > tasks.length) {
                        tasks = Arrays.copyOf(tasks, Math.max(tasks.length * 2, tsp + 1 + v.length));
                    }
                    tasks[tsp++] = new BuildVector(v.length);
                    for (int i = v.length - 1; i >= 0; i--) {
                        tasks[tsp++] = v.get(i);
                    }
                } else if (value instanceof SRecord record) {
                    int len = record.type.fieldNames.length;
                    if (tsp + 1 + len > tasks.length) {
                        tasks = Arrays.copyOf(tasks, Math.max(tasks.length * 2, tsp + 1 + len));
                    }
                    tasks[tsp++] = new BuildRecord(record.type);
                    for (int i = len - 1; i >= 0; i--) {
                        tasks[tsp++] = record.get(i);
                    }
                } else {
                    if (rsp >= results.length) {
                        results = Arrays.copyOf(results, results.length * 2);
                    }
                    results[rsp++] = value;
                }
            }
        }
        return results[0];
    }

    static final class MakeVar extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            long scope = args.length > 1 ? scopeOf(args[1]) : 0L;
            return newVariable(SchemeContext.get(this), scope);
        }
    }

    static final class NewScope extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return newScope(args[1], SchemeContext.get(this));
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
            if (!(args[1] instanceof LogicVar v)) {
                throw SchemeError.argument("%mk-var-id", 1, "logic variable", args[1]);
            }
            return v.id;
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
            return unifyFast(args[1], args[2], args[3], SchemeContext.get(this));
        }
    }

    static final class Disequal extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return disequalFast(args[1], args[2], args[3], SchemeContext.get(this));
        }
    }

    static final class DisequalityResiduals extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return disequalityResidualsFast(args[1], args[2]);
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
            return popWokenFast(args[1]);
        }
    }

    static final class Reify extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return reifyFast(args[1], args[2], SchemeContext.get(this));
        }
    }

    static final class GroundNotEqual extends PrimitiveNode {
        @Override
        public Object invoke(Object[] args) {
            return groundNotEqual(args[1], args[2], args[3]);
        }
    }
}
