# miniKanren Literature Survey (2010–2026) and Takeaways for `truffle-kanren`

This note surveys foundational and workshop papers from **2010–2026**—spanning [minikanren.org](https://minikanren.org/), the Scheme Workshops (2010–2018), and all eight **miniKanren and Relational Programming Workshops** co-located with ICFP / SPLASH (2019–2026, including [miniKanren 2025](https://conf.researchr.org/home/icfp-splash-2025/minikanren-2025#event-overview))—and maps their concrete techniques onto `truffle-kanren`'s Truffle/GraalVM engine ([MiniKanrenPrimitives.java](../src/builtins/scheme/builtins/MiniKanrenPrimitives.java)), Scheme library ([minikanren.sld](../src/prelude/scheme/prelude/minikanren.sld)), multi-core runner ([ParallelKanren.java](../src/launcher/scheme/launcher/ParallelKanren.java)), and relational compilers/interpreters ([rust.scm](../examples/rust-minikanren/rust.scm), [c.scm](../examples/c-minikanren/c.scm), [js.scm](../examples/js-minikanren/js.scm)).

---

## 1. Baseline: What `truffle-kanren` Has Today

Understanding our current bottlenecks makes it easy to spot which papers help immediately:

- **Substitution & Unification ([MiniKanrenPrimitives.java](../src/builtins/scheme/builtins/MiniKanrenPrimitives.java)):**
  - Logic variables are immutable two-element `SVector`s tagged with `SConstant.DEFAULT` and an `AtomicLong` ID.
  - Substitutions are association lists (`SPair` chains) with $O(n)$ linear-scan `findBinding`.
  - Unification is iterative Robinson unification with an occurs check over finite Herbrand trees (`SPair`, `SVector`, transparent `SRecord`).
  - Core primitives (`unify`, `disequal`, `reify`, `deepWalk`) cross `@TruffleBoundary`, so Graal cannot partially evaluate or inline hot unification paths.
- **Constraints ([MiniKanrenPrimitives.java](../src/builtins/scheme/builtins/MiniKanrenPrimitives.java), [minikanren.sld](../src/prelude/scheme/prelude/minikanren.sld)):**
  - Delayed tree disequality (`=/=`, following Rozplokhas & Boulytchev 2020) stores a linked list of `Disequality` clauses on `DisequalityState` and re-verifies **every** pending clause on every successful `unify`.
  - `{Kanren}` / `set-Kanren` set relations (`seto`, `ino`, `!ino`, `disjo`, `uniono`, `subseteqo`, `subtracto`) and alist relations (`listo`, `freeo`, `lookupo`) are present, but several (`!ino`, `disjo`, `uniono`, `goal-not-equal`) require ground terms eagerly rather than suspending until instantiated.
- **Search & Control ([minikanren.sld](../src/prelude/scheme/prelude/minikanren.sld)):**
  - Standard lazy stream interleaving (`s-interleave`), cooperative fair $n$-ary interleaving (`disj-conc` via a two-list queue), and short-circuit conjunction (`conj-sce`).
- **Relational Interpreters ([rust.scm](../examples/rust-minikanren/rust.scm)):**
  - Evaluates a growing Rust subset—including Bun's unchanged AOT `plan_sections` and `round_up`—both forward and backward (with `_` logic holes), using a persistent store for `let mut`, `=/=` for first-arm `match` commitment, and `u64` / `TryFrom` bounds.
  - Pain points: Graal compile-immediately pressure on large relational evaluators, eager ground-checks on numeric/array-length/store operations in backward mode, linear substitution & constraint re-checking overhead, and combinatorial blowup during synthesis/inversion.

---

## 2. Literature Survey (2010–2026)

### 2010–2018 — Core Foundations, Constraints, Guided Search, and Relational Synthesis (`minikanren.org`)

Archive: [minikanren.org](https://minikanren.org/)

1. **William E. Byrd — *Relational Programming in miniKanren: Techniques, Applications, and Implementations*** (Ph.D. Dissertation, Indiana University, 2009 / 2010)
   - **Idea:** Formalizes pure relational programming, complete interleaving search, nominal logic programming ($\alpha$Kanren), and relational interpreters/type inferencers.
   - **Why it helps us:** Establishes the core invariants (complete search, clean separation of unification from search) that `MiniKanrenPrimitives.java` and `minikanren.sld` preserve.

2. **Claire E. Alvis, Jeremiah J. Willcock, Kyle M. Carter, William E. Byrd, Daniel P. Friedman — *cKanren: miniKanren with Constraints*** (Scheme Workshop 2011)
   - **Idea:** Extends miniKanren with a Constraint Logic Programming (CLP) framework supporting finite-domain constraints (`CLP(FD)`), disequality, and constraint propagation.
   - **Why it helps us:** Inspires combining symbolic unification with bounded domain/arithmetic constraints for inverting `u32`/`u64` layout math and Linux kernel bitops (`c.scm`, `rust.scm`).

3. **William E. Byrd, Eric Holk, Daniel P. Friedman — *miniKanren, Live and Untagged: Quine Generation via Relational Interpreters*** (Scheme Workshop 2012)
   - **Idea:** Demonstrates tagless relational interpreters using `symbolo`, `numbero`, `absento`, and `=/=` to synthesize quines and self-interpreters by running an evaluator backward.
   - **Why it helps us:** Directly models how `rust.scm` and `c.scm` evaluate real ASTs relationally with `=/=` commitment on `match` arms and symbolic inversion of expressions.

4. **Jason Hemann & Daniel P. Friedman — *$\mu$Kanren: A Minimal Functional Core for Relational Programming*** (Scheme Workshop 2013) & ***A Small Embedding of Logic Programming with a Simple Complete Search*** (DLS 2016)
   - **Idea:** Distills miniKanren to a tiny functional core (`var`, `==`, `call/fresh`, `disj`, `conj`, immature stream thunks) decoupled from surface macros.
   - **Why it helps us:** Matches our split between Java Truffle primitives (`%mk-*` in `MiniKanrenPrimitives.java`) and Scheme macro sugar (`minikanren.sld`).

5. **Cameron Swords & Daniel P. Friedman — *rKanren: Guided Search in miniKanren*** (Scheme Workshop 2013)
   - **Idea:** Introduces priority/guided search strategies over miniKanren streams so search explores high-value branches first without sacrificing completeness.
   - **Why it helps us:** Motivates ordering cheap/deterministic compiler constraints before branching AST choices when decompiling bytecode.

6. **William E. Byrd, Michael Ballantyne, Gregory Rosenblatt, Matthew Might — *Barliman* (2016) & *A Unified Approach to Solving Seven Programming Problems*** (ICFP 2017 Functional Pearl) & **`faster-minikanren`**
   - **Idea:** Shows how a single relational interpreter solves synthesis, completion, inversion, and quines—and introduces `faster-minikanren`'s key engineering wins (scoped mutations/substitutions, fail-fast constraint checks, and search-order tuning).
   - **Why it helps us:** We pin `michaelballantyne/faster-minikanren` in `flake.lock` as our benchmark baseline (`docs/minikanren-benchmarks.md`), adopt scoped fast unification (`%mk-scope`), and apply fail-fast unification (`assert_eq!` = `==`) when running the Bun AOT compiler backward.

7. **Jason Hemann & Daniel P. Friedman — *A Framework for Extending microKanren with Constraints*** (2015 / 2017)
   - **Idea:** Lightweight, compositional constraint-store architecture layered cleanly over microKanren.
   - **Why it helps us:** Directly informs our variable-indexed disequality + suspended-goal store (`%mk-suspend` / `%mk-pop-woken`).

---

### 2019–2022 — 1st–4th miniKanren Workshops (ICFP 2019–2022)

Proceedings: [2019 (Harvard)](http://nrs.harvard.edu/urn-3:HUL.InstRepos:41307116) · [2020 (UofT)](http://hdl.handle.net/2047/D20413639) · [2021 (UofT)](https://hdl.handle.net/1807/110263) · [2022 (ICFP)](https://icfp22.sigplan.org/home/minikanren-2022)

1. **Gregory Rosenblatt, Lisa Zhang, William E. Byrd, Matthew Might — *First-Order miniKanren Representation: Great for Tooling and Search*** (miniKanren '19)
   - **Idea:** Represents goals and streams as first-order records rather than opaque closures, unlocking custom schedulers, debuggers, and neural/heuristic search guidance.
   - **Why it helps us:** Reinforces using transparent R7RS `define-record-type` values (which `MiniKanrenPrimitives.java` unifies natively) and structured ASTs in `rust.scm` and `c.scm`.

2. **Petr Lozov, Ekaterina Verbitskaia, Dmitry Boulytchev — *Relational Interpreters for Search Problems*** (miniKanren '19) & **Ekaterina Verbitskaia, Daniil Berezun, Dmitry Boulytchev — *An Empirical Study of Partial Deduction for miniKanren*** (2020–2021) & ***Binding-Time Analysis for miniKanren*** (2020)
   - **Idea:** Uses Conjunctive Partial Deduction (CPD), supercompilation, and binding-time analysis (BTA) to specialize relational interpreters into fast residual code tailored to a given input/output direction.
   - **Why it helps us:** Directly explains why separating known-tag AST evaluation (`rust-eval-known-1/2/3`) from unknown-AST synthesis (`rust-eval-unknown-1/2/3`) in `rust.scm` both eliminates Graal code-size bailouts and cuts JIT runtime by ~3×.

3. **Dmitry Rozplokhas, Andrey Vyatkin, Dmitry Boulytchev — *Certified Semantics for Relational Programming*** (APLAS 2020 / miniKanren '19) & **Dmitry Rozplokhas & Dmitry Boulytchev — *Scheduling Complexity of Interleaving Search*** (2022)
   - **Idea:** Mechanizes miniKanren's interleaving search and disequality semantics (our `=/=` implementation follows their 2020 normalization) and analyzes how conjunction/disjunction scheduling affects asymptotic search cost.
   - **Why it helps us:** Guides goal ordering in `rust.scm` and `c.scm` (unifying concrete bytecode/header outputs early and deferring branching `conde` goals).

4. **Jason Hemann — *Constraint microKanren in the CLP Scheme*** (miniKanren '19) & **Tabling in miniKanren** (`minikanren.org`)
   - **Idea:** Grounds constraint microKanren in the classical CLP(X) scheme and explores stream-based tabling to memoize recursive relations and improve termination.
   - **Why it helps us:** Complements Kudasov's 2026 `defrel/bank` memoization and our suspended-goal constraint store.

---

### 2026 — 8th miniKanren Workshop (ICFP 2026, Indianapolis, Aug 24, 2026)

Portal: [icfp26.sigplan.org/home/minikanren-2026](https://icfp26.sigplan.org/home/minikanren-2026)

1. **Jason Hemann — *A Lean, Mean, miniKanren Machine* (Keynote)**
   - **Idea:** Organizes miniKanren semantics as a lattice of complete semantic presentations (relational core + independent delay and disjunction extensions, plus hoisting/scheduling/call-placement axes) modeled as deterministic transformations over an evolving search tree. Applies Danvy's **refocusing**, transition compression, and fixed-point fusion pipeline to derive big-step abstract machines. Compares three fresh-variable accounts: proof-relevant structural, environment-localized, and counter-based.
   - **Why it helps us:** Gives a principled blueprint for replacing deeply nested Scheme stream-closure thunks (`lambda () ...`) with a flat, trampolined big-step search-tree abstract machine in Java/Truffle—drastically reducing closure allocations and letting Graal compile the search loop directly (helping our `unit_compile` times on `RustMiniKanren*Test`).

2. **Nikolai Kudasov — *Towards Bottom-Up Enumeration in miniKanren via Pruning and Memoization*** ([arXiv:2607.25373](https://arxiv.org/abs/2607.25373))
   - **Idea:** Two small library combinators on top of plain miniKanren bring Program-by-Example (PBE) bottom-up enumeration with observational equivalence deduplication into relational search:
     - `prune`: deduplicates an answer stream by a user-supplied key (e.g., input/output behavior).
     - `defrel/bank`: memoizes a relation against canonical fresh variables so a single pruned stream is constructed bottom-up and replayed at call sites.
     - `defrel/bank-w`: attaches admissible upper bounds to immature streams for best-first enumeration when canonical depth-first order misses compact representatives.
   - **Why it helps us:** Directly applicable in pure Scheme inside [minikanren.sld](../src/prelude/scheme/prelude/minikanren.sld) to accelerate `rust-synthesize-value` and hole-filling queries in [rust.scm](../examples/rust-minikanren/rust.scm) and [js.scm](../examples/js-minikanren/js.scm), avoiding re-exploring observationally identical expressions (e.g., `x + 0`, `0 + x`, `x * 1`).

3. **Eridan Domoratskiy & Dmitry Boulytchev — *Efficient Rational Unification for miniKanren*** ([arXiv:2607.23905](https://arxiv.org/abs/2607.23905))
   - **Idea:** Presents a persistent first-order rational-tree unification algorithm adapted from Martelli–Rossi specifically for miniKanren's branching interleaving search, achieving performance comparable to conventional triangular Herbrand unification—backed by machine-checked proofs in Rocq (Coq).
   - **Why it helps us:** Our `MiniKanrenPrimitives.java` currently pays for full occurs checks on every binding *and* separately tracks `IdentityHashMap` cycle guards for ground containers. Rational unification eliminates occurs-check rejections where cyclic structures are legitimate (recursive closures, cyclic environments/heaps, equirecursive types in Rust/JS interpreters).

4. **Dmitri Volkov, Yafei Yang, Chung-chieh Shan — *All for one and none forall: Compiling polymorphic relations without monomorphization*** ([arXiv:2607.24678](https://arxiv.org/abs/2607.24678))
   - **Idea:** Extends `semiringKanren` (bottom-up weighted relational programming) with parametric polymorphism without monomorphization, using equality patterns and "large-enough" instances to support polymorphic recursion.
   - **Why it helps us:** Relevant if we add a bottom-up or finite-domain compiled backend for polymorphic relational helpers (e.g., generic `Option<T>` / `Result<T, E>` or polymorphic array/slice relations in `rust.scm`).

---

### 2025 — 7th miniKanren Workshop (ICFP/SPLASH 2025, Singapore, Oct 17, 2025)

Portal: [conf.researchr.org/home/icfp-splash-2025/minikanren-2025](https://conf.researchr.org/home/icfp-splash-2025/minikanren-2025) · Proceedings: [arXiv:2610.12505](https://arxiv.org/abs/2610.12505)

1. **Rafaello Sanna, William E. Byrd, Nada Amin — *Beyond Cons: Purely Relational Data Structures*** ([arXiv:2510.03170](https://arxiv.org/abs/2510.03170))
   - **Idea:** Introduces `{Kanren}` (*set-Kanren*): first-class sets with extensional equality and a functionally complete set-constraint solver (`seto`, `ino`, `!ino`, `disjo`, `uniono`, etc.), plus constraint-backed association lists (`listo`, `freeo`, `lookupo`) that handle shadowing lazily without forcing eager enumeration.
   - **Why it helps us:** [minikanren.sld](../src/prelude/scheme/prelude/minikanren.sld) already exposes the `{Kanren}` API, *but* our current implementation only evaluates `!ino`, `disjo`, `uniono`, `subseteqo`, and `goal-not-equal` eagerly on ground terms. Upgrading these to genuine delayed constraints in `MiniKanrenPrimitives.java` unlocks true finite failure and lazy shadowing for `rust.scm` lexical environments and persistent stores!

2. **Sjoerd Dost — *concurrentKanren: miniKanren for parallel execution*** ([arXiv:2510.04994](https://arxiv.org/abs/2510.04994))
   - **Idea:** Implicitly parallel miniKanren in Go using an actor-style stream model where goals execute concurrently without changing user syntax. Crucially, substitutions are stored in **immutable AVL trees with structural sharing**, avoiding both race conditions and deep copying.
   - **Why it helps us:** Two immediate wins:
     1. Even single-threaded, replacing our $O(n)$ `SPair` association list in `MiniKanrenPrimitives.java` with an immutable balanced tree or persistent HAMT keyed by `varId` cuts `walk`/`findBinding` from $O(n)$ to $O(\log n)$ (or $O(1)$ effective).
     2. Because `NEXT_ID` is already an `AtomicLong` and `DisequalityState` is immutable, moving substitutions to a persistent tree makes our `disj-conc` ready for true parallel execution on JVM virtual threads / worker pools (respecting Truffle's thread-safety rules).

3. **Santiago Cuéllar, Naomi Spargo, Jonathan Daugherty, David Darais — *Designing Walrus: Relational Programming with Rich Types, On-Demand Laziness, and Structured Traces*** ([arXiv:2510.02579](https://arxiv.org/abs/2510.02579))
   - **Idea:** Haskell-embedded relational language designed for industrial bidirectional compilers/decompilers. Highlights two high-impact runtime mechanisms:
     - **On-demand laziness:** Predicates can explicitly suspend execution until specified arguments are instantiated (generalizing lazy disequality to arbitrary non-relational/arithmetic/bounds predicates).
     - **Structured debugging traces:** Records structured search/unification traces so developers can inspect why a relational compiler pass failed or diverged.
   - **Why it helps us:** **Huge fit for `rust.scm`.** Today in [rust.scm](../examples/rust-minikanren/rust.scm), operations like `u64` range checks, `cast`, `div`, `saturating_mul`, `try_from`, and `rust-array-repeat-goal` immediately return `'()` if their argument is an unbound logic variable. An on-demand suspension primitive (`delay-until-ground` / constraint watchlist on variables) lets those checks sleep until another goal binds the variable, dramatically expanding what `rust.scm` can run backward! Structured traces also make debugging complex `rust.scm` queries much faster.

4. **Santiago Cuéllar & Chris Phifer — *The CoCompiler: DSL Lifting via Relational Compilation*** ([arXiv:2510.00210](https://arxiv.org/abs/2510.00210))
   - **Idea:** Splits code lifting into a **vertical problem** (encoding a verified compiler like Vélus Lustre-to-C as a relation in Walrus, getting a canonical lifter for free) and a **horizontal problem** (semantic-preserving canonicalization passes for messy real-world inputs).
   - **Why it helps us:** Directly mirrors our trajectory with Bun's AOT emitter (`layout.rs` / `plan_sections`). Rather than only interpreting Bun's emitter forward, framing `plan_sections` + canonicalization passes in the CoCompiler pattern lets us run the emitter backward to synthesize `ListCounts` from a target `SectionPlan` or lift serialized AOT layout headers back to high-level schemas.

5. **Dmitri Volkov, Yafei Yang, Chung-chieh Shan — *Committing to the bit: Relational programming with semiring arrays and SAT solving*** ([arXiv:2509.22614](https://arxiv.org/abs/2509.22614))
   - **Idea:** Formalizes finite-domain relations as semiring arrays (`semiringKanren`) and compiles Boolean-semiring programs to bitstring encodings solved by off-the-shelf SAT solvers.
   - **Why it helps us:** Inverting fixed-width integer arithmetic in Bun's AOT emitter (e.g., `u32`/`u64` casts, `saturating_add`/`saturating_mul`, `round_up` alignment, overflow boundaries) is brutal for enumerative search over `2^64` values, but trivial for bit-blasting / SAT / SMT. An optional finite-bitwidth constraint domain or SAT bridge would solve backward `u64` queries in milliseconds.

6. **Eridan Domoratskiy, Dmitrii Kosarev, Dmitry Boulytchev — *An Empirical Study of Rational Tree Unification for miniKanren*** ([arXiv:2510.03789](https://arxiv.org/abs/2510.03789))
   - **Idea:** Formalizes rational tree unification for miniKanren, proposes heuristic optimizations, benchmarks them against standard Robinson unification, and studies coexistence of finite and rational unification. (Precursor to their 2026 Martelli–Rossi paper.)
   - **Why it helps us:** Provides concrete heuristics and benchmark methodology if we support rational unification alongside our finite Herbrand engine.

7. **Brysen Pfingsten & Jason Hemann — *Visualizing miniKanren Search with a Fine-Grained Small-Step Semantics*** ([arXiv:2510.15178](https://arxiv.org/abs/2510.15178))
   - **Idea:** Deterministic small-step operational semantics over explicit search trees modeling goal activation, suspension, resumption, and interleaving, paired with an interactive tree visualizer.
   - **Why it helps us:** Pairs nicely with GraalVM's DAP / instrumentation support (`--dap`, Truffle instrumentation) to offer step-by-step search-tree inspection for relational programs running on `truffle-kanren`.

8. **Michael Arntzenius — *Fair intersection of seekable iterators*** ([arXiv:2510.26016](https://arxiv.org/abs/2510.26016))
   - **Idea:** Applies miniKanren's core principle—*fairness via bounded work*—to seekable iterators to achieve compositional **worst-case optimal joins** (like Leapfrog Triejoin) as a shallow functional embedding.
   - **Why it helps us:** Offers a clean, compositional way to speed up multi-way relational joins (such as intersecting multiple constraints or environment/table lookups in `(minikanren)`).

9. **Xiangyu Guo & Ajay Bansal — *Encoding Numeric Computations and Infusing Heuristic Knowledge Using Integrity Constraints in stableKanren*** (miniKanren '25, in [arXiv:2610.12505](https://arxiv.org/abs/2610.12505))
   - **Idea:** Uses an integrity-constraint store to bridge symbolic relational search and host numeric computations without unary/bitwise Peano encoding, and injects heuristic pruning directly into queries.
   - **Why it helps us:** Reinforces keeping host exact integers (`long`/`SBigInteger`) in `rust.scm` while backing them with a deferred constraint store rather than encoding `u64` numbers as bit-lists (`build-num`).

10. **Attila Egri-Nagy & Chrystopher L. Nehaniv — *Computational Exploration of Finite Semigroupoids*** ([arXiv:2509.00837](https://arxiv.org/abs/2509.00837))
    - **Idea:** Uses relational search to explore finite algebraic structures (semigroupoids). Useful as a combinatorial stress benchmark for our engine.

---

### 2024 — 6th miniKanren Workshop (ICFP 2024, Milan, Sep 6, 2024)

Portal: [icfp24.sigplan.org/home/minikanren-2024](https://icfp24.sigplan.org/home/minikanren-2024) · Proceedings: [arXiv:2409.06505](https://arxiv.org/abs/2409.06505)

1. **Eridan Domoratskiy & Dmitry Boulytchev — *A Relational Solver for Constraint-based Type Inference*** ([arXiv:2408.17138](https://arxiv.org/abs/2408.17138))
   - **Idea:** Builds a relational constraint-based type inferencer (in OCanren) for the untyped/gradual $\lambda$aMa language (first-class functions, S-expressions, pattern matching) by separating constraint extraction from relational constraint solving, documenting the optimizations needed to scale miniKanren to real language type systems.
   - **Why it helps us:** Direct roadmap when `rust.scm` grows beyond syntax-only type annotations toward relational Rust type checking / type inference (e.g., inferring integer widths, `Result<T, E>`, or generic struct/enum types).

2. **Xiangyu Guo & Ajay Bansal — *To Be or Not To Be: Adding Integrity Constraints to stableKanren to Make a Decision*** ([arXiv:2408.16699](https://arxiv.org/abs/2408.16699)) & ***Improving stableKanren's Backward Compatibility*** ([arXiv:2408.16257](https://arxiv.org/abs/2408.16257))
   - **Idea:** Adds ASP-style integrity constraints (generate-and-test pruning via odd negation cycles) and scoped contradiction handling (`run-partial`) so standard non-terminating miniKanren programs coexist cleanly with stable-model negation.
   - **Why it helps us:** Because Truffle Scheme has full re-entrant multi-shot `call/cc` (a core goal of this repo), `stableKanren`'s continuation-based design can run directly on `truffle-kanren` without VM hacks if we ever need non-monotonic reasoning or ASP-style generate-and-test.

3. **Brett Schreiber, Brysen Pfingsten, Jason Hemann — *Six Ways to Implement Divisibility by Three in miniKanren*** ([arXiv:2408.16259](https://arxiv.org/abs/2408.16259))
   - **Idea:** Benchmarks six encodings of $n \equiv 0 \pmod 3$ across speed and "reach" (how far generation/checking scales), quantifying the steep cost of naive Oleg-number arithmetic vs. specialized relational encodings.
   - **Why it helps us:** Directly validates our choice in `rust.scm` to use host exact integers + domain constraints rather than pure Oleg-arithmetic for `round_up` alignment and `u64` division/multiplication, and shows how to measure reach vs. latency when adding backward arithmetic goals.

4. **Nikolai Kudasov & Artem Starikov — *typedKanren: Statically Typed Relational Programming with Exhaustive Matching in Haskell*** ([arXiv:2408.03170](https://arxiv.org/abs/2408.03170))
   - **Idea:** Compile-time typed relations and exhaustive pattern matching over logic terms in Haskell.
   - **Why it helps us:** Highlights the value of tag-disciplined, exhaustive AST dispatch—relevant to keeping `rust.scm`'s evaluator clauses and `match` patterns sound and free of silent fall-throughs.

5. **Evan Donahue — *Relational Reactive Programming: miniKanren for the Web*** ([arXiv:2408.17044](https://arxiv.org/abs/2408.17044))
   - **Idea:** Combines miniKanren with reactive dataflow propagation in JavaScript for bidirectional model-view synchronization.
   - **Why it helps us:** Interesting inspiration for incremental re-evaluation when a single binding changes (e.g., incremental constraint re-checking or reactive polyglot JS/Scheme demos via GraalVM interop).

---

### 2023 — 5th miniKanren Workshop (ICFP 2023, Seattle) & Closely Related Staging Work

Portal: [icfp23.sigplan.org/home/minikanren-2023](https://icfp23.sigplan.org/home/minikanren-2023) · Proceedings: [Harvard DASH 1/37377201](https://dash.harvard.edu/handle/1/37377201)

1. **Evan Donahue — *Goals as Constraints: Writing miniKanren Constraints in miniKanren*** (miniKanren '23)
   - **Idea:** Shows how arbitrary user-level miniKanren goals can act as suspended constraints using core search machinery, without baking every new constraint domain into the low-level solver.
   - **Why it helps us:** Complements Walrus's on-demand laziness: instead of hardcoding separate Java primitives for every Rust or set constraint, we can add one general **suspended-goal store** (keyed by watched logic variables) in `MiniKanrenPrimitives.java` and write set, alist, type, and arithmetic constraints cleanly in Scheme!

2. **Yury Kamenev, Dmitrii Kosarev, Dmitry Ivanov, Denis Fokin, Dmitri Boulytchev — *klogic: miniKanren in Kotlin*** (miniKanren '23)
   - **Idea:** JVM implementation of OCanren-style miniKanren in Kotlin, exploring JVM object representation, persistent substitution maps, and unification ergonomics.
   - **Why it helps us:** Direct peer on the JVM: validates using persistent map/tree structures for substitutions and avoiding excessive boxing/allocation in JVM unification loops.

3. **Ekaterina Verbitskaia, Igor Engel, Daniil Berezun — *Semi-Automated Direction-Driven Functional Conversion*** (miniKanren '23)
   - **Idea:** Uses binding-time / direction analysis to convert known-direction slices of miniKanren relations into fast functional code while keeping unknown directions relational.
   - **Why it helps us:** Directly generalizes commit `dd5abdb` (*Evaluate known Rust AST fields directly*): systematizing direction-aware fast paths in `rust.scm` (when AST + env + store are ground, dispatch functionally without building intermediate search streams; fall back to relational goals when a logic variable is encountered) directly attacks our JIT and compile-time overhead.

4. **Michael Ballantyne, Rafaello Sanna, Jason Hemann, William E. Byrd, Nada Amin — *Multi-stage Relational Programming*** (PACMPL / PLDI; `namin/staged-miniKanren`)
   - **Idea:** Combines multi-stage programming with miniKanren (`fallback`, `gather`, staging annotations) so a relational interpreter compiles the known parts of a program with zero interpretive overhead and defers relational search strictly to unknown holes (`_`).
   - **Why it helps us:** **Natural synergy with GraalVM / Truffle.** Truffle *is* a partial evaluator (Futamura projection via PE): if our miniKanren core exposes PE-friendly fast paths (removing unnecessary `@TruffleBoundary` walls on ground walks/unification and separating known AST dispatch from unknown-variable search), Graal JIT effectively becomes an automatic multi-stage relational compiler for `rust.scm` and `js.scm`!

---

## 3. Prioritized Roadmap for `truffle-kanren`

| Priority | Technique & Source Papers | Target Files | Concrete Expected Impact |
|---|---|---|---|
| **P0** | **Persistent Tree/HAMT Substitution + Variable-Indexed Constraint Watchlist** (*concurrentKanren* '25, *klogic* '23, *Walrus* '25) | `MiniKanrenPrimitives.java` | Cuts `walk`/`findBinding` from $O(n)$ to $O(\log n)$; stops `verifyDisequalities` from re-checking unaffected `=/=` clauses on every `unify`; makes states thread-safe for parallel `disj-conc`. |
| **P0** | **General Suspended-Goal / On-Demand Laziness Store** (*Walrus* '25, *Goals as Constraints* '23, *Beyond Cons* '25) | `MiniKanrenPrimitives.java`, `minikanren.sld`, `rust.scm` | Lets `!ino`, `disjo`, `uniono`, `lookupo`, and `rust.scm` numeric/bounds/cast/array-repeat checks suspend until watched variables are bound instead of failing eagerly in backward queries. |
| **P1** | **PE-Friendly Fast Paths & Refocused Search Driver** (*Lean, Mean, miniKanren Machine* '26, *Multi-stage Relational Programming*, Verbitskaia et al. '23) | `MiniKanrenPrimitives.java`, `minikanren.sld`, `rust.scm` | Reduces closure-thunk churn and `@TruffleBoundary` crossings; lets Graal partially evaluate deterministic AST evaluation (`plan_sections`) at near-native speed while deferring search to `_` holes; cuts `unit_compile` times. |
| **P1** | **Bottom-Up Synthesis with `prune` & `defrel/bank`** (Kudasov '26, `arXiv:2607.25373`) | `minikanren.sld`, `rust.scm`, `js.scm` | Pure-Scheme library combinators that deduplicate observationally equivalent candidate ASTs, speeding up `rust-synthesize-value` and hole synthesis. |
| **P2** | **Persistent Rational Tree Unification** (Domoratskiy & Boulytchev '25/'26, `arXiv:2510.03789`, `arXiv:2607.23905`) | `MiniKanrenPrimitives.java` | Optional/coexisting Martelli–Rossi persistent unification supporting cyclic closures, cyclic heap graphs, and recursive types without fragile occurs-check workarounds. |
| **P2** | **Structured Search Traces & Tree Stepper** (*Walrus* '25, Pfingsten & Hemann '25, `arXiv:2510.15178`) | `minikanren.sld`, optional Truffle instrumentation | Diagnoses failing/diverging branches and `=/=` interactions in `rust.scm` without ad-hoc print debugging. |
| **P3** | **Bitvector/SAT Offloading & Bidirectional AOT Lifting** (*Committing to the bit* '25, *CoCompiler* '25, *Six Ways* '24, *Fair intersection* '25) | `examples/rust-minikanren/` | Enables fast inversion of `u64` arithmetic (`round_up`, `plan_sections`) and lifting serialized Bun AOT layouts back to high-level schemas; enables multi-way join optimization and parallel `disj-conc`. |

---

## 4. Implemented Engine Improvements & JVM Benchmarks

The following P0/P1/parallel items are now implemented and verified:

- **Persistent AVL substitutions, variable-indexed `=/=` watchlists, and suspended-goal primitives (`%mk-suspend`, `%mk-pop-woken`)** in [MiniKanrenPrimitives.java](../src/builtins/scheme/builtins/MiniKanrenPrimitives.java).
- **On-demand laziness (`delay-goal`), lazy `{Kanren}` set/alist constraints, and Kudasov's `prune` / `defrel/bank`** in [minikanren.sld](../src/prelude/scheme/prelude/minikanren.sld).
- **Bidirectional Rust evaluation** in [rust.scm](../examples/rust-minikanren/rust.scm), including backward Bun `round_up` and backward Bun `plan_sections`.
- **Multi-core parallel miniKanren (`ParallelKanren`)** in [ParallelKanren.java](../src/launcher/scheme/launcher/ParallelKanren.java), with adaptive lazy worker scaling (`createLazy`, `recommendedWorkers`, `mapOrdered`) so small queries stay on 1 core while multi-program batches and sharded inverse searches fan out across CPU cores, wired into Nix as `nix run .#parallel-kanren` (pinned directly to GraalVM CE 25.6).
- **End-to-end CoCompiler-style Bun AOT compilation & decompilation** ([RustMiniKanrenBunOracleDecompileTest.java](../tests/scheme/test/RustMiniKanrenBunOracleDecompileTest.java)): compiles 12 unmodified upstream Bun AOT files with flake-pinned `rustc` (`//tests:bun_aot_oracle`), compiles real JS expressions to validated 31-section Bun AOT binary images (Header + Functions + SSA Code bytecode) matching `rust.scm` bit-for-bit, runs the forward compiler backward on 5 simultaneous operator/param/constant holes, and structurally decompiles arbitrary `rustc`-compiled JS binary images back to canonical JS source across CPU cores with bit-for-bit round-trip re-compilation verification.

### Interleaved A/B Benchmark: Normal OpenJDK 25 vs. GraalVM CE 25.6 (1 to 32 Cores)

Workload: solving batches of reverse Bun `plan_sections(&[_, 1, 0])` queries (inferring unknown byte section counts from output `SectionPlan` records) on a 32-core Linux host (`nproc = 32`).

- **Normal JVM:** OpenJDK 25 (`25.0.5.1+2`, Truffle fallback interpreter without JVMCI/Graal)
- **GraalVM:** GraalVM CE 25.6 (`25.0.5.1+2-jvmci-25.6-b29`, Graal Truffle JIT)

#### Batch of 256 reverse `plan_sections` queries (`--warmup 2 --iters 5`, host 1-min load 40.8–55.6)

| Workers | GraalVM CE 25.6 median (ms) | Normal OpenJDK 25 median (ms) | GraalVM vs. OpenJDK |
|---:|---:|---:|---:|
| 1 | 375 | 3,610 | **9.6× faster** |
| 4 | 197 | 1,150 | **5.8× faster** |
| 8 | 152 | 627 | **4.1× faster** |
| 16 | 125 | 414 | **3.3× faster** |
| 32 | 119 | 346 | **2.9× faster** |

#### Batch of 1,024 reverse `plan_sections` queries (warmed `--iters 3`, host 1-min load 49.3–51.9)

| Workers | GraalVM CE 25.6 median (ms) | Normal OpenJDK 25 median (ms) | GraalVM vs. OpenJDK |
|---:|---:|---:|---:|
| 1 | 1,701 | 16,468 | **9.7× faster** |
| 32 | 419 | 1,496 | **3.6× faster** |

*(Note: per `AGENTS.md` / `bench/README.md`, 1-minute host load during these runs was above 10 due to concurrent host workloads, so these are directional A/B measurements rather than idle threshold baselines. Even under heavy load, GraalVM CE 25.6 is ~9.6–9.7× faster single-threaded and **39.3× faster** at 32 cores compared to 1-core OpenJDK 25, sustaining ~2,444 reverse `plan_sections` solves/sec.)*

Because GraalVM CE 25.6 is consistently ~10× faster single-threaded and 3–4× faster at 32 cores, `flake.nix`, `nix/scheme.nix`, `nix/checks.nix`, and `ParallelKanrenTest` are wired to always run on GraalVM CE 25.6 (`PATH` + `JAVA_HOME` in dev/CI shells, hardcoded `${graalvm}/bin/java` in `parallel-kanren`, and JVMCI runtime assertions in tests/checks).
