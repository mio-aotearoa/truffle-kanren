package scheme.launcher;

import java.io.IOException;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Locale;
import java.util.concurrent.ConcurrentLinkedQueue;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicReference;

import org.graalvm.polyglot.Context;
import org.graalvm.polyglot.PolyglotException;
import org.graalvm.polyglot.Source;
import org.graalvm.polyglot.Value;

/**
 * Multi-core parallel miniKanren runner inspired by {@code concurrentKanren} (Dost, miniKanren '25,
 * arXiv:2510.04994).
 *
 * <p>{@code SchemeLanguage} uses {@code ContextPolicy.EXCLUSIVE} with single-threaded contexts
 * (design.md D10), so parallel search runs across a pool of dedicated worker threads—up to
 * {@link Runtime#availableProcessors()} by default—each owning an isolated Truffle {@link Context}.
 * Tasks are pulled dynamically from a shared work queue with early stopping once {@code maxAnswers}
 * solutions are found, and {@link #searchCancellable} uses hard context cancellation
 * ({@code context.close(true)}) so a diverging sibling branch cannot block completion.
 */
public final class ParallelKanren implements AutoCloseable {

    private static final String LANGUAGE = "scheme";

    /** Minimum task count before fanning out across multiple CPU cores by default. */
    public static final int DEFAULT_PARALLEL_THRESHOLD = 2;

    /** Result of a parallel search across worker contexts. */
    public record SearchResult(List<String> answers, int workers, int tasksCompleted, long elapsedNanos) {
    }

    /** Order-preserving result of mapping tasks across one or more worker contexts. */
    public record OrderedResult(List<String> results, int workersUsed, long elapsedNanos) {
    }

    private final int workers;
    private final Source setupSource;
    private final Worker[] workerList;

    private static final class Worker {
        final int index;
        volatile ExecutorService executor;
        volatile Context context;
        volatile Value evaluator;

        Worker(int index) {
            this.index = index;
        }
    }

    private ParallelKanren(int workers, Source setupSource, Worker[] workerList) {
        this.workers = workers;
        this.setupSource = setupSource;
        this.workerList = workerList;
    }

    /**
     * Returns how many workers should run a batch of {@code taskCount} independent tasks given
     * {@code parallelThreshold} and {@code maxWorkers}. Returns {@code 1} when multicore fan-out is
     * not beneficial (below threshold, single task, or single core).
     */
    public static int recommendedWorkers(int taskCount, int parallelThreshold, int maxWorkers) {
        int threshold = Math.max(1, parallelThreshold);
        int cap = Math.max(1, maxWorkers);
        if (taskCount <= 1 || taskCount < threshold || cap == 1) {
            return 1;
        }
        return Math.min(cap, taskCount);
    }

    /** Creates a warm worker pool using all available CPU cores. */
    public static ParallelKanren create(String setupProgram, String handlerExpr) {
        return create(setupProgram, handlerExpr, Runtime.getRuntime().availableProcessors());
    }

    /**
     * Creates a warm worker pool of {@code requestedWorkers} threads initialized in parallel. Each
     * worker evaluates {@code setupProgram} and compiles {@code handlerExpr}—a Scheme procedure of
     * one argument closing over all definitions in {@code setupProgram}.
     */
    public static ParallelKanren create(String setupProgram, String handlerExpr, int requestedWorkers) {
        int count = Math.max(1, requestedWorkers);
        ParallelKanren pool = createEmpty(setupProgram, handlerExpr, count);
        pool.ensureWorkersInitialized(count);
        return pool;
    }

    /**
     * Creates a lazy multi-core pool capped at all available CPU cores: only worker 0 is
     * initialized upfront, and additional workers are started in parallel on demand only when a
     * batch crosses the parallelization threshold.
     */
    public static ParallelKanren createLazy(String setupProgram, String handlerExpr) {
        return createLazy(setupProgram, handlerExpr, Runtime.getRuntime().availableProcessors());
    }

    /**
     * Creates a lazy multi-core pool capped at {@code maxWorkers}: only worker 0 is initialized
     * upfront, avoiding multi-context startup overhead for single-core queries while scaling up
     * across cores when a batch is large enough to benefit.
     */
    public static ParallelKanren createLazy(String setupProgram, String handlerExpr, int maxWorkers) {
        int count = Math.max(1, maxWorkers);
        ParallelKanren pool = createEmpty(setupProgram, handlerExpr, count);
        pool.ensureWorkersInitialized(1);
        return pool;
    }

    private static ParallelKanren createEmpty(String setupProgram, String handlerExpr, int count) {
        Worker[] workerList = new Worker[count];
        for (int i = 0; i < count; i++) {
            workerList[i] = new Worker(i);
        }
        Source setup = Source.newBuilder(LANGUAGE, setupProgram + "\n" + handlerExpr, "parallel-kanren-setup.scm").buildLiteral();
        return new ParallelKanren(count, setup, workerList);
    }

    private synchronized void ensureWorkersInitialized(int needed) {
        int limit = Math.min(workers, Math.max(1, needed));
        List<Future<?>> initFutures = new ArrayList<>();
        for (int i = 0; i < limit; i++) {
            final Worker worker = workerList[i];
            if (worker.evaluator != null) {
                continue;
            }
            if (worker.executor == null) {
                worker.executor = Executors.newSingleThreadExecutor(r -> {
                    Thread t = new Thread(r, "minikanren-worker-" + worker.index);
                    t.setDaemon(true);
                    return t;
                });
            }
            initFutures.add(worker.executor.submit(() -> {
                Context ctx = Context.newBuilder(LANGUAGE).out(OutputStream.nullOutputStream()).err(OutputStream.nullOutputStream()).build();
                Value evalFn = ctx.eval(setupSource);
                worker.context = ctx;
                worker.evaluator = evalFn;
            }));
        }
        if (initFutures.isEmpty()) {
            return;
        }
        try {
            for (Future<?> f : initFutures) {
                f.get();
            }
        } catch (Exception e) {
            closeWorkers(workerList);
            throw new RuntimeException("Failed to initialize parallel miniKanren workers", e);
        }
    }

    public int workers() {
        return workers;
    }

    /** Returns how many worker contexts have been initialized so far. */
    public int initializedWorkers() {
        int count = 0;
        for (Worker w : workerList) {
            if (w.evaluator != null) {
                count++;
            }
        }
        return count;
    }

    /**
     * Evaluates independent branch tasks using adaptive multicore scheduling (default threshold
     * {@link #DEFAULT_PARALLEL_THRESHOLD}). Small batches stay on worker 0; larger batches fan out
     * across warm worker contexts using dynamic work stealing. When {@code maxAnswers > 0}, work
     * stops as soon as {@code maxAnswers} non-empty results have been collected.
     */
    public SearchResult search(List<?> tasks, int maxAnswers) {
        return search(tasks, maxAnswers, DEFAULT_PARALLEL_THRESHOLD);
    }

    /**
     * Evaluates independent branch tasks with an explicit {@code parallelThreshold}: batches with
     * fewer than {@code parallelThreshold} tasks stay on a single core (worker 0), while batches at
     * or above the threshold scale out up to {@code min(workers, tasks.size())} cores.
     */
    public SearchResult search(List<?> tasks, int maxAnswers, int parallelThreshold) {
        long start = System.nanoTime();
        if (tasks.isEmpty()) {
            return new SearchResult(List.of(), 0, 0, System.nanoTime() - start);
        }
        int activeWorkers = recommendedWorkers(tasks.size(), parallelThreshold, workers);
        ensureWorkersInitialized(activeWorkers);
        if (activeWorkers == 1) {
            return runSearchSingleWorker(workerList[0], tasks, maxAnswers, start);
        }
        ConcurrentLinkedQueue<Object> queue = new ConcurrentLinkedQueue<>(tasks);
        ConcurrentLinkedQueue<String> collected = new ConcurrentLinkedQueue<>();
        AtomicInteger answerCount = new AtomicInteger();
        AtomicInteger completedTasks = new AtomicInteger();
        AtomicBoolean stop = new AtomicBoolean(false);
        AtomicReference<Throwable> failure = new AtomicReference<>();

        CountDownLatch done = new CountDownLatch(activeWorkers);
        for (int i = 0; i < activeWorkers; i++) {
            final Worker worker = workerList[i];
            worker.executor.execute(() -> {
                try {
                    while (!stop.get()) {
                        Object task = queue.poll();
                        if (task == null) {
                            break;
                        }
                        String result = worker.evaluator.execute(task).toString();
                        completedTasks.incrementAndGet();
                        if (!"()".equals(result) && !"#f".equals(result)) {
                            collected.add(result);
                            if (maxAnswers > 0 && answerCount.incrementAndGet() >= maxAnswers) {
                                stop.set(true);
                                break;
                            }
                        }
                    }
                } catch (Throwable t) {
                    failure.compareAndSet(null, t);
                    stop.set(true);
                } finally {
                    done.countDown();
                }
            });
        }
        try {
            done.await();
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new RuntimeException("Interrupted while waiting for parallel miniKanren search", e);
        }
        rethrowIfPresent(failure.get());
        List<String> results = new ArrayList<>(collected);
        if (maxAnswers > 0 && results.size() > maxAnswers) {
            results = new ArrayList<>(results.subList(0, maxAnswers));
        }
        return new SearchResult(Collections.unmodifiableList(results), activeWorkers, completedTasks.get(), System.nanoTime() - start);
    }

    /**
     * Evaluates every task and returns results in exact input order, using multicore fan-out when
     * {@code tasks.size() >= DEFAULT_PARALLEL_THRESHOLD}.
     */
    public OrderedResult mapOrdered(List<?> tasks) {
        return mapOrdered(tasks, DEFAULT_PARALLEL_THRESHOLD);
    }

    /**
     * Evaluates every task and returns results in exact input order. Runs on worker 0 when
     * {@code tasks.size() < parallelThreshold} (avoiding unnecessary thread synchronization and
     * lazy context initialization), and distributes tasks across up to
     * {@code min(workers, tasks.size())} CPU cores otherwise.
     */
    public OrderedResult mapOrdered(List<?> tasks, int parallelThreshold) {
        long start = System.nanoTime();
        if (tasks.isEmpty()) {
            return new OrderedResult(List.of(), 0, System.nanoTime() - start);
        }
        int activeWorkers = recommendedWorkers(tasks.size(), parallelThreshold, workers);
        ensureWorkersInitialized(activeWorkers);
        String[] outputs = new String[tasks.size()];
        if (activeWorkers == 1) {
            try {
                workerList[0].executor.submit(() -> {
                    for (int i = 0; i < tasks.size(); i++) {
                        outputs[i] = workerList[0].evaluator.execute(tasks.get(i)).toString();
                    }
                }).get();
            } catch (Exception e) {
                throw unwrapExecutionException(e);
            }
            return new OrderedResult(Collections.unmodifiableList(Arrays.asList(outputs)), 1, System.nanoTime() - start);
        }

        AtomicInteger nextIndex = new AtomicInteger(0);
        AtomicReference<Throwable> failure = new AtomicReference<>();
        CountDownLatch done = new CountDownLatch(activeWorkers);
        for (int i = 0; i < activeWorkers; i++) {
            final Worker worker = workerList[i];
            worker.executor.execute(() -> {
                try {
                    while (failure.get() == null) {
                        int idx = nextIndex.getAndIncrement();
                        if (idx >= tasks.size()) {
                            break;
                        }
                        outputs[idx] = worker.evaluator.execute(tasks.get(idx)).toString();
                    }
                } catch (Throwable t) {
                    failure.compareAndSet(null, t);
                } finally {
                    done.countDown();
                }
            });
        }
        try {
            done.await();
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw new RuntimeException("Interrupted while waiting for ordered parallel miniKanren map", e);
        }
        rethrowIfPresent(failure.get());
        return new OrderedResult(Collections.unmodifiableList(Arrays.asList(outputs)), activeWorkers, System.nanoTime() - start);
    }

    private static SearchResult runSearchSingleWorker(Worker worker, List<?> tasks, int maxAnswers, long start) {
        List<String> collected = new ArrayList<>();
        AtomicInteger completedTasks = new AtomicInteger();
        try {
            worker.executor.submit(() -> {
                for (Object task : tasks) {
                    String result = worker.evaluator.execute(task).toString();
                    completedTasks.incrementAndGet();
                    if (!"()".equals(result) && !"#f".equals(result)) {
                        collected.add(result);
                        if (maxAnswers > 0 && collected.size() >= maxAnswers) {
                            break;
                        }
                    }
                }
            }).get();
        } catch (Exception e) {
            throw unwrapExecutionException(e);
        }
        return new SearchResult(Collections.unmodifiableList(collected), 1, completedTasks.get(), System.nanoTime() - start);
    }

    private static void rethrowIfPresent(Throwable err) {
        if (err != null) {
            if (err instanceof RuntimeException re) {
                throw re;
            }
            throw new RuntimeException(err);
        }
    }

    private static RuntimeException unwrapExecutionException(Exception e) {
        Throwable cause = e.getCause() != null ? e.getCause() : e;
        if (cause instanceof RuntimeException re) {
            return re;
        }
        return new RuntimeException(cause);
    }

    /**
     * Runs competing search branches in parallel with hard cancellation ({@code context.close(true)})
     * once {@code maxAnswers} solutions are found—preventing a diverging or slow sibling branch
     * from blocking completion.
     */
    public static SearchResult searchCancellable(String setupProgram, String handlerExpr, List<?> tasks, int maxAnswers, int requestedWorkers) {
        long start = System.nanoTime();
        if (tasks.isEmpty()) {
            return new SearchResult(List.of(), 0, 0, System.nanoTime() - start);
        }
        int activeWorkers = Math.max(1, Math.min(requestedWorkers, tasks.size()));
        ConcurrentLinkedQueue<Object> queue = new ConcurrentLinkedQueue<>(tasks);
        ConcurrentLinkedQueue<String> collected = new ConcurrentLinkedQueue<>();
        AtomicInteger answerCount = new AtomicInteger();
        AtomicInteger completedTasks = new AtomicInteger();
        AtomicBoolean stop = new AtomicBoolean(false);
        AtomicReference<Throwable> failure = new AtomicReference<>();
        Context[] contexts = new Context[activeWorkers];
        Source setup = Source.newBuilder(LANGUAGE, setupProgram + "\n" + handlerExpr, "parallel-kanren-cancel.scm").buildLiteral();

        ExecutorService exec = Executors.newFixedThreadPool(activeWorkers, r -> {
            Thread t = new Thread(r, "minikanren-cancel-worker");
            t.setDaemon(true);
            return t;
        });
        CountDownLatch done = new CountDownLatch(activeWorkers);
        for (int i = 0; i < activeWorkers; i++) {
            final int slot = i;
            exec.execute(() -> {
                Context ctx = Context.newBuilder(LANGUAGE).out(OutputStream.nullOutputStream()).err(OutputStream.nullOutputStream()).build();
                boolean registered = false;
                synchronized (contexts) {
                    if (!stop.get()) {
                        contexts[slot] = ctx;
                        registered = true;
                    }
                }
                if (!registered) {
                    ctx.close(true);
                    done.countDown();
                    return;
                }
                try {
                    Value evalFn = ctx.eval(setup);
                    while (!stop.get()) {
                        Object task = queue.poll();
                        if (task == null) {
                            break;
                        }
                        String result = evalFn.execute(task).toString();
                        completedTasks.incrementAndGet();
                        if (!"()".equals(result) && !"#f".equals(result)) {
                            collected.add(result);
                            if (maxAnswers > 0 && answerCount.incrementAndGet() >= maxAnswers) {
                                stopAndCancel(contexts, stop, slot);
                                break;
                            }
                        }
                    }
                } catch (PolyglotException e) {
                    if (!e.isCancelled() && !stop.get()) {
                        failure.compareAndSet(null, e);
                        stopAndCancel(contexts, stop, slot);
                    }
                } catch (Throwable t) {
                    if (!stop.get()) {
                        failure.compareAndSet(null, t);
                        stopAndCancel(contexts, stop, slot);
                    }
                } finally {
                    synchronized (contexts) {
                        contexts[slot] = null;
                    }
                    try {
                        ctx.close(true);
                    } catch (Throwable ignored) {
                        // Already cancelled by a sibling worker.
                    }
                    done.countDown();
                }
            });
        }
        try {
            done.await();
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            stopAndCancel(contexts, stop, -1);
            throw new RuntimeException("Interrupted during cancellable parallel search", e);
        } finally {
            exec.shutdownNow();
        }
        Throwable err = failure.get();
        if (err != null) {
            if (err instanceof RuntimeException re) {
                throw re;
            }
            throw new RuntimeException(err);
        }
        List<String> results = new ArrayList<>(collected);
        if (maxAnswers > 0 && results.size() > maxAnswers) {
            results = new ArrayList<>(results.subList(0, maxAnswers));
        }
        return new SearchResult(Collections.unmodifiableList(results), activeWorkers, completedTasks.get(), System.nanoTime() - start);
    }

    private static void stopAndCancel(Context[] contexts, AtomicBoolean stop, int exceptSlot) {
        List<Context> toCancel = new ArrayList<>();
        synchronized (contexts) {
            if (!stop.compareAndSet(false, true)) {
                return;
            }
            for (int j = 0; j < contexts.length; j++) {
                if (j != exceptSlot && contexts[j] != null) {
                    toCancel.add(contexts[j]);
                }
            }
        }
        for (Context other : toCancel) {
            try {
                other.close(true);
            } catch (Throwable ignored) {
                // Worker may already be closing.
            }
        }
    }

    private static void closeWorkers(Worker[] workers) {
        for (Worker w : workers) {
            if (w == null || w.executor == null) {
                continue;
            }
            try {
                w.executor.submit(() -> {
                    Context ctx = w.context;
                    if (ctx != null) {
                        ctx.close(true);
                    }
                }).get();
            } catch (Exception ignored) {
                // Best-effort cleanup.
            } finally {
                w.executor.shutdownNow();
            }
        }
    }

    @Override
    public void close() {
        closeWorkers(workerList);
    }

    /**
     * CLI benchmark comparing single-core vs. multi-core execution of reverse Rust queries on the
     * current JVM (Normal OpenJDK vs. GraalVM JIT).
     */
    public static void main(String[] args) throws IOException {
        int threads = Runtime.getRuntime().availableProcessors();
        int warmup = 2;
        int iters = 5;
        int batchSize = 128;
        Path rustFile = Path.of("examples/rust-minikanren/rust.scm");
        for (int i = 0; i < args.length; i++) {
            switch (args[i]) {
                case "--threads":
                    threads = Integer.parseInt(args[++i]);
                    break;
                case "--warmup":
                    warmup = Integer.parseInt(args[++i]);
                    break;
                case "--iters":
                    iters = Integer.parseInt(args[++i]);
                    break;
                case "--batch":
                    batchSize = Integer.parseInt(args[++i]);
                    break;
                case "--rust-file":
                    rustFile = Path.of(args[++i]);
                    break;
                default:
                    throw new IllegalArgumentException("Unknown option: " + args[i]);
            }
        }
        String rustProgram = Files.readString(rustFile, StandardCharsets.UTF_8);
        String benchDefs = """

                        (define bench-plan-source
                          "enum ProgramList { Bytes, Words, Strings }
                           impl ProgramList {
                             const COUNT: usize = 3;
                             const ALL: [ProgramList; 3] = [ProgramList::Bytes, ProgramList::Words, ProgramList::Strings];
                             const ELEMENT_SIZES: [usize; 3] = [1, 4, 16];
                             const fn element_size(self) -> usize { Self::ELEMENT_SIZES[self as usize] }
                           }
                           struct Header;
                           impl Header { const WORDS: usize = 66; }
                           struct Section { offset_in_bytes: u32, count: u32 }
                           enum EmitError { ProgramTooLarge { bytes: u64 }, }
                           const HEADER_SIZE_IN_BYTES: usize = Header::WORDS * 4;
                           struct SectionPlan { sections: [Section; ProgramList::COUNT], size_in_bytes: u32 }
                           fn plan_sections(totals: &ListCounts) -> Result<SectionPlan, EmitError> {
                             let mut offset = HEADER_SIZE_IN_BYTES as u64;
                             let starts = ProgramList::ALL.map(|list| {
                               let start = offset;
                               let size = totals[list as usize].saturating_mul(list.element_size() as u64);
                               offset = round_up(offset.saturating_add(size), 4);
                               start
                             });
                             offset = round_up(offset, 8);
                             let Ok(size_in_bytes) = u32::try_from(offset) else {
                               return Err(EmitError::ProgramTooLarge { bytes: offset });
                             };
                             let sections = ProgramList::ALL.map(|list| Section {
                               offset_in_bytes: u32::try_from(starts[list as usize])
                                 .expect(\\"a section starts before the end\\"),
                               count: totals[list as usize] as u32,
                             });
                             Ok(SectionPlan { sections, size_in_bytes })
                           }
                           fn round_up(offset: u64, alignment: u64) -> u64 {
                             offset.saturating_add(alignment - 1) / alignment * alignment
                           }
                           fn main() { plan_sections(&[_, 1, 0]) }")
                        (define bench-plan-ast (rust-parse bench-plan-source))
                        (define (bench-reverse-plan target-count)
                          (let* ((start1 (+ 264 (* 4 (quotient (+ target-count 3) 4))))
                                 (start2 (+ start1 4))
                                 (size (* 8 (quotient (+ start2 7) 8)))
                                 (target `(variant Result Ok
                                           ((record SectionPlan
                                             ((sections array
                                               (record Section ((offset_in_bytes . 264) (count . ,target-count)))
                                               (record Section ((offset_in_bytes . ,start1) (count . 1)))
                                               (record Section ((offset_in_bytes . ,start2) (count . 0))))
                                              (size_in_bytes . ,size)))))))
                            (run 1 (input) (rust-eval bench-plan-ast (list (cons #t input)) target))))
                        """;

        List<Integer> tasks = new ArrayList<>(batchSize);
        for (int i = 1; i <= batchSize; i++) {
            tasks.add(i);
        }

        long initStart = System.nanoTime();
        try (ParallelKanren engine = ParallelKanren.create(rustProgram + benchDefs, "bench-reverse-plan", threads)) {
            long initMs = (System.nanoTime() - initStart) / 1_000_000L;
            for (int w = 0; w < warmup; w++) {
                SearchResult r = engine.search(tasks, 0);
                if (r.answers().size() != batchSize) {
                    throw new IllegalStateException("Expected " + batchSize + " answers, got " + r.answers().size());
                }
            }
            long[] samplesMs = new long[iters];
            for (int it = 0; it < iters; it++) {
                SearchResult r = engine.search(tasks, 0);
                if (r.answers().size() != batchSize) {
                    throw new IllegalStateException("Expected " + batchSize + " answers, got " + r.answers().size());
                }
                samplesMs[it] = r.elapsedNanos() / 1_000_000L;
            }
            long[] sorted = samplesMs.clone();
            Arrays.sort(sorted);
            long median = sorted[sorted.length / 2];
            System.out.println(String.format(Locale.ROOT,
                            "vm=%s version=%s cpus=%d workers=%d batch=%d init_ms=%d median_ms=%d samples_ms=%s",
                            System.getProperty("java.vm.name"),
                            System.getProperty("java.runtime.version"),
                            Runtime.getRuntime().availableProcessors(),
                            threads, batchSize, initMs, median, Arrays.toString(samplesMs)));
        }
    }
}
