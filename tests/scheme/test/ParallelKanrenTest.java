package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertTrue;

import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.junit.Test;

import scheme.launcher.ParallelKanren;

/** Verifies multi-core parallel miniKanren search, early cancellation, and reverse Rust sharding. */
public class ParallelKanrenTest {

    @Test
    public void runsOnGraalVmOptimizingRuntime() {
        String runtimeVersion = System.getProperty("java.runtime.version", "");
        assertTrue("Expected GraalVM JVMCI runtime, got: " + runtimeVersion,
                        runtimeVersion.contains("jvmci"));
    }

    @Test
    public void distributesBranchesAcrossWorkerContextsAndCollectsAllAnswers() {
        String setup = """
                        (import (scheme base) (minikanren))
                        (define (solve-branch n)
                          (run* (q)
                            (fresh (x)
                              (== x (* n 2))
                              (== q (+ (* n 2) 1)))))
                        """;
        List<Integer> tasks = List.of(1, 2, 3, 4, 5, 6, 7, 8);
        try (ParallelKanren pool = ParallelKanren.create(setup, "solve-branch", 4)) {
            ParallelKanren.SearchResult result = pool.search(tasks, 0);
            assertEquals(4, result.workers());
            assertEquals(8, result.tasksCompleted());
            assertEquals(Set.of("((3))", "((5))", "((7))", "((9))", "((11))", "((13))", "((15))", "((17))"),
                            new HashSet<>(result.answers()));
        }
    }

    @Test
    public void cancelsDivergingSiblingBranchWhenFirstAnswerArrives() {
        String setup = """
                        (import (scheme base) (minikanren))
                        (define (run-branch branch-id)
                          (if (= branch-id 0)
                              (let loop ((n 0)) (loop (+ n 1)))
                              (run 1 (q) (== q 42))))
                        """;
        ParallelKanren.SearchResult result = ParallelKanren.searchCancellable(setup, "run-branch", List.of(0, 1), 1, 2);
        assertEquals(List.of("((42))"), result.answers());
    }

    @Test
    public void runsReverseRustQueriesInParallelAcrossWorkers() throws IOException {
        String rustProgram;
        try (InputStream resource = ParallelKanrenTest.class.getResourceAsStream("/rust-minikanren/rust.scm")) {
            rustProgram = new String(resource.readAllBytes(), StandardCharsets.UTF_8);
        }
        String handler = """
                        (lambda (target)
                          (rust-infer-source-input
                            "fn main() { let mut x = _; x = x * 2; x = x + 4; x }"
                            target))
                        """;
        List<Integer> targets = new ArrayList<>();
        Set<String> expected = new HashSet<>();
        for (int i = 1; i <= 12; i++) {
            targets.add(i * 2 + 4);
            expected.add(Integer.toString(i));
        }
        int workers = Math.min(4, Runtime.getRuntime().availableProcessors());
        try (ParallelKanren pool = ParallelKanren.create(rustProgram, handler, workers)) {
            ParallelKanren.SearchResult result = pool.search(targets, 0);
            assertEquals(expected, new HashSet<>(result.answers()));
            assertTrue(result.tasksCompleted() == 12);
        }
    }

    @Test
    public void lazyPoolStaysSingleCoreBelowThresholdAndScalesUpWhenBeneficial() {
        String setup = """
                        (import (scheme base) (minikanren))
                        (define (double-plus-one n)
                          (run 1 (q) (== q (+ (* n 2) 1))))
                        """;
        int maxWorkers = Math.min(4, Runtime.getRuntime().availableProcessors());
        try (ParallelKanren pool = ParallelKanren.createLazy(setup, "double-plus-one", maxWorkers)) {
            assertEquals(1, pool.initializedWorkers());

            // Below threshold: runs on worker 0 without spinning up extra contexts.
            ParallelKanren.OrderedResult single = pool.mapOrdered(List.of(10), 2);
            assertEquals(1, single.workersUsed());
            assertEquals(1, pool.initializedWorkers());
            assertEquals(List.of("((21))"), single.results());

            // Above threshold: fans out across cores while preserving exact input order.
            List<Integer> batch = List.of(1, 2, 3, 4, 5, 6, 7, 8);
            ParallelKanren.OrderedResult multi = pool.mapOrdered(batch, 2);
            assertEquals(maxWorkers, multi.workersUsed());
            assertEquals(maxWorkers, pool.initializedWorkers());
            assertEquals(List.of("((3))", "((5))", "((7))", "((9))", "((11))", "((13))", "((15))", "((17))"),
                            multi.results());
        }
    }
}
