package scheme.test;

import static org.junit.Assert.assertEquals;

import java.io.ByteArrayOutputStream;
import java.nio.charset.StandardCharsets;

import org.graalvm.polyglot.Context;
import org.junit.Test;

/**
 * The miniKanren engine's extensions from the recent workshops: fair n-ary disjunction
 * (concurrentKanren's disj_conc), short-circuit conjunction (conj_sce), and the set and
 * association-list data structures of set-Kanren (Beyond Cons) as ordinary R7RS vectors.
 */
public class MiniKanrenExtensionsTest {

    private static final String SCHEME = "scheme";
    private static final String HEADER = "(import (scheme base) (scheme write) (minikanren))\n";

    private static String run(String program) {
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        try (Context context = Context.newBuilder(SCHEME).out(out).build()) {
            context.eval(SCHEME, HEADER + program);
        }
        return out.toString(StandardCharsets.UTF_8);
    }

    private static void check(String expected, String expr) {
        assertEquals(expr, expected, run("(write " + expr + ")"));
    }

    @Test
    public void fairDisjunctionAndShortCircuitConjunction() {
        check("((0) (1) (2))",
                        "(run 3 (q) (letrec ((nats (lambda (n) (conde ((== q n)) ((nats (+ n 1))))))) (nats 0)))");
        check("((a) (b) (c))", "(run* (q) (conde ((== q 'a)) ((== q 'b)) ((== q 'c))))");
        check("((5) (6) (5) (5) (5) (5))",
                        "(run 6 (q) (letrec ((fives (lambda (s) ((disj (== q 5) fives) s)))) (disj-conc fives (== q 6))))");
        check("((5) (5) (6) (5) (5) (5))",
                        "(run 6 (q) (letrec ((fives (lambda (s) ((disj (== q 5) fives) s)))) (disj-conc fives fives (== q 6))))");
        check("()", "(run 1 (q) (conj-sce (lambda (s) (error \"g1 ran\")) (== 1 2)))");
        check("((1))", "(run 1 (q) (conj-sce (== q 1) (== q 1)))");
    }

    @Test
    public void setsAndExtensionalUnification() {
        check("#t", "(set=? (set 1 2) (set 2 1 2))");
        check("#t", "(set-member? 2 (set 1 2))");
        check("#f", "(set-member? 3 (set 1 2))");
        check("((#(set (1 2))))", "(run 1 (q) (== q (set 1 2)))");
        check("((_.0))", "(run 1 (q) (== (set 1 2) (set 2 1 2)))");
        check("()", "(run 1 (q) (== (set 1 2) (set 1 3)))");
        check("((1) (2))", "(run* (q) (ino q (set 1 2)))");
        check("()", "(run* (q) (ino 3 (set 1 2)))");
        check("((_.0))", "(run* (q) (!ino 3 (set 1 2)))");
    }

    @Test
    public void setConstraints() {
        check("((_.0))", "(run* (q) (disjo (set 1 2) (set 3 4)))");
        check("()", "(run* (q) (disjo (set 1 2) (set 2 4)))");
        check("((_.0))", "(run* (q) (!disjo (set 1 2) (set 2 3)))");
        check("((_.0))", "(run* (q) (uniono (set 1 2) (set 2 3) (set 1 2 3)))");
        check("((#(set (1 2 3))))", "(run* (q) (uniono (set 1 2) (set 3) q))");
        check("((_.0))", "(run* (q) (union+o (set 1 2) (set 3) (set 1 2 3)))");
        check("((_.0))", "(run* (q) (subseteqo (set 1) (set 1 2)))");
        check("()", "(run* (q) (subseteqo (set 1 3) (set 1 2)))");
        check("((_.0))", "(run* (q) (subseto (set 1) (set 1 2)))");
        check("((_.0))", "(run* (q) (subtracto (set 1 2 3) (set 2) (set 1 3)))");
        check("((_.0))", "(run* (q) (!uniono (set 1) (set 2) (set 3)))");
        check("((_.0))", "(run* (q) (seto q))");
        check("()", "(run* (q) (seto 5))");
    }

    @Test
    public void associationListConstraints() {
        check("((_.0))", "(run* (q) (listo '(1 2 3)))");
        check("()", "(run* (q) (listo '(1 . 2)))");
        check("((2))", "(run 1 (q) (lookupo 'b '((a . 1) (b . 2)) q))");
        check("()", "(run* (q) (lookupo 'c '((a . 1) (b . 2)) q))");
        check("((_.0))", "(run* (q) (freeo 'c '((a . 1) (b . 2))))");
        check("()", "(run* (q) (freeo 'a '((a . 1) (b . 2))))");
    }

    @Test
    public void recordsRetainIdentityInSetAndAssociationListChecks() {
        check("(((_.0)) () () ((42)) ())", """
                        (let ()
                          (define-record-type point (make-point x y) point?
                            (x point-x) (y point-y))
                          (let ((p (make-point 7 11)))
                            (list (run* (q) (== (set p) (set p)))
                                  (run* (q) (!ino p (set p)))
                                  (run* (q) (freeo p (list (cons p 42))))
                                  (run* (q) (lookupo p (list (cons p 42) (cons p 43)) q))
                                  (run* (q) (== (set p) (set (make-point 7 11)))))))""");
    }

    @Test
    public void setAndAlistConstraintsSuspendUntilBound() {
        check("(() ((3)) ((#(set (1 2)) #(set (3 4)))) ((#(set (1)) #(set (2)) #(set (1 2)))))", """
                        (list (run* (q) (seto q) (== q 5))
                              (run* (q) (!ino q (set 1 2)) (conde ((== q 1)) ((== q 2)) ((== q 3))))
                              (run* (a b)
                                (disjo a b)
                                (== a (set 1 2))
                                (conde ((== b (set 2 3))) ((== b (set 3 4)))))
                              (run* (a b c)
                                (uniono a b c)
                                (== c (set 1 2))
                                (== a (set 1))))""");
    }

    @Test
    public void pruneAndBankDeduplicateObservationallyEquivalentAnswers() {
        check("(((a 1) (c 2)) (((zero) 0) ((one) 1) ((add (one) (one)) 2)))", """
                        (let ()
                          (defrel/bank (expr-banko expr val)
                            (lambda (tuple) (cadr tuple))
                            (conde
                              ((== expr '(zero)) (== val 0))
                              ((== expr '(add (zero) (zero))) (== val 0))
                              ((== expr '(one)) (== val 1))
                              ((== expr '(add (one) (zero))) (== val 1))
                              ((== expr '(add (one) (one))) (== val 2))))
                          (list (run* (tag n)
                                  (prune (lambda (s) (walk n s))
                                         (conde
                                           ((== tag 'a) (== n 1))
                                           ((== tag 'b) (== n 1))
                                           ((== tag 'c) (== n 2)))))
                                (run* (e v) (expr-banko e v))))""");
    }
}
