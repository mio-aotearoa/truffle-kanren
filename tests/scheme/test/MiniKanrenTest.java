package scheme.test;

import static org.junit.Assert.assertEquals;

import java.io.ByteArrayOutputStream;
import java.nio.charset.StandardCharsets;

import org.graalvm.polyglot.Context;
import org.junit.Test;

/**
 * The miniKanren engine: Java/Truffle unification, walking and reification, and the Scheme search
 * library {@code (minikanren)}. Under {@code //tests:unit_torture} these run with a capture and
 * resume at every non-tail call.
 */
public class MiniKanrenTest {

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
    public void equalityAndReification() {
        check("((5))", "(run 1 (q) (== q 5))");
        check("((_.0))", "(run 1 (q) (== q q))");
        check("((_.0 _.0))", "(run 1 (q r) (== q r))");
        check("((1 _.0))", "(run 1 (q r) (== q 1))");
        check("((1 2))", "(run* (x y) (== x 1) (== y 2))");
        check("((2))", "(run 1 (q) (== (list 1 q) (list 1 2)))");
        check("((2))", "(run 1 (q) (== '#(1 2) (vector 1 q)))");
        check("()", "(run* (q) (== q 1) (== q 2))");
        check("()", "(run 1 (q) (== q (list q)))");
    }

    @Test
    public void freshAndConde() {
        check("(((1 2)))", "(run 1 (q) (fresh (x y) (== x 1) (== y 2) (== q (list x y))))");
        check("((a) (b) (c))", "(run* (q) (conde ((== q 'a)) ((== q 'b)) ((== q 'c))))");
        check("((0) (1) (2))", "(run 3 (q) (letrec ((nats (lambda (n) (conde ((== q n)) ((nats (+ n 1))))))) (nats 0)))");
        check("()", "(run 0 (q) (== q 1))");
    }

    @Test
    public void relationalAppend() {
        check("(((1 2 3)))", """
                        (letrec ((appendo (lambda (x y z)
                                            (conde ((== x '()) (== y z))
                                                   ((fresh (a d l)
                                                      (== x (cons a d))
                                                      (== z (cons a l))
                                                      (appendo d y l)))))))
                          (run* (q) (appendo '(1 2) '(3) q)))""");
    }

    @Test
    public void backwardArithmeticRelation() {
        check("((21))", """
                        (let ((doubleo
                               (lambda (x y)
                                 (lambda (s)
                                   (let ((x (walk x s)) (y (walk y s)))
                                     (if (and (var? x) (integer? y) (even? y))
                                         (let ((s2 (unify x (/ y 2) s)))
                                           (if s2 (cons s2 (lambda () '())) '()))
                                         '()))))))
                          (run 1 (q) (doubleo q 42)))""");
    }

    @Test
    public void recordsAreTransparentTerms() {
        // SRFI 131's reduced syntax is R7RS-compatible for this explicit form. miniKanren treats
        // records of the same type as transparent terms, while Scheme's equal? remains
        // identity-based.
        String definition = "(define-record-type point (make-point x y) point? "
                        + "(x point-x) (y point-y))";
        check("((7))", "(let () " + definition
                        + " (run 1 (q) (fresh (p) (== p (make-point q 11)) (== q 7))))");
        check("((#<record point>))", "(let () " + definition
                        + " (run 1 (q) (== q (make-point 7 11))))");
        check("7", "(let () " + definition
                        + " (point-x (car (run 1 (q) (== q (make-point 7 11))))))");
        check("((7))", "(let () " + definition
                        + " (run 1 (q) (fresh (p) (== p (make-point 7 11)) "
                        + "(if (point? p) (== q (point-x p)) (== q 'wrong)))))");
        check("((7))", "(let () " + definition
                        + " (run 1 (q) (== (make-point q 11) (make-point 7 11))))");
        check("()", "(let () " + definition
                        + " (run 1 (q) (== q (make-point q 11))))");
        check("((#<record point>))", "(let () " + definition
                        + " (run 1 (q) (== q (make-point 1 2)) (== q (make-point 1 2))))");
        String other = "(define-record-type other (make-other x) other? (x other-x))";
        check("()", "(let () " + definition + other
                        + " (run* (q) (== q (make-point 1 2)) (== q (make-other 1))))");
    }
}
