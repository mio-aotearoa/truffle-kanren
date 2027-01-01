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
    public void disequalityChecksLaterBindingsAndAliases() {
        check("(((6)) ((6)) () ((6)) ((6)) ())", """
                        (list (run* (q) (=/= q 5) (conde ((== q 5)) ((== q 6))))
                              (run* (q) (conde ((== q 5)) ((== q 6))) (=/= q 5))
                              (run* (q) (=/= q q))
                              (run* (q) (=/= q (list q)) (== q 6))
                              (run* (q)
                                (fresh (x y)
                                  (=/= x 5)
                                  (== x y)
                                  (== q y)
                                  (conde ((== q 5)) ((== q 6)))))
                              (run* (q)
                                (=/= q 5)
                                (lambda (s)
                                  (let ((next (unify q 5 s)))
                                    (if next (cons next (lambda () '())) '())))))""");
    }

    @Test
    public void disequalityKeepsJointBindingsAndIsolatesBranches() {
        check("(((1 3)) ((5) (6)))", """
                        (list (run* (x y)
                                (=/= (cons x y) '(1 . 2))
                                (== x 1)
                                (conde ((== y 2)) ((== y 3))))
                              (run* (q)
                                (conde ((=/= q 5) (== q 5))
                                       ((== q 5))
                                       ((=/= q 5) (== q 6)))))""");
    }

    @Test
    public void disequalityReifiesRelevantResidualsWithSharedVariableNames() {
        check("(((_.0 _.1 (=/= ((_.0 _.1))))) ((_.0 _.1 (=/= ((_.0 1) (_.1 2))))) " + "((1 _.0 (=/= ((_.0 2))))) ((_.0)) ((2 _.0)) ((_.0 _.0)) ((_.0 (=/= ((_.0 1)) ((_.0 2))))))", """
                        (list (run* (x y) (=/= x y))
                              (run* (x y) (=/= (cons x y) '(1 . 2)))
                              (run* (x y) (=/= (cons x y) '(1 . 2)) (== x 1))
                              (run* (q) (fresh (hidden) (=/= q hidden)))
                              (run* (x y) (=/= x (list y)) (== x 2))
                              (run* (x y) (=/= 1 2))
                              (run 1 (q) (=/= q 1) (=/= q 2)))""");
    }

    @Test
    public void treeDisequalityRejectsSetTermsAndPreservesOrdinarySetGoals() {
        check("(rejected rejected rejected rejected ((_.0 #(set (1 2)) (=/= ((_.0 5))))) () ((_.0 (=/= ((_.0 7))))))", """
                        (let ()
                          (define-record-type item (make-item value) item? (value item-value))
                          (define (check-domain thunk)
                            (guard (e ((error-object? e) 'rejected)) (thunk)))
                          (let ((cycle (cons 1 '())))
                            (set-cdr! cycle cycle)
                            (list (check-domain (lambda () (run* (q) (=/= q (list (set 1))))))
                                  (check-domain (lambda () (run* (q) (=/= q 1) (== q (set 2)))))
                                  (check-domain
                                    (lambda ()
                                      (run* (q)
                                        (fresh (tag)
                                          (=/= q (vector tag '(1)))
                                          (== tag 'set)))))
                                  (check-domain (lambda () (run* (q) (=/= q cycle))))
                                  (run* (q s) (=/= q 5) (== s (set 1 2)))
                                  (run* (q) (=/= (make-item 7) (make-item 7)))
                                  (run* (q) (=/= (make-item q) (make-item 7))))))""");
    }

    @Test
    public void recordsAreTransparentTerms() {
        // SRFI 131's reduced syntax is R7RS-compatible for this explicit form. miniKanren treats
        // records of the same type as transparent terms, while Scheme's equal? remains
        // identity-based.
        String definition = "(define-record-type point (make-point x y) point? " + "(x point-x) (y point-y))";
        check("((7))", "(let () " + definition + " (run 1 (q) (fresh (p) (== p (make-point q 11)) (== q 7))))");
        check("((#<record point>))", "(let () " + definition + " (run 1 (q) (== q (make-point 7 11))))");
        check("7", "(let () " + definition + " (point-x (caar (run 1 (q) (== q (make-point 7 11))))))");
        check("((7))", "(let () " + definition + " (run 1 (q) (fresh (p) (== p (make-point 7 11)) " + "(lambda (s) (let ((record (walk p s))) " +
                        "((if (point? record) (== q (point-x record)) (== q 'wrong)) s))))))");
        check("((7))", "(let () " + definition + " (run 1 (q) (== (make-point q 11) (make-point 7 11))))");
        check("()", "(let () " + definition + " (run 1 (q) (== q (make-point q 11))))");
        check("((#<record point>))", "(let () " + definition + " (run 1 (q) (== q (make-point 1 2)) (== q (make-point 1 2))))");
        String other = "(define-record-type other (make-other x) other? (x other-x))";
        check("()", "(let () " + definition + other + " (run* (q) (== q (make-point 1 2)) (== q (make-other 1))))");
    }

    @Test
    public void persistentSubstitutionsScaleAndAcceptManualAlists() {
        check("(99 ((1) (2)))", """
                        (list (caar (run 1 (q)
                                      (letrec ((bind-chain
                                                (lambda (n var)
                                                  (if (= n 0)
                                                      (== var 99)
                                                      (fresh (next)
                                                        (== var next)
                                                        (bind-chain (- n 1) next))))))
                                        (bind-chain 120 q))))
                              (run* (q)
                                (conde ((== q 1)) ((== q 2)))
                                (lambda (s)
                                  (let ((v (walk q s)))
                                    (if (integer? v) (cons s (lambda () '())) '())))))""");
        check("42", "(let ((a #f)) (run 1 (x) (lambda (s) (set! a x) (cons s (lambda () '())))) (walk a (list (cons a 42))))");
    }

    @Test
    public void delayedGoalsWakeOnUnificationChainAndPrune() {
        check("(((39)) () ((3)))", """
                        (let ()
                          (define (add-consto x k r)
                            (letrec ((check
                                      (lambda (s)
                                        (let ((vx (walk x s)) (vr (walk r s)))
                                          (cond
                                            ((integer? vx) ((== r (+ vx k)) s))
                                            ((integer? vr) ((== x (- vr k)) s))
                                            ((and (var? vx) (var? vr))
                                             ((delay-goal (list vx vr) check) s))
                                            (else '()))))))
                              check))
                          (define (positiveo x)
                            (letrec ((check
                                      (lambda (s)
                                        (let ((vx (walk x s)))
                                          (cond
                                            ((and (integer? vx) (> vx 0)) (cons s (lambda () '())))
                                            ((var? vx) ((delay-goal (list vx) check) s))
                                            (else '()))))))
                              check))
                          (list (run* (x)
                                  (fresh (y z)
                                    (add-consto x 1 y)
                                    (add-consto y 2 z)
                                    (== z 42)))
                                (run* (x)
                                  (positiveo x)
                                  (add-consto x 5 2))
                                (run* (x)
                                  (positiveo x)
                                  (conde ((== x -1)) ((== x 0)) ((== x 3))))))""");
    }
}
