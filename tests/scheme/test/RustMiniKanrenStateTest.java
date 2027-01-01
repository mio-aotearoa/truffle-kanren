package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertThrows;
import static org.junit.Assert.assertTrue;

import org.graalvm.polyglot.PolyglotException;
import org.junit.Test;

/** Exercises local assignment, constants, and inherent method scope. */
public class RustMiniKanrenStateTest extends RustMiniKanrenFixture {

    @Test
    public void assignmentsRespectLexicalLocations() {
        evaluate("(tuple 21 42)", """
                        fn main() {
                            let mut x = 20;
                            let mut increment = || { x = x + 1; x };
                            let x = 42;
                            (increment(), x)
                        }
                        """);
        assertEquals("()", query.execute("fn main() { let mut x = 1; let x = 2; x = 3; x }").toString());
    }

    @Test
    public void assignmentStoresAreBranchLocal() {
        assertEquals("((#t 11) (#f 12))", branches.execute("""
                        fn main() {
                            let mut x = 10;
                            if _ { x = x + 1; } else { x = x + 2; };
                            x
                        }
                        """).toString());
    }

    @Test
    public void constantsResolveInTheDeclarationScope() {
        evaluate("(tuple 42 100)", """
                        const BIAS: i32 = 2;
                        struct S;
                        impl S { const VALUE: i32 = BIAS; }
                        impl S { const VALUES: [i32; 2] = [40, S::VALUE]; }
                        fn main() {
                            const BIAS: i32 = 100;
                            const RESULT: i32 = S::VALUES[0] + S::VALUES[1];
                            (RESULT, BIAS)
                        }
                        """);
        assertEquals("()", query.execute("fn main() { let x = 42; const VALUE: i32 = x; VALUE }").toString());
        assertEquals("()", query.execute("const BAD: [u8; 2] = [1]; fn main() { BAD }").toString());
        PolyglotException cycle = assertThrows(PolyglotException.class,
                        () -> query.execute("const A: i32 = B; const B: i32 = A; fn main() { A }"));
        assertTrue(cycle.getMessage(), cycle.getMessage().contains("rust: cyclic constant initializer"));
        PolyglotException error = assertThrows(PolyglotException.class,
                        () -> query.execute("struct S; impl S { fn value() -> i32 { 42 } } fn main() { 1 }"));
        assertTrue(error.getMessage(), error.getMessage().contains("rust: expected by-value self receiver"));
    }

    @Test
    public void inherentMethodsUseTheDeclarationScopeAndCallerStore() {
        evaluate("(tuple 42 1)", """
                        const BIAS: u64 = 2;
                        struct S { amount: u64 }
                        impl S {
                            const BIAS: u64 = BIAS;
                            fn add(self, x: u64) -> u64 { self.amount + x + Self::BIAS }
                        }
                        fn main() {
                            const BIAS: u64 = 999;
                            let mut step = 0;
                            let mut tick = || { step = step + 1; step };
                            let result = S { amount: 39 }.add(tick());
                            (result, step)
                        }
                        """);
    }

    @Test
    public void inherentMethodsRejectAmbiguousReceiverTypes() {
        PolyglotException error = assertThrows(PolyglotException.class, () -> query.execute("""
                        fn main() {
                            let outer = {
                                struct S { value: i32 }
                                impl S { fn size(self) -> i32 { self.value } }
                                S { value: 1 }
                            };
                            {
                                struct S { value: i32 }
                                impl S { fn size(self) -> i32 { 99 } }
                                outer.size()
                            }
                        }
                        """));
        assertTrue(error.getMessage(), error.getMessage().contains("rust: ambiguous receiver type"));
    }
}
