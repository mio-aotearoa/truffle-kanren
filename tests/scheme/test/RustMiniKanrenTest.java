package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertTrue;

import org.junit.Test;

/** Forward and backward execution through Rust functions and operators. */
public class RustMiniKanrenTest extends RustMiniKanrenFixture {

    @Test
    public void recursionAndFalseComparisons() {
        evaluate("120", """
                        fn factorial(n: i32) -> i32 {
                            if n == 0 { 1 } else { n * factorial(n - 1) }
                        }
                        fn main() { factorial(5) }
                        """);
        evaluate("#f", "1 == 2");
        evaluate("42", "if 1 < 0 { 0 } else { 42 }");
    }

    @Test
    public void functionItemsAreVisibleThroughoutTheirScope() {
        evaluate("#t", """
                        fn main() { even(4) }
                        fn even(n: i32) -> bool {
                            if n == 0 { true } else { odd(n - 1) }
                        }
                        fn odd(n: i32) -> bool {
                            if n == 0 { false } else { even(n - 1) }
                        }
                        """);
        evaluate("42", """
                        fn main() {
                            let answer = first();
                            fn first() -> i32 { second() }
                            fn second() -> i32 { 42 }
                            answer
                        }
                        """);
    }

    @Test
    public void functionItemsAndClosuresHaveDistinctScopes() {
        evaluate("42", """
                        fn helper() -> i32 { 42 }
                        fn caller() -> i32 { helper() }
                        fn main() {
                            let helper = fn() { 99 };
                            caller()
                        }
                        """);
        evaluate("42", "fn main() { let x = 42; let closure = fn() { x }; closure() }");
        assertEquals("()", query.execute("""
                        fn main() {
                            let x = 42;
                            fn item() -> i32 { x }
                            item()
                        }
                        """).toString());
    }

    @Test
    public void infersInputThroughNamedHelper() {
        assertEquals(21, query.execute("""
                        fn main() { twice(_) }
                        fn twice(x: i32) -> i32 { x + x }
                        """, 42).asInt());
    }

    @Test
    public void booleanOperatorsShortCircuitAndRespectPrecedence() {
        evaluate("#f", "false && ([42][1] == 42)");
        evaluate("#t", "true || ([42][1] == 42)");
        evaluate("#t", "true || false && ([42][1] == 42)");
        assertTrue(query.execute("if !_ { 1 } else { 42 }", 42).asBoolean());
    }
}
