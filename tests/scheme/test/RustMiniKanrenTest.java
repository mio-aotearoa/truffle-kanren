package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertThrows;
import static org.junit.Assert.assertTrue;

import org.graalvm.polyglot.PolyglotException;
import org.junit.Test;

/** Forward and backward execution through the checked-in relational Rust interpreter. */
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

    @Test
    public void matchCommitsToTheFirstMatchingArm() {
        evaluate("42", "match 1 { 1 => 42, _ => 99 }");
        assertEquals("()", query.execute("match 1 { 1 => 1 / 0, _ => 99 }").toString());
        assertEquals("#f", query.execute("match 1 { 1 => 42, _ => 99 }", 99).toString());
        assertEquals("#f", query.execute("match (1, _) { (1, x) => 42, _ => 99 }", 99).toString());
    }

    @Test
    public void matchInferenceChecksEarlierArms() {
        assertTrue(query.execute("match (if !_ { 1 } else { 2 }) { 1 => 1, _ => 99 }", 99).asBoolean());
        assertEquals(99, query.execute("match _ { 1 => 1, x => x }", 99).asInt());
        assertEquals("#f", query.execute("match _ { 1 => 1, _ => 99 }", 99).toString());
    }

    @Test
    public void commentsAreWhitespaceAndDivisionStillWorks() {
        evaluate("42", """
                        fn quotient() -> i32 {
                            // Delimiters in a line comment are inert: /*
                            84 /* outer /* nested */ still in outer */ / /**/ 2
                        }
                        fn main() { quotient() } // final comment
                        """.stripTrailing());
        PolyglotException error = assertThrows(PolyglotException.class, () -> query.execute("42 /* outer /* nested */"));
        assertTrue(error.getMessage(), error.getMessage().contains("rust: unterminated block comment"));
    }

    @Test
    public void rustStringsKeepCommentDelimitersAndDecodeEscapes() {
        evaluate("\"// café /* text */\"", """
                        /* comment */ "// café /* text */" // comment
                        """);
        evaluate("\"line\\n\\t\\r\\x00;\\\"'\\\\\"", """
                        "line\\n\\t\\r\\0\\"\\'\\\\"
                        """);
        evaluate("\"line\\nnext\"", "\"line\r\nnext\"");
        PolyglotException escape = assertThrows(PolyglotException.class, () -> query.execute("\"\\q\""));
        assertTrue(escape.getMessage(), escape.getMessage().contains("rust: unsupported string escape"));
        PolyglotException unfinished = assertThrows(PolyglotException.class, () -> query.execute("\"unfinished"));
        assertTrue(unfinished.getMessage(), unfinished.getMessage().contains("rust: unterminated string literal"));
    }

    @Test
    public void resultExpectEvaluatesReceiverThenMessageBeforeUnwrapping() {
        evaluate("(tuple 42 2)", """
                        fn main() {
                            let mut offset = 0;
                            let value = u32::try_from({ offset = offset + 1; 42 }).expect({
                                offset = offset * 2;
                                "a section starts before the end"
                            });
                            (value, offset)
                        }
                        """);
        assertEquals(42, query.execute("Result::Ok(_).expect(\"message\")", 42).asInt());
        assertEquals("()", query.execute("u32::try_from(-1).expect(\"out of range\")").toString());
        assertEquals("()", query.execute("Result::Err(0).expect(\"error\")").toString());
        assertEquals("()", query.execute("Result::Ok(42).expect(0)").toString());
        assertEquals("()", query.execute("Result::Ok(42).expect({ 1 / 0; \"message\" })").toString());
    }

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
    public void fieldlessEnumCastsUseTheConstructorsLexicalScope() {
        evaluate("(tuple (tuple 1 42) 254 -1 1 0)", """
                        enum Kind { Zero, First, Negative = -2, Next, Wide = 257 }
                        enum EmptyTuple { Empty(), Unit }
                        fn main() {
                            let outer = Kind::First;
                            let pair = {
                                fn make() -> Kind { Kind::First }
                                let local = make();
                                enum Kind { First = 42 }
                                (outer as usize, local as usize)
                            };
                            let narrow = match Kind::Wide { Kind::Wide => Kind::Wide as u8, _ => 99 };
                            (pair, Kind::Negative as u8, Kind::Next as i16, narrow, EmptyTuple::Empty() as u8)
                        }
                        """);
    }

    @Test
    public void rejectsUnsupportedEnumCastsAndDuplicateDiscriminants() {
        assertEquals("()", query.execute("enum Mixed { Unit, Data(i32) } fn main() { Mixed::Unit as usize }").toString());
        assertEquals("()", query.execute("enum Mixed { Unit, Data(i32) } fn main() { Mixed::Data(42) as usize }").toString());
        PolyglotException error = assertThrows(PolyglotException.class,
                        () -> query.execute("enum Collision { First, Second = 0 } fn main() { 42 }"));
        assertTrue(error.getMessage(), error.getMessage().contains("rust: duplicate enum discriminant"));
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
