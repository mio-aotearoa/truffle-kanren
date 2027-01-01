package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;

import org.graalvm.polyglot.Context;
import org.graalvm.polyglot.Source;
import org.graalvm.polyglot.Value;
import org.junit.AfterClass;
import org.junit.BeforeClass;
import org.junit.Test;

/** Forward and backward execution through the checked-in relational Rust interpreter. */
public class RustMiniKanrenTest {

    // Bun's AOT emitter layout.rs, lines 158–160 at 8d5672c5529049f1a9a3453d07e6cd6a1564abc7.
    private static final String BUN_ROUND_UP = """
                    fn round_up(offset: u64, alignment: u64) -> u64 {
                        offset.saturating_add(alignment - 1) / alignment * alignment
                    }
                    """;

    private static Context context;
    private static Value query;

    @BeforeClass
    public static void loadExample() throws IOException {
        String program;
        try (InputStream resource = RustMiniKanrenTest.class.getResourceAsStream("/rust-minikanren/rust.scm")) {
            assertNotNull("rust-minikanren/rust.scm", resource);
            program = new String(resource.readAllBytes(), StandardCharsets.UTF_8);
        }
        context = Context.newBuilder("scheme").out(OutputStream.nullOutputStream()).build();
        // A raw answer distinguishes the boolean #f from an evaluation with no solution.
        query = context.eval(Source.newBuilder("scheme", program + """

                        (lambda (source . output)
                          (if (null? output)
                              (run 1 (result) (rust-eval (rust-parse source) '() result))
                              (rust-infer-source-input source (car output))))
                        """, "rust.scm").buildLiteral());
    }

    @AfterClass
    public static void closeContext() {
        if (context != null) {
            context.close();
        }
    }

    private static void evaluate(String expected, String source) {
        assertEquals(source, "((" + expected + "))", query.execute(source).toString());
    }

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
    public void bunAotSectionAlignment() {
        evaluate("(tuple 16 16 0 24 18446744073709551608)", BUN_ROUND_UP + """
                        fn main() {
                            (round_up(13, 4), round_up(16, 8), round_up(0, 8),
                             round_up(17, 8), round_up(18446744073709551615, 8))
                        }
                        """);
        assertEquals("()", query.execute(BUN_ROUND_UP + "fn main() { round_up(13, 0) }").toString());
        assertEquals("()", query.execute(BUN_ROUND_UP + "fn main() { round_up(18446744073709551616, 8) }").toString());
        evaluate("-2", "-7 / 3");
    }

    @Test
    public void bunAotSectionSizeScalars() {
        // Isolate the cast, index, and saturating product from plan_sections in Bun's layout.rs.
        evaluate("(tuple 103079215128 1 18446744073709551615 0)", """
                        fn section_bytes(count: u64, element_size: u32) -> u64 {
                            count.saturating_mul(element_size as u64)
                        }
                        fn main() {
                            let count = [7, 4294967297][1 as usize];
                            (section_bytes(count, 24), count as u32,
                             section_bytes(18446744073709551615, 2),
                             section_bytes(18446744073709551615, 0))
                        }
                        """);
        evaluate("(tuple 18446744073709551615 2 -1 -1 4294967300)", """
                        fn cast_cases(signed: i32, wide: u64, largest: u64, byte: u16) {
                            (-signed as u64, wide as u32 / 2, byte as i8 as i16,
                             largest as isize, wide as usize)
                        }
                        fn main() { cast_cases(1, 4294967300, 18446744073709551615, 255) }
                        """);
        assertEquals(41, query.execute("_ + (4294967297 as u32)", 42).asInt());
    }

    @Test
    public void bunAotArrayMapWithImmutableCaptures() {
        // Use the section size and alignment operations with a fixed starting offset.
        evaluate("(tuple (array 103079215144 88 136) 103079215144 42)", BUN_ROUND_UP + """
                        fn aligned_sections(offset: u64, element_size: u32) {
                            let totals = [3, 5, 4294967297];
                            let counts = [2, 0, 1].map(|list| totals[list as usize]);
                            let starts = counts.map(|count: u64| {
                                let size = count.saturating_mul(element_size as u64);
                                round_up(offset.saturating_add(size), 4)
                            });
                            let first = || starts[0];
                            let subtract = |a, b,| -> i32 { a - b };
                            (starts, first(), subtract(45, 3))
                        }
                        fn main() { aligned_sections(16, 24) }
                        """);
        evaluate("(array)", "[].map(|x: i32| x + 1)");
        Value mapped = context.eval("scheme", "(import (scheme base)) '(array 42 4)");
        assertEquals(21, query.execute("[_, 2].map(|x| x + x)", mapped).asInt());
    }
}
