package scheme.test;

import static org.junit.Assert.assertEquals;

import org.junit.Test;

/** Exercises the integer operations used by Bun's AOT section layout. */
public class RustMiniKanrenAotTest extends RustMiniKanrenFixture {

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
    public void checkedIntegerConversionsYieldResults() {
        evaluate("(tuple 0 4294967295 -1 -1 0)", """
                        fn checked(n: i128) -> i128 {
                            match u32::try_from(n) {
                                Result::Ok(value) => value as i128,
                                Result::Err(_) => -1
                            }
                        }
                        fn main() {
                            let too_large = 4294967296;
                            (checked(0), checked(4294967295), checked(too_large), checked(-1),
                             too_large as u32)
                        }
                        """);
        evaluate("(tuple (variant Result Ok (-128)) (variant Result Err (TryFromIntError)) 1)", """
                        fn main() {
                            let mut calls = 0;
                            let accepted = i8::try_from(-128);
                            let rejected = i8::try_from({ calls = calls + 1; 128 });
                            (accepted, rejected, calls)
                        }
                        """);
    }

    @Test
    public void checkedSectionSizeCanReturnFromLetElse() {
        evaluate("(tuple (variant Result Ok (4294967295)) (variant Result Err (4294967296)))", """
                        fn section_limit(offset: u64) {
                            let Ok(size) = u32::try_from(offset) else { return Err(offset); };
                            Ok(size + 1)
                        }
                        fn main() { (section_limit(4294967294), section_limit(4294967296)) }
                        """);
    }

    @Test
    public void reversesArithmeticBoundsMutationsAndBunRoundUp() {
        assertEquals(41, query.execute("fn main() { let y = _ + 1; let z = y * 2; z - 4 }", 80).asInt());
        assertEquals(14, query.execute("fn main() { let mut x = _; x = x * 3; x = x + 6; x }", 48).asInt());
        assertEquals(14, query.execute("fn main() { let a = _ * 3; let b = u32::try_from(a).expect(\"ok\"); b - 2 }", 40).asInt());
        assertEquals(42, query.execute("fn main() { if _ == 42 { 1 } else { 0 } }", 1).asInt());
        assertEquals(41, query.execute("fn add1(x: u64) -> u64 { x + 1 } fn main() { add1(_) }", 42).asInt());
        assertEquals("#f", query.execute("fn add1(x: u64) -> u64 { x + 1 } fn main() { add1(_) }", 0).toString());
        assertEquals("((9) (10) (11) (12) (13) (14) (15) (16))",
                        inferAll.execute(BUN_ROUND_UP + "fn main() { round_up(_, 8) }", 16).toString());
        assertEquals("((0))",
                        inferAll.execute(BUN_ROUND_UP + "fn main() { round_up(_, 8) }", 0).toString());
    }
}
