package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertThrows;
import static org.junit.Assert.assertTrue;

import org.graalvm.polyglot.PolyglotException;
import org.junit.Test;

/** Exercises match ordering, enum casts, and named fields. */
public class RustMiniKanrenPatternTest extends RustMiniKanrenFixture {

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
    public void namedVariantFieldsPreserveLabelsAndEvaluationOrder() {
        evaluate("(tuple 4294967296 21 3 2)", """
                        enum EmitError {
                            ProgramTooLarge { bytes: u64 },
                            Other { first: i32, last: i32 },
                            Unknown,
                        }
                        struct SectionPlan { sections: i32, size_in_bytes: i32 }
                        fn oversized(offset: u64) -> EmitError {
                            EmitError::ProgramTooLarge { bytes: offset }
                        }
                        fn main() {
                            let bytes = match oversized(4294967296) {
                                EmitError::ProgramTooLarge { bytes } => bytes,
                                _ => 0,
                            };
                            let mut count = 0;
                            let error = EmitError::Other {
                                last: { count = count + 1; count },
                                first: { count = count + 1; count },
                            };
                            let sections = match error {
                                EmitError::Other { first, last: end } => first * 10 + end,
                                _ => 0,
                            };
                            let adjust = match EmitError::Unknown {
                                EmitError::Unknown => true,
                                _ => false,
                            };
                            let adjusted_size = sections - 18;
                            let size_in_bytes = if adjust { adjusted_size } else { 0 };
                            let plan = SectionPlan { sections, size_in_bytes };
                            (bytes, plan.sections, plan.size_in_bytes, count)
                        }
                        """);
        assertEquals(40, query.execute("""
                        enum Reply { Pair { first: i32, second: i32 } }
                        fn main() {
                            match (Reply::Pair { second: 2, first: _ }) {
                                Reply::Pair { second: 2, first } => first + 2,
                                _ => 0,
                            }
                        }
                        """, 42).asInt());
    }
}
