package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertThrows;
import static org.junit.Assert.assertTrue;

import org.graalvm.polyglot.PolyglotException;
import org.junit.Test;

/** Exercises Rust comments, string literals, and Result.expect messages. */
public class RustMiniKanrenStringTest extends RustMiniKanrenFixture {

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
}
