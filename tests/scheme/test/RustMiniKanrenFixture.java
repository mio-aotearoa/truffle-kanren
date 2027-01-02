package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNotNull;

import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;

import org.graalvm.polyglot.Context;
import org.graalvm.polyglot.Source;
import org.graalvm.polyglot.Value;
import org.junit.AfterClass;
import org.junit.BeforeClass;

/** Loads the checked-in interpreter once for each Rust test class. */
public abstract class RustMiniKanrenFixture {

    // Bun's AOT emitter layout.rs, lines 158–160 at 8d5672c5529049f1a9a3453d07e6cd6a1564abc7.
    static final String BUN_ROUND_UP = """
                    fn round_up(offset: u64, alignment: u64) -> u64 {
                        offset.saturating_add(alignment - 1) / alignment * alignment
                    }
                    """;

    static Context context;
    static Value query;
    static Value branches;
    static Value inferAll;
    static Value inferDatum;
    static Value inferDatumAll;

    @BeforeClass
    public static void loadExample() throws IOException {
        String program;
        try (InputStream resource = RustMiniKanrenFixture.class.getResourceAsStream("/rust-minikanren/rust.scm")) {
            assertNotNull("rust-minikanren/rust.scm", resource);
            program = new String(resource.readAllBytes(), StandardCharsets.UTF_8);
        }
        context = Context.newBuilder("scheme").out(OutputStream.nullOutputStream()).build();
        // A raw answer distinguishes the boolean #f from an evaluation with no solution.
        Value queries = context.eval(Source.newBuilder("scheme", program + """

                        (vector
                          (lambda (source . output)
                            (if (null? output)
                                (run 1 (result) (rust-eval (rust-parse source) '() result))
                                (rust-infer-source-input source (car output))))
                          (lambda (source)
                            (run 2 (input result)
                              (rust-eval (rust-parse source) (list (cons #t input)) result)))
                          (lambda (source output)
                            (run* (input)
                              (rust-eval (rust-parse source) (list (cons #t input)) output)))
                          (lambda (source expected-datum-str)
                            (let ((expected (call-with-port (open-input-string expected-datum-str) read)))
                              (run 1 (input)
                                (rust-eval (rust-parse source) (list (cons #t input)) expected))))
                          (lambda (source expected-datum-str)
                            (let ((expected (call-with-port (open-input-string expected-datum-str) read)))
                              (run* (input)
                                (rust-eval (rust-parse source) (list (cons #t input)) expected)))))
                        """, "rust.scm").buildLiteral());
        query = queries.getArrayElement(0);
        branches = queries.getArrayElement(1);
        inferAll = queries.getArrayElement(2);
        inferDatum = queries.getArrayElement(3);
        inferDatumAll = queries.getArrayElement(4);
    }

    @AfterClass
    public static void closeContext() {
        if (context != null) {
            context.close();
        }
    }

    static void evaluate(String expected, String source) {
        assertEquals(source, "((" + expected + "))", query.execute(source).toString());
    }
}
