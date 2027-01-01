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

    static Context context;
    static Value query;

    @BeforeClass
    public static void loadExample() throws IOException {
        String program;
        try (InputStream resource = RustMiniKanrenFixture.class.getResourceAsStream("/rust-minikanren/rust.scm")) {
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

    static void evaluate(String expected, String source) {
        assertEquals(source, "((" + expected + "))", query.execute(source).toString());
    }
}
