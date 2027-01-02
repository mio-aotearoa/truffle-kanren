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

/** Loads the relational C interpreter and Linux mini-kernel source once per C test class. */
public abstract class CMiniKanrenFixture {

    static Context context;
    static String linuxMiniKernelSource;
    static String linuxMiniKernelLib;
    static Value evalMain;
    static Value inferInput;
    static Value inferBitmask;
    static Value inferRange;
    static Value callBitmask2;
    static Value callRange1;
    static Value callSymbolic2;
    static Value checkTransparentRecords;
    static Value addInclude;
    static Value evalWithIncludes;
    static Value inferWithIncludes;
    static Value inferRangeWithIncludes;
    static Value inferPairRangeWithIncludes;

    @BeforeClass
    public static void loadCInterpreter() throws IOException {
        String cInterpreter;
        try (InputStream resource = CMiniKanrenFixture.class.getResourceAsStream("/c-minikanren/c.scm")) {
            assertNotNull("c-minikanren/c.scm", resource);
            cInterpreter = new String(resource.readAllBytes(), StandardCharsets.UTF_8);
        }
        try (InputStream resource = CMiniKanrenFixture.class.getResourceAsStream("/c-minikanren/linux-mini-kernel.c")) {
            assertNotNull("c-minikanren/linux-mini-kernel.c", resource);
            linuxMiniKernelSource = new String(resource.readAllBytes(), StandardCharsets.UTF_8);
        }
        int mainIdx = linuxMiniKernelSource.indexOf("int main(void)");
        linuxMiniKernelLib = mainIdx >= 0 ? linuxMiniKernelSource.substring(0, mainIdx) : linuxMiniKernelSource;

        int cliIdx = cInterpreter.indexOf("(let ((args (command-line)))");
        String lib = cliIdx >= 0 ? cInterpreter.substring(0, cliIdx) : cInterpreter;

        context = Context.newBuilder("scheme").out(OutputStream.nullOutputStream()).build();
        Value helpers = context.eval(Source.newBuilder("scheme", lib + """

                        (define fixture-includes '())
                        (vector
                          (lambda (source)
                            (run 1 (result) (c-eval (c-parse source) '() result)))
                          (lambda (source expected)
                            (c-infer-source-input source expected))
                          (lambda (source expected . bits)
                            (let ((prog (c-parse source)))
                              (run* (x)
                                (c-bitmask-domain x bits)
                                (c-eval prog (list (cons #t x)) expected))))
                          (lambda (source lo hi expected)
                            (let ((prog (c-parse source)))
                              (run* (x)
                                (c-in-range x lo hi)
                                (c-eval prog (list (cons #t x)) expected))))
                          (lambda (source fn-name fixed-arg expected b1-count . all-bits)
                            (let* ((prog (c-parse source))
                                   (b1 (let loop ((n b1-count) (xs all-bits) (acc '()))
                                         (if (= n 0) (reverse acc) (loop (- n 1) (cdr xs) (cons (car xs) acc)))))
                                   (b2 (let loop ((n b1-count) (xs all-bits))
                                         (if (= n 0) xs (loop (- n 1) (cdr xs))))))
                              (run* (a b)
                                (c-bitmask-domain a b1)
                                (c-bitmask-domain b b2)
                                (c-call-eval prog (string->symbol fn-name) (list fixed-arg a b) expected))))
                          (lambda (source fn-name lo hi expected)
                            (let ((prog (c-parse source)))
                              (run* (x)
                                (c-in-range x lo hi)
                                (c-call-eval prog (string->symbol fn-name) (list x) expected))))
                          (lambda (source fn-name expected)
                            (let ((prog (c-parse source)))
                              (run 1 (a b)
                                (c-call-eval prog (string->symbol fn-name) (list a b) expected))))
                          (lambda ()
                            (list
                              (run 1 (a) (== (make-c-ptr a c-ty-u64) (make-c-ptr 42 c-ty-u64)))
                              (run 1 (v) (== (make-c-return v) (make-c-return 99)))))
                          (lambda (path content)
                            (set! fixture-includes (cons (cons path content) fixture-includes)))
                          (lambda (source)
                            (run 1 (result)
                              (c-eval (c-parse source fixture-includes) '() result)))
                          (lambda (source expected)
                            (run 1 (x)
                              (c-eval (c-parse source fixture-includes) (list (cons #t x)) expected)))
                          (lambda (source lo hi expected)
                            (let ((prog (c-parse source fixture-includes)))
                              (run* (x)
                                (c-in-range x lo hi)
                                (c-eval prog (list (cons #t x)) expected))))
                          (lambda (source lo1 hi1 lo2 hi2 fn-name expected)
                            (let ((prog (c-parse source fixture-includes)))
                              (run* (a b)
                                (c-in-range a lo1 hi1)
                                (c-in-range b lo2 hi2)
                                (c-call-eval prog (string->symbol fn-name) (list a b) expected)))))
                        """, "c.scm").buildLiteral());
        evalMain = helpers.getArrayElement(0);
        inferInput = helpers.getArrayElement(1);
        inferBitmask = helpers.getArrayElement(2);
        inferRange = helpers.getArrayElement(3);
        callBitmask2 = helpers.getArrayElement(4);
        callRange1 = helpers.getArrayElement(5);
        callSymbolic2 = helpers.getArrayElement(6);
        checkTransparentRecords = helpers.getArrayElement(7);
        addInclude = helpers.getArrayElement(8);
        evalWithIncludes = helpers.getArrayElement(9);
        inferWithIncludes = helpers.getArrayElement(10);
        inferRangeWithIncludes = helpers.getArrayElement(11);
        inferPairRangeWithIncludes = helpers.getArrayElement(12);
    }

    @AfterClass
    public static void closeContext() {
        if (context != null) {
            context.close();
        }
    }

    static void checkMain(String expected, String cSource) {
        assertEquals(cSource, "((" + expected + "))", evalMain.execute(cSource).toString());
    }

    static void checkInfer(String expected, String cSource, long expectedOutput) {
        assertEquals(cSource, "((" + expected + "))", inferInput.execute(cSource, expectedOutput).toString());
    }
}
