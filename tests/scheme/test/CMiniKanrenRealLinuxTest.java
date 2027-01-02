package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNotNull;

import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;

import org.junit.BeforeClass;
import org.junit.Test;

/**
 * Parses and executes unmodified upstream Linux kernel v7.4 C sources and headers through
 * {@code c.scm} both forward and in reverse.
 */
public class CMiniKanrenRealLinuxTest extends CMiniKanrenFixture {

    private static final String[] UPSTREAM_HEADERS = {
                    "asm-generic/bitops/__ffs.h",
                    "asm-generic/bitops/__fls.h",
                    "asm-generic/bitops/fls.h",
                    "asm-generic/bitops/fls64.h",
                    "asm-generic/getorder.h",
                    "linux/align.h",
                    "linux/const.h",
                    "linux/err.h",
                    "linux/kdev_t.h",
                    "uapi/linux/const.h",
                    "vdso/align.h",
                    "vdso/const.h",
    };

    private static String gcdSource;
    private static String lcmSource;
    private static String intPowSource;
    private static String intSqrtSource;
    private static String hweightSource;

    private static String readUpstream(String relativePath) throws IOException {
        String resourcePath = "/c-minikanren/upstream-linux/" + relativePath;
        try (InputStream resource = CMiniKanrenRealLinuxTest.class.getResourceAsStream(resourcePath)) {
            assertNotNull(resourcePath, resource);
            return new String(resource.readAllBytes(), StandardCharsets.UTF_8);
        }
    }

    @BeforeClass
    public static void loadUpstreamLinux() throws IOException {
        gcdSource = readUpstream("lib/math/gcd.c");
        lcmSource = readUpstream("lib/math/lcm.c");
        intPowSource = readUpstream("lib/math/int_pow.c");
        intSqrtSource = readUpstream("lib/math/int_sqrt.c");
        hweightSource = readUpstream("lib/hweight.c");

        for (String header : UPSTREAM_HEADERS) {
            addInclude.execute(header, readUpstream("include/" + header));
        }
    }

    @Test
    public void getOrderAndFls64ForwardAndReverse() {
        String base = """
                        #include <asm-generic/bitops/__fls.h>
                        #include <asm-generic/bitops/fls64.h>
                        #include <asm-generic/getorder.h>
                        """;
        assertEquals("((2))", evalWithIncludes.execute(base + """
                        int main(void) { return get_order(16384); }
                        """).toString());
        assertEquals("((0))", evalWithIncludes.execute(base + """
                        int main(void) { return get_order(4096); }
                        """).toString());
        assertEquals("((3) (4))", inferRangeWithIncludes.execute(base + """
                        int main(void) { return get_order(? * 4096); }
                        """, 1, 8, 2).toString());
    }

    @Test
    public void kdevTForwardAndSymbolicReverse() {
        String base = "#include <linux/kdev_t.h>\n";
        assertEquals("((2049))", evalWithIncludes.execute(base + """
                        int main(void) { return new_encode_dev(MKDEV(8, 1)); }
                        """).toString());
        assertEquals("((1))", evalWithIncludes.execute(base + """
                        int main(void) {
                            dev_t d = new_decode_dev(new_encode_dev(MKDEV(8, 1)));
                            return (MAJOR(d) == 8 && MINOR(d) == 1) ? 1 : 0;
                        }
                        """).toString());
        // Pure symbolic bit-slice inversion: old_decode_dev(x) == MKDEV(8, 1) -> x = (8<<8)|1 = 2049.
        assertEquals("((2049))", inferWithIncludes.execute(base + """
                        int main(void) { return old_decode_dev(?); }
                        """, (8L << 20) | 1L).toString());
    }

    @Test
    public void errPtrForwardAndSymbolicReverse() {
        String base = "#include <linux/err.h>\n";
        assertEquals("((1))", evalWithIncludes.execute(base + """
                        int main(void) { return IS_ERR(ERR_PTR(-22)) ? 1 : 0; }
                        """).toString());
        assertEquals("((0))", evalWithIncludes.execute(base + """
                        int main(void) { return IS_ERR(0) ? 1 : 0; }
                        """).toString());
        assertEquals("((-22))", inferWithIncludes.execute(base + """
                        int main(void) { return PTR_ERR(ERR_PTR(?)); }
                        """, -22).toString());
    }

    @Test
    public void alignMacrosForwardAndReverse() {
        String base = "#include <linux/align.h>\n";
        assertEquals("((4096))", evalWithIncludes.execute(base + """
                        int main(void) { return ALIGN(3000, 4096); }
                        """).toString());
        assertEquals("((1))", evalWithIncludes.execute(base + """
                        int main(void) { return IS_ALIGNED(8192, 4096) ? 1 : 0; }
                        """).toString());
        assertEquals("((5) (6) (7) (8))", inferRangeWithIncludes.execute(base + """
                        int main(void) { return ALIGN(?, 4); }
                        """, 1, 12, 8).toString());
    }

    @Test
    public void gcdAndLcmForwardAndReverse() {
        String base = "#include <asm-generic/bitops/__ffs.h>\n" + "#define __ffs(x) generic___ffs(x)\n" + gcdSource + "\n" + lcmSource + "\n";
        assertEquals("((6))", evalWithIncludes.execute(base + """
                        int main(void) { return gcd(48, 18); }
                        """).toString());
        assertEquals("((144))", evalWithIncludes.execute(base + """
                        int main(void) { return lcm(48, 18); }
                        """).toString());
        // Exercises GNU Elvis operator `b ? : a` in real lib/math/lcm.c:lcm_not_zero.
        assertEquals("((7))", evalWithIncludes.execute(base + """
                        int main(void) { return lcm_not_zero(0, 7); }
                        """).toString());
        assertEquals("((6) (18))", inferRangeWithIncludes.execute(base + """
                        int main(void) { return gcd(?, 12); }
                        """, 1, 20, 6).toString());
        // Exercise Linux 7.4's static_branch_likely(&efficient_ffs_key) fallback path too.
        assertEquals("((6))", evalWithIncludes.execute(base + """
                        int main(void) {
                            efficient_ffs_key = 0;
                            return gcd(48, 18);
                        }
                        """).toString());
    }

    @Test
    public void intSqrtForwardAndReverse() {
        String base = "#include <asm-generic/bitops/__fls.h>\n" + intSqrtSource + "\n";
        assertEquals("((12))", evalWithIncludes.execute(base + """
                        int main(void) { return int_sqrt(144); }
                        """).toString());
        assertEquals("((9) (10) (11) (12) (13) (14) (15))", inferRangeWithIncludes.execute(base + """
                        int main(void) { return int_sqrt(?); }
                        """, 0, 20, 3).toString());
    }

    @Test
    public void intPowForwardAndReverse() {
        String base = intPowSource + "\n";
        assertEquals("((81))", evalWithIncludes.execute(base + """
                        int main(void) { return int_pow(3, 4); }
                        """).toString());
        assertEquals("((2 6) (4 3) (8 2))",
                        inferPairRangeWithIncludes.execute(base, 2, 10, 2, 6, "int_pow", 64).toString());
    }

    @Test
    public void hweightForwardAndReverse() {
        String base = hweightSource + "\n";
        assertEquals("((24))", evalWithIncludes.execute(base + """
                        int main(void) { return __sw_hweight32(0xdeadbeef); }
                        """).toString());
        assertEquals("((7) (11) (13) (14))", inferRangeWithIncludes.execute(base + """
                        int main(void) { return __sw_hweight8(?); }
                        """, 0, 15, 3).toString());
    }
}
