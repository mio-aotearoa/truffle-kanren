package scheme.test;

import static org.junit.Assert.assertEquals;

import org.junit.Test;

/** Core GNU C11 language features, transparent record types, and bidirectional execution. */
public class CMiniKanrenTest extends CMiniKanrenFixture {

    @Test
    public void preprocessorMacrosAndConditionals() {
        checkMain("4096", """
                        #define PAGE_SHIFT 12
                        #define PAGE_SIZE (1 << PAGE_SHIFT)
                        #define ALIGN(x, a) (((x) + ((a) - 1)) & ~((a) - 1))
                        #define ENABLE_ALIGN 1
                        int main(void) {
                        #ifdef ENABLE_ALIGN
                            return ALIGN(3000, PAGE_SIZE);
                        #else
                            return 0;
                        #endif
                        }
                        """);
    }

    @Test
    public void pointersArithmeticStructsUnionsAndContainerOf() {
        checkMain("127", """
                        struct node {
                            int id;
                            int value;
                        };
                        union word {
                            u32 raw;
                            u32 alias;
                        };
                        int sum_arr(int *p, int n) {
                            int total = 0;
                            for (int i = 0; i < n; i++) {
                                total += *(p + i);
                            }
                            return total;
                        }
                        int main(void) {
                            int xs[] = { 10, 20, 30 };
                            struct node n = { .id = 7, .value = 50 };
                            int *vptr = &n.value;
                            struct node *owner = container_of(vptr, struct node, value);
                            union word w = { .raw = 10 };
                            return sum_arr(xs, 3) + owner->id + owner->value + w.alias;
                        }
                        """);
    }

    @Test
    public void controlFlowLoopsSwitchFallthroughAndGoto() {
        checkMain("15", """
                        int main(void) {
                            int acc = 0;
                            int i = 0;
                            while (i < 5) {
                                i++;
                                if (i == 3) continue;
                                acc += i;
                            }
                            switch (2) {
                            case 1:
                                acc += 100;
                                break;
                            case 2:
                                acc += 1;
                            case 3:
                                acc += 2;
                                break;
                            default:
                                acc += 999;
                            }
                            if (acc == 15) goto done;
                            acc = -1;
                        done:
                            return acc;
                        }
                        """);
    }

    @Test
    public void castsBitWidthsAndSizeof() {
        checkMain("42", """
                        struct pair64 {
                            u64 a;
                            u32 b;
                            u8 c;
                        };
                        int main(void) {
                            u8 x = (u8)257; /* wraps to 1 */
                            s8 y = (s8)255; /* wraps to -1 */
                            /* sizeof(struct pair64) = 8 + 4 + 1 = 13, sizeof(u64) = 8 */
                            return (int)(x - y + sizeof(struct pair64) + sizeof(u64) + 19);
                        }
                        """);
    }

    @Test
    public void reverseArithmeticXorAndRelationalSwitch() {
        checkInfer("7", "int main(void) { return (? * 6) + 3; }", 45L);
        checkInfer("10", "int main(void) { return ? ^ 4; }", 14L);
        checkInfer("2", """
                        int main(void) {
                            int x = ?;
                            switch (x) {
                            case 1: return 100;
                            case 2: return 200;
                            case 3: return 300;
                            default: return -1;
                            }
                        }
                        """, 200L);
    }

    @Test
    public void transparentRecordTypesUnifyDirectlyInMiniKanren() {
        assertEquals("(((42)) ((99)))", checkTransparentRecords.execute().toString());
    }
}
