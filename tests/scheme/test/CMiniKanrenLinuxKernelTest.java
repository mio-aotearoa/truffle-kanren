package scheme.test;

import static org.junit.Assert.assertEquals;

import org.junit.Test;

/** Runs real Linux kernel C subsystems both forward and in reverse via (minikanren). */
public class CMiniKanrenLinuxKernelTest extends CMiniKanrenFixture {

    @Test
    public void forwardLinuxMiniKernelPageTableWalk() {
        // 0x20042 = 131138
        checkMain("131138", linuxMiniKernelSource);
    }

    @Test
    public void reverseFourLevelX86PageTableWalkSynthesizesVirtualAddress() {
        // Given target physical address 0x20042, run walk_page_table backward to reconstruct
        // the exact 48-bit virtual address: (0<<39)|(1<<30)|(2<<21)|(3<<12)|0x42 = 0x40403042.
        long expectedVaddr = (1L << 30) | (2L << 21) | (3L << 12) | 0x42L;
        String src = linuxMiniKernelLib + """
                        int main(void) {
                            struct pt_level pgd = { .entries = { 1, 0, 0, 0 } };
                            struct pt_level pud = { .entries = { 0, 1, 0, 0 } };
                            struct pt_level pmd = { .entries = { 0, 0, 1, 0 } };
                            struct pt_level pte = { .entries = { 0, 0, 0, (0x20 << PAGE_SHIFT) | PTE_PRESENT | PTE_RW | PTE_USER } };
                            struct page_table pt = { .pgd = &pgd, .pud = &pud, .pmd = &pmd, .pte = &pte };
                            u64 paddr = 0;
                            int rc = walk_page_table(&pt, ?, ACCESS_READ | ACCESS_WRITE | ACCESS_USER, &paddr);
                            if (rc != 0) return rc;
                            return (int)paddr;
                        }
                        """;
        checkInfer(Long.toString(expectedVaddr), src, 0x20042L);
    }

    @Test
    public void reversePageTablePermissionViolationSynthesizesWriteAccessFault() {
        // Read-only user page (PTE_PRESENT | PTE_USER, no PTE_RW): synthesize which access
        // flags trigger -EACCES (-13) when accessing mapped virtual address 0x40403042.
        String src = linuxMiniKernelLib + """
                        int main(void) {
                            struct pt_level pgd = { .entries = { 1, 0, 0, 0 } };
                            struct pt_level pud = { .entries = { 0, 1, 0, 0 } };
                            struct pt_level pmd = { .entries = { 0, 0, 1, 0 } };
                            struct pt_level pte = { .entries = { 0, 0, 0, (0x20 << PAGE_SHIFT) | PTE_PRESENT | PTE_USER } };
                            struct page_table pt = { .pgd = &pgd, .pud = &pud, .pmd = &pmd, .pte = &pte };
                            u64 vaddr = ((u64)1 << 30) | ((u64)2 << 21) | ((u64)3 << 12) | 0x42;
                            u64 paddr = 0;
                            return walk_page_table(&pt, vaddr, (u32)?, &paddr);
                        }
                        """;
        // Any access mask with ACCESS_WRITE (2) set triggers -EACCES: 2, 3, 6, 7.
        assertEquals("((2) (3) (6) (7))", inferBitmask.execute(src, -13L, 1L, 2L, 4L).toString());
    }

    @Test
    public void reverseBuddyAllocatorAndGetOrder() {
        String buddySrc = linuxMiniKernelLib + "int main(void) { return (int)find_buddy_pfn(?, 2); }";
        checkInfer("10", buddySrc, 14L);

        // Reverse get_order: which page-aligned sizes (in multiples of 4096) yield order 2 (3..4 pages)?
        String orderSrc = linuxMiniKernelLib + "int main(void) { return get_order(? * 4096); }";
        assertEquals("((3) (4))", inferRange.execute(orderSrc, 1L, 8L, 2L).toString());
    }

    @Test
    public void reverseVfsGenericPermissionSynthesizesDeniedMasksAndCapOverride() {
        // Inode mode 0640 (owner rw-, group r--, other ---): owner lacks MAY_EXEC (1).
        String vfsSrc = linuxMiniKernelLib + """
                        int main(void) {
                            struct inode ino = { .i_uid = 1000, .i_gid = 1000, .i_mode = 0640 };
                            struct cred cr = { .fsuid = 1000, .fsgid = 1000, .cap_effective = 0 };
                            return generic_permission(&ino, &cr, (int)?);
                        }
                        """;
        assertEquals("((1) (3) (5) (7))", inferBitmask.execute(vfsSrc, -13L, 1L, 2L, 4L).toString());

        // Non-owner uid=2000 requesting MAY_WRITE (2) on mode 0640 fails unless CAP_DAC_OVERRIDE (2) is held.
        String capSrc = linuxMiniKernelLib + """
                        int main(void) {
                            struct inode ino = { .i_uid = 1000, .i_gid = 1000, .i_mode = 0640 };
                            struct cred cr = { .fsuid = 2000, .fsgid = 2000, .cap_effective = (u32)? };
                            return generic_permission(&ino, &cr, MAY_WRITE);
                        }
                        """;
        assertEquals("((2) (3))", inferBitmask.execute(capSrc, 0L, 1L, 2L).toString());
    }

    @Test
    public void reverseMmapValidationViaGotoOutErr() {
        // W^X violation: MAP_SHARED (1) + PROT_WRITE (2) + PROT_EXEC (4) -> prot in {6, 7}, flags = 1.
        assertEquals("((6 1) (7 1))",
                        callBitmask2.execute(linuxMiniKernelSource, "do_mmap_validate", 4096L, -13L, 3L, 1L, 2L, 4L, 1L, 2L).toString());
    }

    @Test
    public void reverseMkdevAndCfsSchedulerNiceWeight() {
        // Pure symbolic MKDEV inversion (no domain enumeration!)
        String mkdevSrc = """
                        #define MKDEV(a, b) (((a) << 20) | ((b) & 0xfffff))
                        u32 mk(u32 a, u32 b) { return MKDEV(a, b); }
                        """;
        assertEquals("((8 1))", callSymbolic2.execute(mkdevSrc, "mk", (8L << 20) | 1L).toString());

        // Reverse CFS prio_to_weight table lookup: weight 88761 -> nice -20, weight 1024 -> nice 0.
        assertEquals("((-20))", callRange1.execute(linuxMiniKernelSource, "sched_nice_to_weight", -20L, 19L, 88761L).toString());
        assertEquals("((0))", callRange1.execute(linuxMiniKernelSource, "sched_nice_to_weight", -20L, 19L, 1024L).toString());
    }

    @Test
    public void reverseSyscallDispatchSynthesizesSyscallNumberAndVirtualAddress() {
        // 1) Synthesize which syscall nr returns 1024 for arg0 = 0 -> SYS_NICE_WEIGHT (5).
        String nrSrc = linuxMiniKernelLib + """
                        int main(void) {
                            struct pt_level pgd = { .entries = { 1, 0, 0, 0 } };
                            struct pt_level pud = { .entries = { 0, 1, 0, 0 } };
                            struct pt_level pmd = { .entries = { 0, 0, 1, 0 } };
                            struct pt_level pte = { .entries = { 0, 0, 0, (0x20 << PAGE_SHIFT) | PTE_PRESENT | PTE_RW | PTE_USER } };
                            struct page_table pt = { .pgd = &pgd, .pud = &pud, .pmd = &pmd, .pte = &pte };
                            struct task_struct t = {
                                .pid = 1,
                                .cred = { .fsuid = 1000, .fsgid = 1000, .cap_effective = 0 },
                                .root_inode = { .i_uid = 1000, .i_gid = 1000, .i_mode = 0640 },
                                .mm_pgt = &pt,
                            };
                            return (int)sys_dispatch(&t, ?, 0, 0, 0);
                        }
                        """;
        checkInfer("5", nrSrc, 1024L);

        // 2) Synthesize the 48-bit virtual address through full sys_dispatch(SYS_TRANSLATE_VA)!
        long expectedVaddr = (1L << 30) | (2L << 21) | (3L << 12) | 0x42L;
        String vaSrc = linuxMiniKernelLib + """
                        int main(void) {
                            struct pt_level pgd = { .entries = { 1, 0, 0, 0 } };
                            struct pt_level pud = { .entries = { 0, 1, 0, 0 } };
                            struct pt_level pmd = { .entries = { 0, 0, 1, 0 } };
                            struct pt_level pte = { .entries = { 0, 0, 0, (0x20 << PAGE_SHIFT) | PTE_PRESENT | PTE_RW | PTE_USER } };
                            struct page_table pt = { .pgd = &pgd, .pud = &pud, .pmd = &pmd, .pte = &pte };
                            struct task_struct t = {
                                .pid = 1,
                                .cred = { .fsuid = 1000, .fsgid = 1000, .cap_effective = 0 },
                                .root_inode = { .i_uid = 1000, .i_gid = 1000, .i_mode = 0640 },
                                .mm_pgt = &pt,
                            };
                            return (int)sys_dispatch(&t, SYS_TRANSLATE_VA, ?, ACCESS_READ | ACCESS_WRITE | ACCESS_USER, 0);
                        }
                        """;
        checkInfer(Long.toString(expectedVaddr), vaSrc, 0x20042L);
    }
}
