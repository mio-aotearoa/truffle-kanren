/*
 * Mini Linux kernel C subset for forward and reverse relational execution
 * on truffle-kanren's (minikanren) engine.
 *
 * Models core Linux kernel subsystems in faithful GNU C11:
 *   - mm/memory.c & arch/x86: 4-level page-table walk & permission faults
 *   - mm/page_alloc.c:        buddy PFN XOR pairing & allocation order
 *   - mm/mmap.c:              mmap flag/length validation with goto out_err
 *   - fs/namei.c:             VFS DAC generic_permission (UID/GID/other/CAP)
 *   - include/linux/kdev_t.h: MKDEV / MAJOR / MINOR dev_t bitfields
 *   - include/linux/list.h:   intrusive list_head + container_of
 *   - kernel/sched/core.c:    CFS prio_to_weight table
 *   - kernel/sys:             sys_dispatch syscall router
 */

#define EPERM   1
#define ENOENT  2
#define ENOMEM  12
#define EACCES  13
#define EFAULT  14
#define EINVAL  22

#define PAGE_SHIFT 12
#define PAGE_SIZE  (1 << PAGE_SHIFT)
#define PAGE_MASK  0xfff

#define ALIGN(x, a)      (((x) + ((a) - 1)) & ~((a) - 1))
#define PAGE_ALIGN(addr) ALIGN(addr, PAGE_SIZE)

/* x86-64 PTE flag bits */
#define PTE_PRESENT 1
#define PTE_RW      2
#define PTE_USER    4

/* Page access flags */
#define ACCESS_READ  1
#define ACCESS_WRITE 2
#define ACCESS_USER  4

/* VFS DAC permission bits (fs/namei.c) */
#define MAY_EXEC  1
#define MAY_WRITE 2
#define MAY_READ  4
#define CAP_DAC_OVERRIDE 2

/* mmap flags (include/uapi/linux/mman.h) */
#define PROT_READ   1
#define PROT_WRITE  2
#define PROT_EXEC   4
#define MAP_SHARED  1
#define MAP_PRIVATE 2
#define MAP_FIXED   16

/* Linux dev_t encoding (include/linux/kdev_t.h) */
#define MINORBITS 20
#define MINORMASK ((1 << MINORBITS) - 1)
#define MAJOR(dev) ((u32)((dev) >> MINORBITS))
#define MINOR(dev) ((u32)((dev) & MINORMASK))
#define MKDEV(ma, mi) (((ma) << MINORBITS) | (mi))

/* Syscall numbers for sys_dispatch */
#define SYS_TRANSLATE_VA  0
#define SYS_CHECK_PERM    1
#define SYS_FIND_BUDDY    2
#define SYS_MMAP_VALIDATE 3
#define SYS_MKDEV         4
#define SYS_NICE_WEIGHT   5

/* Linux CFS scheduler nice (-20..+19) to load weight table (kernel/sched/core.c) */
static const int sched_prio_to_weight[40] = {
    /* -20 */ 88761, 71755, 56483, 46273, 36291,
    /* -15 */ 29154, 23254, 18705, 14949, 11916,
    /* -10 */  9548,  7620,  6100,  4904,  3906,
    /*  -5 */  3121,  2501,  1991,  1586,  1277,
    /*   0 */  1024,   820,   655,   526,   423,
    /*   5 */   335,   272,   215,   172,   137,
    /*  10 */   110,    87,    70,    56,    45,
    /*  15 */    36,    29,    23,    18,    15,
};

struct list_head {
    struct list_head *next;
    struct list_head *prev;
};

struct cred {
    uid_t fsuid;
    gid_t fsgid;
    u32 cap_effective;
};

struct inode {
    uid_t i_uid;
    gid_t i_gid;
    umode_t i_mode;
};

/* Compact 4-level x86-64 page table (4 entries per level for fast relational search) */
struct pt_level {
    u64 entries[4];
};

struct page_table {
    struct pt_level *pgd;
    struct pt_level *pud;
    struct pt_level *pmd;
    struct pt_level *pte;
};

struct task_struct {
    pid_t pid;
    struct list_head tasks;
    struct cred cred;
    struct inode root_inode;
    struct page_table *mm_pgt;
};

/* --- x86-64 4-level page-table index extraction --- */

static inline u64 pgd_index(u64 vaddr) {
    return (vaddr >> 39) & 0x1ff;
}

static inline u64 pud_index(u64 vaddr) {
    return (vaddr >> 30) & 0x1ff;
}

static inline u64 pmd_index(u64 vaddr) {
    return (vaddr >> 21) & 0x1ff;
}

static inline u64 pte_index(u64 vaddr) {
    return (vaddr >> 12) & 0x1ff;
}

/*
 * Walks a 4-level x86-64 page table and checks PTE_PRESENT / PTE_RW / PTE_USER.
 * On success, writes physical address to *out_paddr and returns 0.
 * On unmapped entry returns -EFAULT; on permission violation returns -EACCES.
 */
int walk_page_table(struct page_table *pt, u64 vaddr, u32 access, u64 *out_paddr) {
    u64 l4 = pgd_index(vaddr);
    u64 l3 = pud_index(vaddr);
    u64 l2 = pmd_index(vaddr);
    u64 l1 = pte_index(vaddr);
    u64 offset = vaddr & PAGE_MASK;

    if (pt->pgd->entries[l4] == 0)
        return -EFAULT;
    if (pt->pud->entries[l3] == 0)
        return -EFAULT;
    if (pt->pmd->entries[l2] == 0)
        return -EFAULT;

    u64 pte = pt->pte->entries[l1];
    if ((pte & PTE_PRESENT) == 0)
        return -EFAULT;
    if ((access & ACCESS_WRITE) && (pte & PTE_RW) == 0)
        return -EACCES;
    if ((access & ACCESS_USER) && (pte & PTE_USER) == 0)
        return -EACCES;

    u64 pfn = pte >> PAGE_SHIFT;
    *out_paddr = (pfn << PAGE_SHIFT) | offset;
    return 0;
}

/* --- VFS DAC permission check (fs/namei.c: acl_permission_check / generic_permission) --- */

int generic_permission(struct inode *inode, struct cred *cred, int mask) {
    int mode = inode->i_mode;

    if (cred->fsuid == inode->i_uid) {
        mode = mode >> 6;
    } else if (cred->fsgid == inode->i_gid) {
        mode = mode >> 3;
    }

    if ((mask & ~mode) == 0)
        return 0;

    /* Root / CAP_DAC_OVERRIDE bypasses read/write checks */
    if ((cred->cap_effective & CAP_DAC_OVERRIDE) != 0) {
        if ((mask & MAY_EXEC) == 0)
            return 0;
        if ((inode->i_mode & 0111) != 0)
            return 0;
    }

    return -EACCES;
}

/* --- Buddy allocator (mm/page_alloc.c) --- */

static inline u64 find_buddy_pfn(u64 page_pfn, u32 order) {
    return page_pfn ^ (1 << order);
}

int get_order(u64 size) {
    if (size == 0)
        return 0;
    u64 pages = (size + PAGE_SIZE - 1) >> PAGE_SHIFT;
    int order = 0;
    u64 span = 1;
    while (span < pages) {
        span = span << 1;
        order++;
    }
    return order;
}

/* --- mmap validation with Linux goto error handling (mm/mmap.c) --- */

int do_mmap_validate(u64 len, u32 prot, u32 flags) {
    int err = 0;
    u32 mapping_type = flags & (MAP_SHARED | MAP_PRIVATE);

    if (len == 0) {
        err = -EINVAL;
        goto out_err;
    }
    /* Exactly one of MAP_SHARED or MAP_PRIVATE must be specified */
    if (mapping_type == 0 || mapping_type == (MAP_SHARED | MAP_PRIVATE)) {
        err = -EINVAL;
        goto out_err;
    }
    /* Disallow W^X violation when MAP_SHARED + PROT_WRITE + PROT_EXEC */
    if ((flags & MAP_SHARED) && (prot & PROT_WRITE) && (prot & PROT_EXEC)) {
        err = -EACCES;
        goto out_err;
    }
    if (len > 0x10000000) {
        err = -ENOMEM;
        goto out_err;
    }
    return 0;

out_err:
    return err;
}

/* --- CFS nice-to-weight lookup (kernel/sched/core.c) --- */

int sched_nice_to_weight(int nice) {
    if (nice < -20 || nice > 19)
        return -EINVAL;
    return sched_prio_to_weight[nice + 20];
}

/* --- Syscall dispatcher --- */

s64 sys_dispatch(struct task_struct *task, int nr, u64 arg0, u64 arg1, u64 arg2) {
    switch (nr) {
    case SYS_TRANSLATE_VA: {
        u64 paddr = 0;
        int rc = walk_page_table(task->mm_pgt, arg0, (u32)arg1, &paddr);
        if (rc != 0)
            return rc;
        return (s64)paddr;
    }
    case SYS_CHECK_PERM:
        return generic_permission(&task->root_inode, &task->cred, (int)arg0);
    case SYS_FIND_BUDDY:
        return (s64)find_buddy_pfn(arg0, (u32)arg1);
    case SYS_MMAP_VALIDATE:
        return do_mmap_validate(arg0, (u32)arg1, (u32)arg2);
    case SYS_MKDEV:
        return (s64)MKDEV(arg0, arg1);
    case SYS_NICE_WEIGHT:
        return sched_nice_to_weight((int)arg0);
    default:
        return -EINVAL;
    }
}

int main(void) {
    struct pt_level pgd = { .entries = { 1, 0, 0, 0 } };
    struct pt_level pud = { .entries = { 0, 1, 0, 0 } };
    struct pt_level pmd = { .entries = { 0, 0, 1, 0 } };
    /* PTE[3] maps PFN 0x20 with PRESENT | RW | USER */
    struct pt_level pte = { .entries = { 0, 0, 0, (0x20 << PAGE_SHIFT) | PTE_PRESENT | PTE_RW | PTE_USER } };
    struct page_table pt = { .pgd = &pgd, .pud = &pud, .pmd = &pmd, .pte = &pte };

    struct task_struct init_task = {
        .pid = 1,
        .cred = { .fsuid = 1000, .fsgid = 1000, .cap_effective = 0 },
        .root_inode = { .i_uid = 1000, .i_gid = 1000, .i_mode = 0640 },
        .mm_pgt = &pt,
    };

    /* Forward check: translate virtual address (0, 1, 2, 3, 0x42) -> 0x20042 */
    u64 vaddr = ((u64)0 << 39) | ((u64)1 << 30) | ((u64)2 << 21) | ((u64)3 << 12) | 0x42;
    s64 paddr = sys_dispatch(&init_task, SYS_TRANSLATE_VA, vaddr, ACCESS_READ | ACCESS_WRITE | ACCESS_USER, 0);
    return (int)paddr;
}
