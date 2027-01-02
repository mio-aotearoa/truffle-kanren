import java.io.IOException;
import java.lang.foreign.Arena;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.ValueLayout;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.channels.FileChannel;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;

/** Function extents in a Bun native AOT v6 image in a Linux x86-64 ELF executable. */
final class BunAotImage {

    private static final ValueLayout.OfShort U16 = ValueLayout.JAVA_SHORT_UNALIGNED.withOrder(ByteOrder.LITTLE_ENDIAN);
    private static final ValueLayout.OfInt U32 = ValueLayout.JAVA_INT_UNALIGNED.withOrder(ByteOrder.LITTLE_ENDIAN);
    private static final ValueLayout.OfLong U64 = ValueLayout.JAVA_LONG_UNALIGNED.withOrder(ByteOrder.LITTLE_ENDIAN);
    private static final int ELF_MAGIC = 0x464c457f;
    private static final int ELF_HEADER_SIZE = 64;
    private static final int ELF_SECTION_SIZE = 64;
    private static final int BUN_NAME = 0x6e75622e; // .bun
    private static final long IMAGE_MAGIC = 0x3130544f414e5542L; // BUNAOT01
    private static final int IMAGE_VERSION = 6;
    private static final int IMAGE_PAGE_SIZE = 0x4000;
    private static final int IMAGE_SECTION_TABLE = 0x70;
    private static final int IMAGE_FUNCTION_COUNTS = IMAGE_SECTION_TABLE + 28 * 8;
    private static final int FUNCTION_STARTS_SECTION = 1;
    private static final int FUNCTIONS_PER_BLOCK = 32;
    private static final long OVERFLOW_BLOCK = 0x80000000L;

    record Extent(int index, long address, long offset, ByteBuffer code) {
    }

    private record Section(long offset, long size, long address) {
    }

    /**
     * Each block has a 32-bit base and up to 32 unsigned 16-bit deltas. Bases with the high bit set
     * point into the same array of 32-bit words, past the base table, where absolute offsets replace
     * the deltas.
     */
    private record FunctionStarts(MemorySegment file, long deltas, long bases, long baseWords, int count, long end) {

        long start(int index) {
            if (index == count) {
                return end;
            }
            int block = index / FUNCTIONS_PER_BLOCK;
            long base = u32(file, bases + 4L * block);
            if ((base & OVERFLOW_BLOCK) == 0) {
                return base + u16(file, deltas + 2L * index);
            }
            long overflow = base ^ OVERFLOW_BLOCK;
            long word = overflow + index % FUNCTIONS_PER_BLOCK;
            long blocks = (count + FUNCTIONS_PER_BLOCK - 1L) / FUNCTIONS_PER_BLOCK;
            if (overflow < blocks || word >= baseWords) {
                throw new IllegalArgumentException("invalid overflow index in FunctionStarts block " + block);
            }
            return u32(file, bases + 4 * word);
        }
    }

    private final MemorySegment file;
    private final FunctionStarts starts;
    private final long codeOffset;
    private final long codeAddress;

    private BunAotImage(MemorySegment file) {
        this.file = file;
        Section bun = bunSection(file);
        long image = findImage(file, bun);
        long version = u32(file, image + 72);
        if (version != IMAGE_VERSION) {
            throw new IllegalArgumentException("unsupported Bun AOT image version " + version + ", expected " + IMAGE_VERSION);
        }

        long imageSize = file.get(U64, image + 32);
        long relativeCodeOffset = file.get(U64, image + 40);
        long codeSize = file.get(U64, image + 48);
        long executableSize = file.get(U64, image + 64);
        if (executableSize < 0 || executableSize > codeSize || codeSize > imageSize - relativeCodeOffset) {
            throw new IllegalArgumentException("invalid Bun AOT native code extent");
        }
        codeOffset = image + relativeCodeOffset;
        codeAddress = bun.address() + (codeOffset - bun.offset());
        if (Long.compareUnsigned(codeAddress, bun.address()) < 0 || Long.compareUnsigned(codeAddress + executableSize, codeAddress) < 0) {
            throw new IllegalArgumentException("Bun AOT native code address wraps the address space");
        }
        starts = readFunctionStarts(file, image, relativeCodeOffset, executableSize);
    }

    static BunAotImage read(Path executable) throws IOException {
        try (FileChannel channel = FileChannel.open(executable, StandardOpenOption.READ)) {
            long size = channel.size();
            if (size == 0) {
                throw new IllegalArgumentException("empty ELF file");
            }
            return new BunAotImage(channel.map(FileChannel.MapMode.READ_ONLY, 0, size, Arena.ofAuto()));
        }
    }

    int functionCount() {
        return starts.count();
    }

    Extent function(int index) {
        if (index < 0 || index >= functionCount()) {
            throw new IndexOutOfBoundsException(index);
        }
        long start = starts.start(index);
        long size = starts.start(index + 1) - start;
        if (size > Integer.MAX_VALUE) {
            throw new IllegalArgumentException("Bun AOT function " + index + " is too large for a ByteBuffer");
        }
        ByteBuffer code = file.asSlice(codeOffset + start, size).asByteBuffer().order(ByteOrder.LITTLE_ENDIAN);
        return new Extent(index, codeAddress + start, start, code);
    }

    private static Section bunSection(MemorySegment file) {
        long fileSize = file.byteSize();
        if (fileSize < ELF_HEADER_SIZE) {
            throw new IllegalArgumentException("truncated ELF header");
        }
        int kind = u16(file, 16);
        if (file.get(U32, 0) != ELF_MAGIC || u16(file, 4) != 0x0102 || file.get(ValueLayout.JAVA_BYTE, 6) != 1 ||
                        (kind != 2 && kind != 3) || u16(file, 18) != 62 || u32(file, 20) != 1) {
            throw new IllegalArgumentException("expected a little-endian x86-64 ELF executable");
        }

        long headers = file.get(U64, 40);
        int stride = u16(file, 58);
        long count = u16(file, 60);
        long names = u16(file, 62);
        if (headers <= 0 || stride < ELF_SECTION_SIZE || !within(headers, stride, fileSize)) {
            throw new IllegalArgumentException("missing or truncated ELF section table");
        }
        // Extended section counts and string-table indexes live in section zero.
        if (count == 0) {
            count = file.get(U64, headers + 32);
        }
        if (names == 0xffff) {
            names = u32(file, headers + 40);
        }
        if (names <= 0 || names >= count || count > (fileSize - headers) / stride) {
            throw new IllegalArgumentException("invalid ELF section table");
        }

        long nameTable = headers + names * stride;
        long strings = file.get(U64, nameTable + 24);
        long stringsSize = file.get(U64, nameTable + 32);
        if (u32(file, nameTable + 4) != 3 || !within(strings, stringsSize, fileSize)) {
            throw new IllegalArgumentException("invalid ELF section names");
        }

        Section bun = null;
        for (long index = 1; index < count; index++) {
            long entry = headers + index * stride;
            long name = u32(file, entry);
            if (name > stringsSize - 5 || file.get(U32, strings + name) != BUN_NAME || file.get(ValueLayout.JAVA_BYTE, strings + name + 4) != 0) {
                continue;
            }
            long offset = file.get(U64, entry + 24);
            long size = file.get(U64, entry + 32);
            if (u32(file, entry + 4) != 1 || !within(offset, size, fileSize)) {
                throw new IllegalArgumentException("invalid ELF .bun section");
            }
            if (bun != null) {
                throw new IllegalArgumentException("expected one ELF .bun section, found multiple");
            }
            bun = new Section(offset, size, file.get(U64, entry + 16));
        }
        if (bun == null) {
            throw new IllegalArgumentException("expected one ELF .bun section, found none");
        }
        return bun;
    }

    private static long findImage(MemorySegment file, Section bun) {
        long end = bun.offset() + bun.size();
        long image = -1;
        long offset = bun.offset();
        while (offset <= end - 76) {
            if (file.get(U64, offset) == IMAGE_MAGIC) {
                long imageSize = file.get(U64, offset + 32);
                long codeStart = file.get(U64, offset + 40);
                if (codeStart > 0 && codeStart < imageSize && imageSize <= end - offset && codeStart % IMAGE_PAGE_SIZE == 0 && imageSize % IMAGE_PAGE_SIZE == 0) {
                    if (image >= 0) {
                        throw new IllegalArgumentException("expected one native Bun AOT image, found multiple");
                    }
                    image = offset;
                    // The image itself can contain a literal copy of the magic.
                    offset += imageSize;
                    continue;
                }
            }
            offset++;
        }
        if (image < 0) {
            throw new IllegalArgumentException("expected one native Bun AOT image, found none");
        }
        return image;
    }

    private static FunctionStarts readFunctionStarts(MemorySegment file, long image, long codeStart, long executableSize) {
        long table = image + IMAGE_SECTION_TABLE + 8L * FUNCTION_STARTS_SECTION;
        long startsOffset = u32(file, table);
        long startsSize = u32(file, table + 4);
        long count = u32(file, image + IMAGE_FUNCTION_COUNTS);
        long end = u32(file, image + IMAGE_FUNCTION_COUNTS + 8);
        if (end > executableSize) {
            throw new IllegalArgumentException("Bun AOT functions extend past executable code");
        }
        if (startsSize > 0 && (startsOffset < IMAGE_FUNCTION_COUNTS + 12 || !within(startsOffset, startsSize, codeStart))) {
            throw new IllegalArgumentException("invalid Bun AOT FunctionStarts table extent");
        }

        long deltaBytes = (count * 2 + 3) & ~3L;
        long blocks = (count + FUNCTIONS_PER_BLOCK - 1) / FUNCTIONS_PER_BLOCK;
        long baseBytes = startsSize - deltaBytes;
        if (count > Integer.MAX_VALUE || baseBytes < blocks * 4 || baseBytes % 4 != 0) {
            throw new IllegalArgumentException("invalid Bun AOT FunctionStarts table size");
        }
        long deltas = image + startsOffset;
        FunctionStarts result = new FunctionStarts(file, deltas, deltas + deltaBytes, baseBytes / 4, (int) count, end);
        long previous = -1;
        for (int index = 0; index < count; index++) {
            long start = result.start(index);
            if (start <= previous || start >= end) {
                throw new IllegalArgumentException("invalid Bun AOT function offset at index " + index);
            }
            previous = start;
        }
        return result;
    }

    private static boolean within(long offset, long size, long end) {
        return offset >= 0 && size >= 0 && offset <= end && size <= end - offset;
    }

    private static int u16(MemorySegment file, long offset) {
        return Short.toUnsignedInt(file.get(U16, offset));
    }

    private static long u32(MemorySegment file, long offset) {
        return Integer.toUnsignedLong(file.get(U32, offset));
    }
}
