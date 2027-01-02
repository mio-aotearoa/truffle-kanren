import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;

/** Image-reader regressions and synthetic executables for the decompiler tests. */
public final class BunAotImageTest {

    private static final int PAGE_SIZE = 0x4000;
    private static final int BUN_OFFSET = 0x1000;
    private static final int IMAGE_OFFSET = BUN_OFFSET + PAGE_SIZE;
    private static final int CODE_OFFSET = IMAGE_OFFSET + PAGE_SIZE;
    private static final long CODE_ADDRESS = 0x408000;
    private static final int STARTS_OFFSET = IMAGE_OFFSET + 0x250;
    private static final byte[] MAGIC = "BUNAOT01".getBytes(StandardCharsets.US_ASCII);

    private BunAotImageTest() {
    }

    private static ByteBuffer elf(int imageSize, int codeSize, int functionCount, int startsSize) {
        ByteBuffer data = ByteBuffer.allocate(IMAGE_OFFSET + imageSize).order(ByteOrder.LITTLE_ENDIAN);
        data.put(0, new byte[]{0x7f, 'E', 'L', 'F', 2, 1, 1});
        data.putShort(16, (short) 2).putShort(18, (short) 62).putInt(20, 1);
        data.putLong(40, 0x40).putShort(58, (short) 64).putShort(60, (short) 3).putShort(62, (short) 1);
        data.putInt(0x80, 1).putInt(0x84, 3).putLong(0x98, 0x100).putLong(0xa0, 16);
        data.putInt(0xc0, 11).putInt(0xc4, 1).putLong(0xc8, 2).putLong(0xd0, 0x400000);
        data.putLong(0xd8, BUN_OFFSET).putLong(0xe0, data.capacity() - BUN_OFFSET);
        data.put(0x100, "\0.shstrtab\0.bun\0".getBytes(StandardCharsets.US_ASCII));

        // The bundled data can contain the magic independently of its image.
        data.put(BUN_OFFSET, MAGIC).put(IMAGE_OFFSET, MAGIC);
        data.putLong(IMAGE_OFFSET + 32, imageSize).putLong(IMAGE_OFFSET + 40, PAGE_SIZE);
        data.putLong(IMAGE_OFFSET + 48, imageSize - PAGE_SIZE).putLong(IMAGE_OFFSET + 64, codeSize);
        data.putInt(IMAGE_OFFSET + 72, 6);
        data.putInt(IMAGE_OFFSET + 0x78, STARTS_OFFSET - IMAGE_OFFSET).putInt(IMAGE_OFFSET + 0x7c, startsSize);
        data.putInt(IMAGE_OFFSET + 0x150, functionCount).putInt(IMAGE_OFFSET + 0x158, codeSize);
        return data;
    }

    private static ByteBuffer overflowFixture() {
        ByteBuffer data = elf(0x18000, 0x11014, 34, 68 + 8 + 128);
        for (int i = 0; i < 32; i++) {
            data.putShort(STARTS_OFFSET + i * 2, (short) (i * 4));
        }
        data.putInt(STARTS_OFFSET + 68, 0x10).putInt(STARTS_OFFSET + 72, 0x80000002);
        data.putInt(STARTS_OFFSET + 76, 0x1000).putInt(STARTS_OFFSET + 80, 0x11010);
        data.put(CODE_OFFSET + 0x10, new byte[]{0x48, (byte) 0x89, (byte) 0xf8, (byte) 0xc3});
        data.put(CODE_OFFSET + 0x11010, new byte[]{(byte) 0x90, (byte) 0x90, (byte) 0x90, (byte) 0xc3});
        return data;
    }

    static void writeFixture(Path target) throws IOException {
        Files.write(target, overflowFixture().array());
    }

    /** Writes consecutive functions in one ordinary block of the start table. */
    static void writeFixture(Path target, byte[]... functions) throws IOException {
        int codeSize = 0;
        for (byte[] function : functions) {
            if (function.length == 0) {
                throw new IllegalArgumentException("fixture functions must have at least one byte");
            }
            codeSize = Math.addExact(codeSize, function.length);
        }
        if (functions.length == 0 || functions.length > 32 || codeSize > 0xffff) {
            throw new IllegalArgumentException("fixture must fit one ordinary function-start block");
        }
        int deltaBytes = (functions.length * 2 + 3) & ~3;
        int imageSize = (PAGE_SIZE + codeSize + PAGE_SIZE - 1) & ~(PAGE_SIZE - 1);
        ByteBuffer data = elf(imageSize, codeSize, functions.length, deltaBytes + 4);
        int start = 0;
        for (int i = 0; i < functions.length; i++) {
            data.putShort(STARTS_OFFSET + i * 2, (short) start);
            data.put(CODE_OFFSET + start, functions[i]);
            start += functions[i].length;
        }
        Files.write(target, data.array());
    }

    public static void main(String[] args) throws IOException {
        Path fixture = Files.createTempFile("bun-aot-image", ".elf");
        try {
            writeFixture(fixture);
            testExtents(BunAotImage.read(fixture));

            ByteBuffer data = overflowFixture();
            data.putShort(STARTS_OFFSET + 2, (short) 0);
            rejects(fixture, data, "function offset at index 1");

            data = overflowFixture();
            data.putInt(STARTS_OFFSET + 72, 0x8000ffff);
            rejects(fixture, data, "overflow index in FunctionStarts block 1");

            data = overflowFixture();
            data.putLong(IMAGE_OFFSET + 48, 0x14020);
            rejects(fixture, data, "native code extent");

            data = overflowFixture();
            data.putInt(IMAGE_OFFSET + 72, 7);
            rejects(fixture, data, "unsupported Bun AOT image version 7");

            data = overflowFixture();
            data.putLong(40, Long.MAX_VALUE);
            rejects(fixture, data, "ELF section table");

            writeFixture(fixture, new byte[]{(byte) 0xc3}, new byte[]{(byte) 0x90, (byte) 0xc3});
            BunAotImage image = BunAotImage.read(fixture);
            check(image.functionCount() == 2, "custom fixture function count");
            check(image.function(0).code().limit() == 1, "custom fixture first extent");
            check(image.function(1).code().limit() == 2, "custom fixture second extent");
        } finally {
            Files.delete(fixture);
        }
    }

    private static void testExtents(BunAotImage image) {
        check(image.functionCount() == 34, "function count");
        BunAotImage.Extent first = image.function(0);
        check(first.index() == 0 && first.address() == CODE_ADDRESS + 0x10, "first function index and address");
        check(first.code().isReadOnly() && first.code().position() == 0, "read-only extent at position zero");
        check(first.code().limit() == 4, "first function size");
        byte[] firstCode = new byte[4];
        first.code().get(firstCode);
        check(Arrays.equals(firstCode, new byte[]{0x48, (byte) 0x89, (byte) 0xf8, (byte) 0xc3}), "first function bytes");
        check(image.function(31).offset() == 0x8c, "last delta in the first block");
        check(image.function(32).offset() == 0x1000, "first absolute offset");
        BunAotImage.Extent last = image.function(33);
        check(last.offset() == 0x11010 && last.code().limit() == 4, "last extent uses the end marker");
    }

    private static void rejects(Path fixture, ByteBuffer data, String message) throws IOException {
        Files.write(fixture, data.array());
        try {
            BunAotImage.read(fixture);
        } catch (IllegalArgumentException error) {
            check(error.getMessage().contains(message), "expected " + message + ", got " + error.getMessage());
            return;
        }
        throw new AssertionError("accepted corrupt input, expected " + message);
    }

    private static void check(boolean condition, String detail) {
        if (!condition) {
            throw new AssertionError(detail);
        }
    }
}
