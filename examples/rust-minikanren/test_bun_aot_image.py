import struct
import tempfile
import unittest
from pathlib import Path

from bun_aot_image import BunAotImage


# Keep these offsets independent of the reader's constants. Prefix the
# image with a fake magic marker, as can happen with bundled data.
BUN_OFFSET = 0x1000
IMAGE_OFFSET = BUN_OFFSET + 0x4000
CODE_OFFSET = IMAGE_OFFSET + 0x4000
STARTS_OFFSET = IMAGE_OFFSET + 0x250
CODE_ADDRESS = 0x408000


def make_executable():
    image_size = 0x18000
    data = bytearray(IMAGE_OFFSET + image_size)
    data[:7] = b"\x7fELF\x02\x01\x01"
    struct.pack_into("<HHI", data, 16, 2, 62, 1)
    struct.pack_into("<Q", data, 40, 0x40)
    struct.pack_into("<HHH", data, 58, 64, 3, 1)
    struct.pack_into("<IIQQQQIIQQ", data, 0x80, 1, 3, 0, 0, 0x100, 16, 0, 0, 1, 0)
    struct.pack_into(
        "<IIQQQQIIQQ", data, 0xC0, 11, 1, 2, 0x400000, BUN_OFFSET,
        IMAGE_OFFSET + image_size - BUN_OFFSET, 0, 0, 8, 0,
    )
    data[0x100:0x110] = b"\x00.shstrtab\x00.bun\x00"
    data[BUN_OFFSET : BUN_OFFSET + 8] = b"BUNAOT01"
    data[IMAGE_OFFSET : IMAGE_OFFSET + 8] = b"BUNAOT01"
    struct.pack_into("<5Q", data, IMAGE_OFFSET + 32, image_size, 0x4000, 0x14000, 0, 0x14000)
    struct.pack_into("<I", data, IMAGE_OFFSET + 72, 6)
    struct.pack_into("<II", data, IMAGE_OFFSET + 0x78, 0x250, 68 + 8 + 128)
    struct.pack_into("<III", data, IMAGE_OFFSET + 0x150, 34, 0, 0x11014)
    struct.pack_into("<34H", data, STARTS_OFFSET, *range(0, 32 * 4, 4), 0, 0)
    struct.pack_into("<4I", data, STARTS_OFFSET + 68, 0x10, 0x80000002, 0x1000, 0x11010)
    data[CODE_OFFSET + 0x10 : CODE_OFFSET + 0x14] = b"\x48\x89\xF8\xC3"
    data[CODE_OFFSET + 0x11010 : CODE_OFFSET + 0x11014] = b"\x90\x90\x90\xC3"
    return data


class BunAotImageTest(unittest.TestCase):
    def test_reads_normal_and_overflow_blocks(self):
        with tempfile.TemporaryDirectory() as directory:
            executable = Path(directory) / "fixture"
            executable.write_bytes(make_executable())
            image = BunAotImage.from_file(executable)
            self.assertEqual(image.function_count, 34)
            functions = list(image.functions())
            first = functions[0]
            self.assertEqual(first.address, CODE_ADDRESS + 0x10)
            self.assertEqual(bytes(first.code), b"\x48\x89\xF8\xC3")
            self.assertEqual(functions[31].offset, 0x8C)
            self.assertEqual(functions[32].offset, 0x1000)
            last = functions[33]
            self.assertEqual((last.index, last.offset), (33, 0x11010))
            self.assertEqual(bytes(last.code), b"\x90\x90\x90\xC3")

    def test_rejects_non_monotonic_starts(self):
        data = make_executable()
        struct.pack_into("<H", data, STARTS_OFFSET + 2, 0)
        with self.assertRaisesRegex(ValueError, "function offset at index 1"):
            BunAotImage(data)

    def test_rejects_invalid_overflow_index(self):
        data = make_executable()
        struct.pack_into("<I", data, STARTS_OFFSET + 72, 0x8000FFFF)
        with self.assertRaisesRegex(ValueError, "overflow index in FunctionStarts block 1"):
            BunAotImage(data)

    def test_rejects_code_extending_past_image(self):
        data = make_executable() + bytearray(0x20)
        struct.pack_into("<Q", data, 0xC0 + 32, len(data) - BUN_OFFSET)
        struct.pack_into("<Q", data, IMAGE_OFFSET + 48, 0x14020)
        with self.assertRaisesRegex(ValueError, "native code extent"):
            BunAotImage(data)

    def test_rejects_unsupported_version(self):
        data = make_executable()
        struct.pack_into("<I", data, IMAGE_OFFSET + 72, 7)
        with self.assertRaisesRegex(ValueError, "unsupported Bun AOT image version 7"):
            BunAotImage(data)


if __name__ == "__main__":
    unittest.main()
