"""Read function extents from a Bun native AOT v6 image in a Linux x86-64 ELF."""

import mmap
import struct
from array import array
from dataclasses import dataclass


_ELF_HEADER = struct.Struct("<16sHHIQQQIHHHHHH")
_ELF_SECTION = struct.Struct("<IIQQQQIIQQ")
_BUN_SECTION_NAME = b".bun\x00"
_IMAGE_MAGIC = b"BUNAOT01"
_IMAGE_VERSION = 6
_IMAGE_PAGE_SIZE = 16384
_IMAGE_SECTIONS_OFFSET = 0x70
_IMAGE_SECTION_COUNT = 28
_FUNCTION_COUNTS_OFFSET = _IMAGE_SECTIONS_OFFSET + 8 * _IMAGE_SECTION_COUNT
_FUNCTION_STARTS_SECTION = 1
_FUNCTIONS_PER_BLOCK = 32
_OVERFLOW_BLOCK = 0x80000000


@dataclass(frozen=True, slots=True)
class Function:
    index: int
    address: int
    offset: int
    code: memoryview


def _bun_section(data):
    if len(data) < _ELF_HEADER.size:
        raise ValueError("truncated ELF header")
    ident, kind, machine, version, _, _, headers, _, _, _, _, stride, count, names = (
        _ELF_HEADER.unpack_from(data)
    )
    if ident[:7] != b"\x7fELF\x02\x01\x01" or kind not in (2, 3) or machine != 62 or version != 1:
        raise ValueError("expected a little-endian x86-64 ELF executable")
    if not headers or stride < _ELF_SECTION.size or headers + stride > len(data):
        raise ValueError("missing or truncated ELF section table")

    # ELF stores extended section counts and string-table indexes in section zero.
    null_header = _ELF_SECTION.unpack_from(data, headers)
    if count == 0:
        count = null_header[5]
    if names == 0xFFFF:
        names = null_header[6]
    if not 0 < names < count or headers + stride * count > len(data):
        raise ValueError("invalid ELF section table")

    _, kind, _, _, strings, strings_size, *_ = _ELF_SECTION.unpack_from(
        data, headers + names * stride
    )
    if kind != 3 or strings + strings_size > len(data):
        raise ValueError("invalid ELF section names")

    sections = []
    for index in range(1, count):
        name, kind, _, address, offset, size, *_ = _ELF_SECTION.unpack_from(
            data, headers + index * stride
        )
        name_end = name + len(_BUN_SECTION_NAME)
        if name_end > strings_size:
            continue
        if data[strings + name : strings + name_end] != _BUN_SECTION_NAME:
            continue
        if kind != 1 or offset + size > len(data):
            raise ValueError("invalid ELF .bun section")
        sections.append((offset, size, address))
    if len(sections) != 1:
        raise ValueError(f"expected one ELF .bun section, found {len(sections)}")
    return sections[0]


def _find_image(data, start, size):
    end = start + size
    candidates = []
    offset = data.find(_IMAGE_MAGIC, start, end)
    while 0 <= offset and offset + 76 <= end:
        image_size, code_offset = struct.unpack_from("<QQ", data, offset + 32)
        if (
            0 < code_offset < image_size <= end - offset
            and code_offset % _IMAGE_PAGE_SIZE == 0
            and image_size % _IMAGE_PAGE_SIZE == 0
        ):
            candidates.append(offset)
            # A matching payload can contain a literal copy of the image magic.
            offset += image_size
        else:
            offset += len(_IMAGE_MAGIC)
        offset = data.find(_IMAGE_MAGIC, offset, end)
    if len(candidates) != 1:
        raise ValueError(f"expected one native Bun AOT image, found {len(candidates)}")
    return candidates[0]


def _read_function_starts(data, table, table_size, count, functions_end):
    # Each block has a 32-bit base and up to 32 unsigned 16-bit deltas.
    # Bases with the high bit set point into the same array of 32-bit words,
    # past the base table, where absolute offsets replace the deltas.
    deltas_size = (count * 2 + 3) & ~3
    blocks = (count + _FUNCTIONS_PER_BLOCK - 1) // _FUNCTIONS_PER_BLOCK
    bases_size = table_size - deltas_size
    if bases_size < blocks * 4 or bases_size % 4:
        raise ValueError("invalid Bun AOT FunctionStarts table size")
    bases = table + deltas_size
    starts = array("I")
    previous = -1
    for block in range(blocks):
        first = block * _FUNCTIONS_PER_BLOCK
        stop = min(first + _FUNCTIONS_PER_BLOCK, count)
        base = struct.unpack_from("<I", data, bases + block * 4)[0]
        if base & _OVERFLOW_BLOCK:
            overflow = base ^ _OVERFLOW_BLOCK
            if overflow < blocks or (overflow + stop - first) * 4 > bases_size:
                raise ValueError(f"invalid overflow index in FunctionStarts block {block}")
            offsets = struct.unpack_from(f"<{stop - first}I", data, bases + overflow * 4)
        else:
            deltas = struct.unpack_from(f"<{stop - first}H", data, table + first * 2)
            offsets = (base + delta for delta in deltas)
        for offset in offsets:
            if not previous < offset < functions_end:
                raise ValueError(f"invalid Bun AOT function offset at index {len(starts)}")
            starts.append(offset)
            previous = offset
    starts.append(functions_end)
    return starts


class BunAotImage:
    """The image's native code, indexed by its function-start table.

    Function addresses use the ELF's link-time addresses. Extents end at the
    next recorded start or the table's end marker, so they can include padding
    or shared code after a function body.
    """

    @classmethod
    def from_file(cls, path):
        with open(path, "rb") as file:
            if file.seek(0, 2) == 0:
                raise ValueError("empty ELF file")
            data = mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ)
        try:
            return cls(data)
        except BaseException:
            data.close()
            raise

    def __init__(self, data):
        bun_offset, bun_size, bun_address = _bun_section(data)
        image = _find_image(data, bun_offset, bun_size)
        image_size, code_offset, code_size, _, executable_size = struct.unpack_from(
            "<5Q", data, image + 32
        )
        version = struct.unpack_from("<I", data, image + 72)[0]
        if version != _IMAGE_VERSION:
            raise ValueError(f"unsupported Bun AOT image version {version}, expected {_IMAGE_VERSION}")
        if executable_size > code_size or code_offset + code_size > image_size:
            raise ValueError("invalid Bun AOT native code extent")

        starts_offset, starts_size = struct.unpack_from(
            "<II", data, image + _IMAGE_SECTIONS_OFFSET + 8 * _FUNCTION_STARTS_SECTION
        )
        count, _, functions_end = struct.unpack_from("<III", data, image + _FUNCTION_COUNTS_OFFSET)
        if functions_end > executable_size:
            raise ValueError("Bun AOT functions extend past executable code")
        if starts_size and (
            starts_offset < _FUNCTION_COUNTS_OFFSET + 12 or starts_offset + starts_size > code_offset
        ):
            raise ValueError("invalid Bun AOT FunctionStarts table extent")
        self._starts = _read_function_starts(data, image + starts_offset, starts_size, count, functions_end)
        self._data = data
        self._code_file_offset = image + code_offset
        self._code_address = bun_address + self._code_file_offset - bun_offset

    @property
    def function_count(self):
        return len(self._starts) - 1

    def function(self, index):
        if not 0 <= index < self.function_count:
            raise IndexError(index)
        start, end = self._starts[index], self._starts[index + 1]
        file_start = self._code_file_offset + start
        return Function(
            index,
            self._code_address + start,
            start,
            memoryview(self._data)[file_start : file_start + end - start],
        )

    def functions(self):
        for index in range(self.function_count):
            yield self.function(index)
