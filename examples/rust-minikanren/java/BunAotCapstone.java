import static java.lang.foreign.MemoryLayout.PathElement.groupElement;
import static java.lang.foreign.ValueLayout.ADDRESS;
import static java.lang.foreign.ValueLayout.JAVA_BOOLEAN;
import static java.lang.foreign.ValueLayout.JAVA_BYTE;
import static java.lang.foreign.ValueLayout.JAVA_INT;
import static java.lang.foreign.ValueLayout.JAVA_LONG;
import static java.lang.foreign.ValueLayout.JAVA_SHORT;

import java.lang.foreign.Arena;
import java.lang.foreign.FunctionDescriptor;
import java.lang.foreign.Linker;
import java.lang.foreign.MemoryLayout;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.SymbolLookup;
import java.lang.invoke.MethodHandle;
import java.nio.file.Path;

/** The Capstone 5 C disassembly API on a 64-bit host. */
final class BunAotCapstone {
    private static final int CS_ARCH_X86 = 3;
    private static final int CS_MODE_64 = 1 << 3;
    // cs_insn in capstone/capstone.h. The sizes are part of the Capstone 5 ABI.
    private static final MemoryLayout INSTRUCTION = MemoryLayout.structLayout(
                    JAVA_INT, MemoryLayout.paddingLayout(4), JAVA_LONG.withName("address"), JAVA_SHORT.withName("size"),
                    MemoryLayout.sequenceLayout(24, JAVA_BYTE), MemoryLayout.sequenceLayout(32, JAVA_BYTE).withName("mnemonic"),
                    MemoryLayout.sequenceLayout(160, JAVA_BYTE).withName("operands"), MemoryLayout.paddingLayout(6), ADDRESS);
    private static final long INSTRUCTION_ADDRESS = INSTRUCTION.byteOffset(groupElement("address"));
    private static final long INSTRUCTION_SIZE = INSTRUCTION.byteOffset(groupElement("size"));
    private static final long MNEMONIC = INSTRUCTION.byteOffset(groupElement("mnemonic"));
    private static final long OPERANDS = INSTRUCTION.byteOffset(groupElement("operands"));

    private final MethodHandle open;
    private final MethodHandle close;
    private final MethodHandle allocate;
    private final MethodHandle free;
    private final MethodHandle iterate;

    BunAotCapstone(Path library) {
        if (ADDRESS.byteSize() != 8) {
            throw new IllegalArgumentException("Capstone requires a 64-bit host");
        }
        SymbolLookup symbols;
        try {
            symbols = library == null
                            ? SymbolLookup.libraryLookup(System.mapLibraryName("capstone"), Arena.global())
                            : SymbolLookup.libraryLookup(library.toAbsolutePath(), Arena.global());
        } catch (IllegalArgumentException ex) {
            throw new IllegalArgumentException("cannot load Capstone 5; pass its library path with --capstone", ex);
        }
        checkVersion(bind(symbols, "cs_version", FunctionDescriptor.of(JAVA_INT, ADDRESS, ADDRESS)));
        open = bind(symbols, "cs_open", FunctionDescriptor.of(JAVA_INT, JAVA_INT, JAVA_INT, ADDRESS));
        close = bind(symbols, "cs_close", FunctionDescriptor.of(JAVA_INT, ADDRESS));
        allocate = bind(symbols, "cs_malloc", FunctionDescriptor.of(ADDRESS, JAVA_LONG));
        free = bind(symbols, "cs_free", FunctionDescriptor.ofVoid(ADDRESS, JAVA_LONG));
        iterate = bind(symbols, "cs_disasm_iter", FunctionDescriptor.of(JAVA_BOOLEAN, JAVA_LONG, ADDRESS, ADDRESS, ADDRESS, ADDRESS));
    }

    private static MethodHandle bind(SymbolLookup symbols, String name, FunctionDescriptor descriptor) {
        var symbol = symbols.find(name).orElseThrow(() -> new IllegalArgumentException("Capstone has no symbol " + name));
        return Linker.nativeLinker().downcallHandle(symbol, descriptor);
    }

    private static void checkVersion(MethodHandle version) {
        int api;
        try {
            api = (int) version.invokeExact(MemorySegment.NULL, MemorySegment.NULL);
        } catch (Throwable ex) {
            throw nativeFailure(ex);
        }
        if (api >>> 8 != 5) {
            throw new IllegalArgumentException("expected Capstone 5, found API " + (api >>> 8) + "." + (api & 255));
        }
    }

    private static RuntimeException nativeFailure(Throwable cause) {
        if (cause instanceof RuntimeException error) {
            return error;
        }
        if (cause instanceof Error error) {
            throw error;
        }
        return new IllegalStateException("Capstone call failed", cause);
    }

    Decoder newDecoder() {
        return new Decoder();
    }

    final class Decoder implements AutoCloseable {
        private final Arena arena = Arena.ofConfined();
        private final MemorySegment handle = arena.allocate(JAVA_LONG);
        private final MemorySegment cursor = arena.allocate(ADDRESS);
        private final MemorySegment size = arena.allocate(JAVA_LONG);
        private final MemorySegment pc = arena.allocate(JAVA_LONG);
        private final MemorySegment instruction;

        private Decoder() {
            try {
                check((int) open.invokeExact(CS_ARCH_X86, CS_MODE_64, handle), "open x86-64 decoder");
                var pointer = (MemorySegment) allocate.invokeExact(handle.get(JAVA_LONG, 0));
                if (pointer.equals(MemorySegment.NULL)) {
                    throw new IllegalStateException("Capstone could not allocate an instruction");
                }
                instruction = pointer.reinterpret(INSTRUCTION.byteSize());
            } catch (Throwable ex) {
                try {
                    if (handle.get(JAVA_LONG, 0) != 0) {
                        check((int) close.invokeExact(handle), "close decoder");
                    }
                } catch (Throwable failure) {
                    ex.addSuppressed(failure);
                } finally {
                    arena.close();
                }
                throw nativeFailure(ex);
            }
        }

        BunAotNative.Instruction decode(MemorySegment code, int offset, long address) {
            cursor.set(ADDRESS, 0, code.asSlice(offset));
            size.set(JAVA_LONG, 0, code.byteSize() - offset);
            pc.set(JAVA_LONG, 0, address);
            try {
                if (!(boolean) iterate.invokeExact(handle.get(JAVA_LONG, 0), cursor, size, pc, instruction)) {
                    return null;
                }
            } catch (Throwable ex) {
                throw nativeFailure(ex);
            }
            return new BunAotNative.Instruction(instruction.get(JAVA_LONG, INSTRUCTION_ADDRESS),
                            Short.toUnsignedInt(instruction.get(JAVA_SHORT, INSTRUCTION_SIZE)),
                            instruction.getString(MNEMONIC), instruction.getString(OPERANDS));
        }

        @Override
        public void close() {
            try {
                free.invokeExact(instruction, 1L);
                check((int) close.invokeExact(handle), "close decoder");
            } catch (Throwable ex) {
                throw nativeFailure(ex);
            } finally {
                arena.close();
            }
        }
    }

    private static void check(int status, String operation) {
        if (status != 0) {
            throw new IllegalStateException("Capstone could not " + operation + " (error " + status + ")");
        }
    }
}
