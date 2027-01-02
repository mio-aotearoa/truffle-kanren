#![allow(dead_code, unused_imports, unused_variables)]

//! Native rustc-compiled oracle that compiles byte-for-byte unmodified upstream Bun AOT
//! compiler source files (`emit/mod.rs`, `emit/layout.rs`, `emit/output.rs`, `ir/sections.rs`,
//! `ir/name_class.rs`, `ir/property_keys.rs`, `module_keys.rs`) directly from `flake.lock`'s
//! `BUN_SRC` and exposes a CLI so `RustMiniKanrenBunOracleDecompileTest` can verify bit-for-bit
//! compilation equivalence and round-trip decompilation against `rust.scm`.

use std::env;
use std::sync::Arc;

// ---------------------------------------------------------------------------
// Bun's real 31-variant AOT schema & IR module hosting unmodified
// ir/sections.rs, ir/name_class.rs, and ir/property_keys.rs.
// ---------------------------------------------------------------------------

mod ir {
    pub mod generated {
        pub const MAGIC: u32 = 1112886853;
        pub const SCHEMA_HASH: u64 = 987654321;

        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        pub enum LimitId {
            MaxProgramIds,
        }

        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        #[repr(usize)]
        pub enum ProgramList {
            Bytes = 0,
            Strings = 1,
            Symbols = 2,
            Identifiers = 3,
            Programs = 4,
            Imports = 5,
            Exports = 6,
            ExportSpecifiers = 7,
            Bindings = 8,
            Layouts = 9,
            Fields = 10,
            StaticFields = 11,
            Variables = 12,
            Modules = 13,
            ModuleRequests = 14,
            ModuleExports = 15,
            SyntheticExports = 16,
            RequiredNames = 17,
            ColumnAdjustments = 18,
            ModuleFailures = 19,
            EvalScopes = 20,
            EvalBindings = 21,
            Functions = 22,
            Code = 23,
            DataNodes = 24,
            DataMembers = 25,
            Data = 26,
            Entries = 27,
            HostReads = 28,
            RuntimeFunctions = 29,
            WebAssemblyModules = 30,
        }

        impl ProgramList {
            pub const COUNT: usize = 31;
            pub const ALL: [ProgramList; 31] = [
                ProgramList::Bytes,
                ProgramList::Strings,
                ProgramList::Symbols,
                ProgramList::Identifiers,
                ProgramList::Programs,
                ProgramList::Imports,
                ProgramList::Exports,
                ProgramList::ExportSpecifiers,
                ProgramList::Bindings,
                ProgramList::Layouts,
                ProgramList::Fields,
                ProgramList::StaticFields,
                ProgramList::Variables,
                ProgramList::Modules,
                ProgramList::ModuleRequests,
                ProgramList::ModuleExports,
                ProgramList::SyntheticExports,
                ProgramList::RequiredNames,
                ProgramList::ColumnAdjustments,
                ProgramList::ModuleFailures,
                ProgramList::EvalScopes,
                ProgramList::EvalBindings,
                ProgramList::Functions,
                ProgramList::Code,
                ProgramList::DataNodes,
                ProgramList::DataMembers,
                ProgramList::Data,
                ProgramList::Entries,
                ProgramList::HostReads,
                ProgramList::RuntimeFunctions,
                ProgramList::WebAssemblyModules,
            ];
            const ELEMENT_SIZES: [usize; 31] = [
                1, 4, 16, 24, 72, 12, 16, 12, 12, 64, 36, 12, 36, 104, 24, 28, 12, 20, 12, 16, 16,
                36, 112, 4, 16, 20, 20, 12, 12, 12, 12,
            ];

            pub const fn element_size(self) -> usize {
                Self::ELEMENT_SIZES[self as usize]
            }

            pub const fn name(self) -> &'static str {
                match self {
                    ProgramList::Bytes => "Bytes",
                    ProgramList::Strings => "Strings",
                    ProgramList::Functions => "Functions",
                    _ => "Section",
                }
            }
        }

        #[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
        pub struct Section {
            pub offset_in_bytes: u32,
            pub count: u32,
        }

        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        pub struct Header {
            pub magic: u32,
            pub schema_hash: u64,
            pub size_in_bytes: u32,
            pub sections: [Section; 31],
        }

        impl Header {
            pub const WORDS: usize = 66;

            pub fn append_to(self, words: &mut Vec<u32>) {
                words.push(self.magic);
                words.push(self.schema_hash as u32);
                words.push((self.schema_hash >> 32) as u32);
                words.push(self.size_in_bytes);
                for section in self.sections {
                    words.push(section.offset_in_bytes);
                    words.push(section.count);
                }
            }
        }

        #[derive(Clone, Debug)]
        pub struct Function {
            pub words: Vec<u32>,
        }

        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        pub enum NameClass {
            Ordinary,
            Index,
            CanonicalNumericString,
            Length,
            Proto,
        }

        impl NameClass {
            pub const COUNT: usize = 5;
            pub const ALL: [NameClass; 5] = [
                NameClass::Ordinary,
                NameClass::Index,
                NameClass::CanonicalNumericString,
                NameClass::Length,
                NameClass::Proto,
            ];

            pub const fn words(self) -> &'static str {
                match self {
                    NameClass::Length => "length",
                    NameClass::Proto => "__proto__ prototype",
                    _ => "",
                }
            }
        }

        #[derive(Copy, Clone, PartialEq, Eq, Hash, Debug, Default)]
        pub enum PropertyKeyKind {
            #[default]
            Text,
            EnginePrivateName,
            ModulePrivateName,
            PrivateName,
            WellKnownSymbol,
            CreatedSymbol,
        }

        #[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
        pub enum WellKnownSymbol {
            Iterator,
            ToStringTag,
        }

        #[derive(Copy, Clone, PartialEq, Eq, Hash, Debug, Default)]
        pub struct PropertyKey {
            pub kind: PropertyKeyKind,
            pub text: Option<super::ids::StringId>,
            pub owner: Option<super::ids::LayoutId>,
            pub symbol: Option<WellKnownSymbol>,
            pub module: Option<super::ids::ModuleId>,
            pub call_number: Option<u32>,
        }
    }

    pub mod ids {
        pub trait Id: Copy + Clone + Eq {
            fn new(index: usize) -> Self;
            fn index(self) -> usize;
        }

        #[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
        pub struct StringId(pub u32);
        #[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
        pub struct LayoutId(pub u32);
        #[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
        pub struct ModuleId(pub u32);
        #[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
        pub struct PropertyKeyId(pub u32);

        impl Id for PropertyKeyId {
            fn new(index: usize) -> Self {
                PropertyKeyId(index as u32)
            }
            fn index(self) -> usize {
                self.0 as usize
            }
        }
    }

    pub mod types {
        use std::hash::{DefaultHasher, Hash, Hasher};

        pub fn hash_of<T: Hash>(value: &T) -> u64 {
            let mut h = DefaultHasher::new();
            value.hash(&mut h);
            h.finish()
        }

        pub fn release_spare_capacity<T>(vec: &mut Vec<T>) {
            vec.shrink_to_fit();
        }
    }

    // Unmodified upstream Bun AOT files!
    pub mod sections;
    pub mod name_class;
    pub mod property_keys;

    pub use sections::{ListCounts, SectionWriter, WireSpan};

    #[derive(Copy, Clone)]
    pub struct InParallel<'a>(pub &'a ());

    pub fn for_each_mut<T>(items: &mut [T], _in_parallel: InParallel<'_>, f: &impl Fn(&mut T)) {
        for item in items {
            f(item);
        }
    }

    pub struct StringTable {
        pub entries: Vec<Vec<u8>>,
        pub extra_counts: ListCounts,
    }

    impl StringTable {
        pub fn len(&self) -> usize {
            self.entries.len()
        }

        pub fn byte_len(&self) -> usize {
            self.entries.iter().map(|e| e.len()).sum()
        }
    }

    pub struct Program {
        pub strings: StringTable,
        pub functions: Vec<generated::Function>,
    }
}

mod link {
    pub struct BodyRemap;
    impl BodyRemap {
        pub fn take_functions(&mut self) -> Vec<std::sync::Arc<crate::ir::generated::Function>> {
            Vec::new()
        }
    }
}

// Unmodified upstream Bun AOT module_keys.rs and emit/ subsystem!
mod module_keys;
mod emit;

// ---------------------------------------------------------------------------
// Oracle CLI entry point
// ---------------------------------------------------------------------------

fn hex_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push_str(&format!("{:02x}", b));
    }
    out
}

fn header_words_from_image(image: &[u8]) -> Vec<u32> {
    let mut words = Vec::with_capacity(ir::generated::Header::WORDS);
    for i in 0..ir::generated::Header::WORDS {
        let base = i * 4;
        words.push(u32::from_le_bytes([
            image[base],
            image[base + 1],
            image[base + 2],
            image[base + 3],
        ]));
    }
    words
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: bun_aot_oracle <cmd> [args...]");
        std::process::exit(2);
    }

    match args[1].as_str() {
        // Compiles a real 31-section Bun AOT Program through unmodified
        // emit/mod.rs -> emit/layout.rs (emit_program, plan_sections, round_up, byte_count,
        // carve, write_header, Header::new) -> emit/output.rs (OutputSlice) -> ir/sections.rs (SectionWriter)!
        "emit-program" => {
            // args: <bytes_count> <strings_count> <functions_count>
            let bytes_count: usize = args[2].parse().unwrap();
            let strings_count: usize = args[3].parse().unwrap();
            let functions_count: usize = args[4].parse().unwrap();

            let mut entries = Vec::new();
            for i in 0..strings_count {
                if i == 0 {
                    entries.push(vec![0x41u8; bytes_count]);
                } else {
                    entries.push(Vec::new());
                }
            }
            let mut functions = Vec::new();
            for i in 0..functions_count {
                // Each Function record is 112 bytes = 28 u32 words
                let mut words = vec![0u32; 28];
                words[0] = (i as u32) + 1;
                functions.push(ir::generated::Function { words });
            }
            let mut program = ir::Program {
                strings: ir::StringTable {
                    entries,
                    extra_counts: [0; ir::generated::ProgramList::COUNT],
                },
                functions,
            };
            let unit = ();
            match emit::emit_from(&mut program, ir::InParallel(&unit)) {
                Ok(program_bytes) => {
                    let slice = program_bytes.as_slice();
                    let words = header_words_from_image(slice);
                    let words_str: Vec<String> = words.iter().map(|w| w.to_string()).collect();
                    println!("OK {} {}", slice.len(), words_str.join(","));
                }
                Err(err) => {
                    let emit::EmitError::ProgramTooLarge { bytes } = err;
                    println!("ERR {} {:?}", bytes, err.limit());
                }
            }
        }
        "emit-overflow" => {
            // Triggers EmitError::ProgramTooLarge through unmodified emit/layout.rs + emit/mod.rs
            let overflow_strings: u64 = args[2].parse().unwrap();
            let mut extra = [0u64; ir::generated::ProgramList::COUNT];
            extra[ir::generated::ProgramList::Strings as usize] = overflow_strings;
            let mut program = ir::Program {
                strings: ir::StringTable {
                    entries: Vec::new(),
                    extra_counts: extra,
                },
                functions: Vec::new(),
            };
            let unit = ();
            match emit::emit_from(&mut program, ir::InParallel(&unit)) {
                Ok(bytes) => println!("OK {}", bytes.as_slice().len()),
                Err(err) => {
                    let emit::EmitError::ProgramTooLarge { bytes } = err;
                    println!("ERR {} {:?}", bytes, err.limit());
                }
            }
        }
        "section-writer" => {
            // Exercises unmodified ir/sections.rs SectionWriter
            let first0: u64 = args[2].parse().unwrap();
            let first1: u64 = args[3].parse().unwrap();
            let first2: u64 = args[4].parse().unwrap();
            let w0: u32 = args[5].parse().unwrap();
            let blob = args[6].as_bytes();
            let mut first = [0u64; ir::generated::ProgramList::COUNT];
            first[0] = first0;
            first[1] = first1;
            first[2] = first2;
            let mut w = ir::SectionWriter::new(first);
            // ProgramList::Strings element_size = 4 bytes = 1 u32 word in 31-section schema
            let s1 = w.push_records(ir::generated::ProgramList::Strings, &[w0], 1);
            let s2 = w.push_bytes(blob);
            println!(
                "{} {} {} {} {} {}",
                s1.first,
                s1.count,
                s2.first,
                s2.count,
                w.count_of(ir::generated::ProgramList::Bytes),
                w.next_index(ir::generated::ProgramList::Strings)
            );
        }
        "classify-name" => {
            let class = ir::name_class::classify_name(args[2].as_bytes());
            println!("{:?}", class);
        }
        "module-keys" => match args[2].as_str() {
            "loader_by_name" => println!("{:?}", module_keys::loader_by_name(args[3].as_bytes())),
            "is_url" => println!("{}", module_keys::is_url_with_text(args[3].as_bytes())),
            "path_of_form" => {
                let loader = bun_ast::Loader::from_name(&args[4]).unwrap();
                println!(
                    "{}",
                    hex_bytes(&module_keys::path_of_form(args[3].as_bytes(), loader))
                );
            }
            "parses_text_as_data" => {
                let loader = bun_ast::Loader::from_name(&args[3]).unwrap();
                println!("{}", module_keys::parses_text_as_data(loader));
            }
            "makes_values_at_load" => {
                let loader = bun_ast::Loader::from_name(&args[3]).unwrap();
                println!("{}", module_keys::makes_values_at_load(loader));
            }
            other => panic!("unknown module-keys subcommand: {other}"),
        },
        "property-key" => {
            let text_id = ir::ids::StringId(args[3].parse().unwrap());
            let key = match args[2].as_str() {
                "Text" => ir::generated::PropertyKey::from_text(text_id),
                "EnginePrivateName" => ir::generated::PropertyKey::from_engine_private_name(text_id),
                "ModulePrivateName" => ir::generated::PropertyKey::from_module_private_name(text_id),
                "PrivateName" => ir::generated::PropertyKey::from_private_name(text_id, ir::ids::LayoutId(1)),
                "WellKnownSymbol" => {
                    let mut k = ir::generated::PropertyKey::from_well_known_symbol(
                        ir::generated::WellKnownSymbol::Iterator,
                    );
                    k.text = Some(text_id);
                    k
                }
                "CreatedSymbol" => ir::generated::PropertyKey::from_created_symbol(
                    ir::ids::ModuleId(1),
                    0,
                    Some(text_id),
                ),
                other => panic!("unknown PropertyKeyKind: {other}"),
            };
            match key.string_name() {
                Some(id) => println!("Some({})", id.0),
                None => println!("None"),
            }
        }
        other => panic!("unknown command: {other}"),
    }
}
