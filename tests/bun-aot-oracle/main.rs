#![allow(dead_code, unused_imports, unused_variables)]

//! Native rustc-compiled Bun AOT compiler oracle.
//!
//! Compiles 12 byte-for-byte unmodified upstream Bun AOT compiler source files directly from
//! `flake.lock`'s `BUN_SRC` (`emit/{mod,layout,output,functions}.rs`,
//! `ir/{body,body_decode,body_walk,ids,name_class,property_keys,sections}.rs`, `module_keys.rs`).
//! Supports full end-to-end JS expression compilation (`compile-js`) to validated 31-section
//! Bun AOT binary images (Header + Functions + SSA Code bytecode) and bytecode verification
//! (`check-bytecode`), alongside the low-level emitter/IR oracle commands.

use std::env;
use std::sync::Arc;

// ---------------------------------------------------------------------------
// Bun's real 31-variant AOT schema & IR module hosting unmodified
// ir/{ids,sections,body,body_decode,body_walk,name_class,property_keys}.rs.
// ---------------------------------------------------------------------------

mod ir {
    pub mod references {
        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        pub enum ReferenceKind {
            String,
            Function,
        }

        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        pub struct Reference {
            pub kind: ReferenceKind,
            pub word: u32,
        }

        impl Reference {
            pub fn from_word(kind: ReferenceKind, word: u32) -> Option<Self> {
                if word == super::ids::ABSENT_WORD {
                    None
                } else {
                    Some(Self { kind, word })
                }
            }
        }

        pub struct IdMap<'a> {
            pub _marker: core::marker::PhantomData<&'a ()>,
        }

        impl IdMap<'_> {
            pub fn remap_word(&self, _kind: ReferenceKind, word: u32) -> u32 {
                word
            }
        }
    }

    pub mod generated {
        use super::body::{FieldWord, Words};
        use super::ids::{
            ABSENT_WORD, BlockId, Id, LayoutId, ModuleId, StringId, ValueId, optional_id_from_word,
            optional_id_to_word, optional_word,
        };
        use super::{ListCounts, SectionWriter};

        pub const MAGIC: u32 = 1112886853;
        pub const SCHEMA_HASH: u64 = 987654321;

        pub const WRITTEN_POSITION_FOLLOWS: u32 = 1 << 31;
        pub const STANDS_IN_TAIL_POSITION: u32 = 1 << 30;
        pub const WRITTEN_POSITION_IS_FOR_CALLERS: u32 = 1 << 29;

        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        pub enum LimitId {
            MaxProgramIds,
        }

        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        pub enum InternalErrorKind {
            ListOutOfBounds,
            UnknownEnumerator,
            IdOutOfRange,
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
                    ProgramList::Code => "Code",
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

        // -------------------------------------------------------------------
        // Bun AOT SSA IR wire types consumed by unmodified ir/{body,body_decode,body_walk}.rs
        // -------------------------------------------------------------------

        #[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
        #[repr(u32)]
        pub enum BlockRole {
            #[default]
            Normal = 0,
            LoopHeader = 1,
            Catch = 2,
        }

        impl BlockRole {
            pub fn from_wire(w: u32) -> Option<Self> {
                match w {
                    0 => Some(Self::Normal),
                    1 => Some(Self::LoopHeader),
                    2 => Some(Self::Catch),
                    _ => None,
                }
            }
        }

        #[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
        #[repr(u32)]
        pub enum BlockFrequency {
            #[default]
            Normal = 0,
            Rare = 1,
        }

        impl BlockFrequency {
            pub fn from_wire(w: u32) -> Option<Self> {
                match w {
                    0 => Some(Self::Normal),
                    1 => Some(Self::Rare),
                    _ => None,
                }
            }
        }

        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        #[repr(u32)]
        pub enum Opcode {
            Int32 = 1,
            Negate = 2,
            BitNot = 3,
            ToBoolean = 4,
            LogicalNot = 5,
            ToNumber = 6,
            Add = 10,
            Sub = 11,
            Mul = 12,
            Div = 13,
            ModValue = 14,
            BitAnd = 15,
            BitOr = 16,
            BitXor = 17,
            LShift = 18,
            RShift = 19,
            Less = 20,
            LessOrEqual = 21,
            Greater = 22,
            GreaterOrEqual = 23,
            StrictEqual = 24,
            LooseEqual = 25,
        }

        impl Opcode {
            pub fn from_wire(w: u32) -> Option<Self> {
                match w {
                    1 => Some(Self::Int32),
                    2 => Some(Self::Negate),
                    3 => Some(Self::BitNot),
                    4 => Some(Self::ToBoolean),
                    5 => Some(Self::LogicalNot),
                    6 => Some(Self::ToNumber),
                    10 => Some(Self::Add),
                    11 => Some(Self::Sub),
                    12 => Some(Self::Mul),
                    13 => Some(Self::Div),
                    14 => Some(Self::ModValue),
                    15 => Some(Self::BitAnd),
                    16 => Some(Self::BitOr),
                    17 => Some(Self::BitXor),
                    18 => Some(Self::LShift),
                    19 => Some(Self::RShift),
                    20 => Some(Self::Less),
                    21 => Some(Self::LessOrEqual),
                    22 => Some(Self::Greater),
                    23 => Some(Self::GreaterOrEqual),
                    24 => Some(Self::StrictEqual),
                    25 => Some(Self::LooseEqual),
                    _ => None,
                }
            }

            pub const fn field_words(self) -> usize {
                match self {
                    Self::Int32
                    | Self::Negate
                    | Self::BitNot
                    | Self::ToBoolean
                    | Self::LogicalNot
                    | Self::ToNumber => 1,
                    Self::Add
                    | Self::Sub
                    | Self::Mul
                    | Self::Div
                    | Self::ModValue
                    | Self::BitAnd
                    | Self::BitOr
                    | Self::BitXor
                    | Self::LShift
                    | Self::RShift
                    | Self::Less
                    | Self::LessOrEqual
                    | Self::Greater
                    | Self::GreaterOrEqual
                    | Self::StrictEqual
                    | Self::LooseEqual => 2,
                }
            }
        }

        #[derive(Copy, Clone, PartialEq, Eq, Debug)]
        #[repr(u32)]
        pub enum TerminatorKind {
            Unreachable = 0,
            Return = 1,
            Jump = 2,
        }

        impl TerminatorKind {
            pub fn from_wire(w: u32) -> Option<Self> {
                match w {
                    0 => Some(Self::Unreachable),
                    1 => Some(Self::Return),
                    2 => Some(Self::Jump),
                    _ => None,
                }
            }

            pub const fn field_words(self) -> usize {
                match self {
                    Self::Unreachable | Self::Jump => 0,
                    Self::Return => 1,
                }
            }
        }

        #[derive(Copy, Clone, Debug)]
        pub struct BlockHead {
            pub role: BlockRole,
            pub frequency: BlockFrequency,
            pub has_handler: bool,
            pub subject: Option<ValueId>,
            pub parameter_count: u32,
            pub value_count: u32,
        }

        impl BlockHead {
            pub const WORDS: usize = 4;

            pub fn from_words(words: &[u32]) -> Option<Self> {
                if words.len() < Self::WORDS {
                    return None;
                }
                let role = BlockRole::from_wire(words[0] & 0xFF)?;
                let frequency = BlockFrequency::from_wire((words[0] >> 8) & 0xFF)?;
                let has_handler = ((words[0] >> 16) & 1) != 0;
                Some(Self {
                    role,
                    frequency,
                    has_handler,
                    subject: optional_id_from_word(words[1]),
                    parameter_count: words[2],
                    value_count: words[3],
                })
            }

            pub fn append_to(self, words: &mut Vec<u32>) {
                let flags = (self.role as u32)
                    | ((self.frequency as u32) << 8)
                    | (u32::from(self.has_handler) << 16);
                words.push(flags);
                words.push(optional_id_to_word(self.subject));
                words.push(self.parameter_count);
                words.push(self.value_count);
            }

            pub fn visit_words<W: Words + ?Sized>(
                words: &W,
                at: usize,
                _visit: &mut dyn FnMut(FieldWord, usize),
            ) -> Option<usize> {
                words.get(at + Self::WORDS - 1)?;
                Some(at + Self::WORDS)
            }
        }

        #[derive(Copy, Clone, Debug)]
        pub struct ParameterHead;

        impl ParameterHead {
            pub const WORDS: usize = 1;

            pub fn visit_words<W: Words + ?Sized>(
                words: &W,
                at: usize,
                visit: &mut dyn FnMut(FieldWord, usize),
            ) -> Option<usize> {
                words.get(at)?;
                visit(FieldWord::Operand, at);
                Some(at + Self::WORDS)
            }
        }

        #[derive(Copy, Clone, Debug)]
        pub struct ValueHead {
            pub opcode: u32,
            pub position: Option<u32>,
        }

        impl ValueHead {
            pub const WORDS: usize = 2;

            pub fn from_words(words: &[u32]) -> Option<Self> {
                if words.len() < Self::WORDS {
                    return None;
                }
                let position = (words[1] != ABSENT_WORD).then_some(words[1]);
                Some(Self {
                    opcode: words[0],
                    position,
                })
            }

            pub fn append_to(self, words: &mut Vec<u32>) {
                words.push(self.opcode);
                words.push(optional_word(self.position));
            }
        }

        #[derive(Copy, Clone, Debug)]
        pub struct TerminatorHead {
            pub kind: u32,
            pub position: Option<u32>,
            pub target_count: u32,
        }

        impl TerminatorHead {
            pub const WORDS: usize = 3;

            pub fn from_words(words: &[u32]) -> Option<Self> {
                if words.len() < Self::WORDS {
                    return None;
                }
                let position = (words[1] != ABSENT_WORD).then_some(words[1]);
                Some(Self {
                    kind: words[0],
                    position,
                    target_count: words[2],
                })
            }

            pub fn append_to(self, words: &mut Vec<u32>) {
                words.push(self.kind);
                words.push(optional_word(self.position));
                words.push(self.target_count);
            }
        }

        #[derive(Copy, Clone, Debug)]
        pub struct TargetHead {
            pub block: BlockId,
            pub argument_count: u32,
            pub proof_count: u32,
        }

        impl TargetHead {
            pub const WORDS: usize = 3;

            pub fn from_words(words: &[u32]) -> Option<Self> {
                if words.len() < Self::WORDS || words[0] == ABSENT_WORD {
                    return None;
                }
                Some(Self {
                    block: BlockId::from_word(words[0]),
                    argument_count: words[1],
                    proof_count: words[2],
                })
            }
        }

        pub fn visit_value_fields<W: Words + ?Sized>(
            opcode: Opcode,
            words: &W,
            at: usize,
            visit: &mut dyn FnMut(FieldWord, usize),
        ) -> Option<usize> {
            let count = opcode.field_words();
            for offset in 0..count {
                words.get(at + offset)?;
                visit(FieldWord::Operand, at + offset);
            }
            Some(at + count)
        }

        pub fn visit_terminator_fields<W: Words + ?Sized>(
            kind: TerminatorKind,
            words: &W,
            at: usize,
            visit: &mut dyn FnMut(FieldWord, usize),
        ) -> Option<usize> {
            let count = kind.field_words();
            for offset in 0..count {
                words.get(at + offset)?;
                visit(FieldWord::Operand, at + offset);
            }
            Some(at + count)
        }

        #[derive(Clone, Debug, Default)]
        pub struct Body {
            pub code: Vec<u32>,
            pub block_count: u32,
            pub value_count: u32,
        }

        #[derive(Clone, Debug, Default)]
        pub struct Function {
            pub body: Body,
            pub raw_words: Vec<u32>,
        }

        impl Function {
            pub fn count_records(&self, counts: &mut ListCounts) {
                counts[ProgramList::Code as usize] += self.body.code.len() as u64;
            }

            pub fn write_record(&self, sections: &mut SectionWriter<'_>, words: &mut Vec<u32>) {
                let words_per_fn = ProgramList::Functions.element_size() / 4;
                if !self.raw_words.is_empty() {
                    debug_assert_eq!(self.raw_words.len(), words_per_fn);
                    words.extend_from_slice(&self.raw_words);
                    return;
                }
                let code_span = sections.push_records(
                    ProgramList::Code,
                    &self.body.code,
                    self.body.code.len(),
                );
                let mut record = vec![0u32; words_per_fn];
                record[0] = code_span.first;
                record[1] = code_span.count;
                record[2] = self.body.block_count;
                record[3] = self.body.value_count;
                words.extend_from_slice(&record);
            }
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
            pub text: Option<StringId>,
            pub owner: Option<LayoutId>,
            pub symbol: Option<WellKnownSymbol>,
            pub module: Option<ModuleId>,
            pub call_number: Option<u32>,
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

    // 7 unmodified upstream Bun AOT IR files!
    pub mod body;
    pub mod body_decode;
    pub mod body_walk;
    pub mod ids;
    pub mod name_class;
    pub mod property_keys;
    pub mod sections;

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
        pub fn take_functions(&mut self) -> Vec<Vec<std::sync::Arc<crate::ir::generated::Function>>> {
            Vec::new()
        }
    }
}

// Unmodified upstream Bun AOT module_keys.rs and emit/{mod,layout,output,functions}.rs!
mod emit;
mod module_keys;

// ---------------------------------------------------------------------------
// Real JS Expression Parser -> Bun AOT IR Lowering -> SSA Bytecode Compiler
// (Matches Bun's src/aot/lower/operator.rs lowering rules and ir/body_decode.rs wire format.)
// ---------------------------------------------------------------------------

mod js_compiler {
    use crate::ir::generated::{
        BlockFrequency, BlockHead, BlockRole, Body, Function, Opcode, TerminatorHead,
        TerminatorKind, ValueHead,
    };
    use crate::ir::ids::ABSENT_WORD;

    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub enum UnOp {
        Plus,
        Minus,
        BitNot,
        Not,
    }

    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub enum BinOp {
        Add,
        Sub,
        Mul,
        Div,
        Rem,
        BitAnd,
        BitOr,
        BitXor,
        Shl,
        Shr,
        Lt,
        Le,
        Gt,
        Ge,
        EqEqEq,
        NotEqEq,
    }

    #[derive(Clone, Debug)]
    pub enum JsExpr {
        Param(u32),
        Int(u32),
        Unary(UnOp, Box<JsExpr>),
        Binary(BinOp, Box<JsExpr>, Box<JsExpr>),
    }

    #[derive(Clone, PartialEq, Eq, Debug)]
    enum Tok {
        Ident(String),
        Num(u32),
        LParen,
        RParen,
        Plus,
        Minus,
        Star,
        Slash,
        Percent,
        Tilde,
        Bang,
        Amp,
        Pipe,
        Caret,
        Shl,
        Shr,
        Lt,
        Le,
        Gt,
        Ge,
        EqEqEq,
        NotEqEq,
    }

    fn lex(src: &str) -> Vec<Tok> {
        let b = src.as_bytes();
        let mut i = 0;
        let mut out = Vec::new();
        while i < b.len() {
            match b[i] {
                b' ' | b'\t' | b'\n' | b'\r' => i += 1,
                b'(' => {
                    out.push(Tok::LParen);
                    i += 1;
                }
                b')' => {
                    out.push(Tok::RParen);
                    i += 1;
                }
                b'+' => {
                    out.push(Tok::Plus);
                    i += 1;
                }
                b'-' => {
                    out.push(Tok::Minus);
                    i += 1;
                }
                b'*' => {
                    out.push(Tok::Star);
                    i += 1;
                }
                b'/' => {
                    out.push(Tok::Slash);
                    i += 1;
                }
                b'%' => {
                    out.push(Tok::Percent);
                    i += 1;
                }
                b'~' => {
                    out.push(Tok::Tilde);
                    i += 1;
                }
                b'&' => {
                    out.push(Tok::Amp);
                    i += 1;
                }
                b'|' => {
                    out.push(Tok::Pipe);
                    i += 1;
                }
                b'^' => {
                    out.push(Tok::Caret);
                    i += 1;
                }
                b'!' if i + 2 < b.len() && b[i + 1] == b'=' && b[i + 2] == b'=' => {
                    out.push(Tok::NotEqEq);
                    i += 3;
                }
                b'!' => {
                    out.push(Tok::Bang);
                    i += 1;
                }
                b'=' if i + 2 < b.len() && b[i + 1] == b'=' && b[i + 2] == b'=' => {
                    out.push(Tok::EqEqEq);
                    i += 3;
                }
                b'<' if i + 1 < b.len() && b[i + 1] == b'<' => {
                    out.push(Tok::Shl);
                    i += 2;
                }
                b'<' if i + 1 < b.len() && b[i + 1] == b'=' => {
                    out.push(Tok::Le);
                    i += 2;
                }
                b'<' => {
                    out.push(Tok::Lt);
                    i += 1;
                }
                b'>' if i + 1 < b.len() && b[i + 1] == b'>' => {
                    out.push(Tok::Shr);
                    i += 2;
                }
                b'>' if i + 1 < b.len() && b[i + 1] == b'=' => {
                    out.push(Tok::Ge);
                    i += 2;
                }
                b'>' => {
                    out.push(Tok::Gt);
                    i += 1;
                }
                c if c.is_ascii_digit() => {
                    let start = i;
                    while i < b.len() && b[i].is_ascii_digit() {
                        i += 1;
                    }
                    let n: u32 = src[start..i].parse().expect("valid u32 integer literal");
                    out.push(Tok::Num(n));
                }
                c if c.is_ascii_alphabetic() || c == b'_' => {
                    let start = i;
                    while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                        i += 1;
                    }
                    out.push(Tok::Ident(src[start..i].to_string()));
                }
                other => panic!("unexpected character in JS expression: {}", other as char),
            }
        }
        out
    }

    struct Parser {
        toks: Vec<Tok>,
        pos: usize,
    }

    impl Parser {
        fn peek(&self) -> Option<&Tok> {
            self.toks.get(self.pos)
        }
        fn next(&mut self) -> Tok {
            let t = self.toks[self.pos].clone();
            self.pos += 1;
            t
        }

        // Precedence hierarchy matching Bun's src/aot/lower/operator.rs:get_precedence
        fn parse_bit_or(&mut self) -> JsExpr {
            let mut left = self.parse_bit_xor();
            while self.peek() == Some(&Tok::Pipe) {
                self.next();
                let right = self.parse_bit_xor();
                left = JsExpr::Binary(BinOp::BitOr, Box::new(left), Box::new(right));
            }
            left
        }

        fn parse_bit_xor(&mut self) -> JsExpr {
            let mut left = self.parse_bit_and();
            while self.peek() == Some(&Tok::Caret) {
                self.next();
                let right = self.parse_bit_and();
                left = JsExpr::Binary(BinOp::BitXor, Box::new(left), Box::new(right));
            }
            left
        }

        fn parse_bit_and(&mut self) -> JsExpr {
            let mut left = self.parse_eq();
            while self.peek() == Some(&Tok::Amp) {
                self.next();
                let right = self.parse_eq();
                left = JsExpr::Binary(BinOp::BitAnd, Box::new(left), Box::new(right));
            }
            left
        }

        fn parse_eq(&mut self) -> JsExpr {
            let mut left = self.parse_rel();
            loop {
                let op = match self.peek() {
                    Some(Tok::EqEqEq) => BinOp::EqEqEq,
                    Some(Tok::NotEqEq) => BinOp::NotEqEq,
                    _ => break,
                };
                self.next();
                let right = self.parse_rel();
                left = JsExpr::Binary(op, Box::new(left), Box::new(right));
            }
            left
        }

        fn parse_rel(&mut self) -> JsExpr {
            let mut left = self.parse_shift();
            loop {
                let op = match self.peek() {
                    Some(Tok::Lt) => BinOp::Lt,
                    Some(Tok::Le) => BinOp::Le,
                    Some(Tok::Gt) => BinOp::Gt,
                    Some(Tok::Ge) => BinOp::Ge,
                    _ => break,
                };
                self.next();
                let right = self.parse_shift();
                left = JsExpr::Binary(op, Box::new(left), Box::new(right));
            }
            left
        }

        fn parse_shift(&mut self) -> JsExpr {
            let mut left = self.parse_add();
            loop {
                let op = match self.peek() {
                    Some(Tok::Shl) => BinOp::Shl,
                    Some(Tok::Shr) => BinOp::Shr,
                    _ => break,
                };
                self.next();
                let right = self.parse_add();
                left = JsExpr::Binary(op, Box::new(left), Box::new(right));
            }
            left
        }

        fn parse_add(&mut self) -> JsExpr {
            let mut left = self.parse_mul();
            loop {
                let op = match self.peek() {
                    Some(Tok::Plus) => BinOp::Add,
                    Some(Tok::Minus) => BinOp::Sub,
                    _ => break,
                };
                self.next();
                let right = self.parse_mul();
                left = JsExpr::Binary(op, Box::new(left), Box::new(right));
            }
            left
        }

        fn parse_mul(&mut self) -> JsExpr {
            let mut left = self.parse_unary();
            loop {
                let op = match self.peek() {
                    Some(Tok::Star) => BinOp::Mul,
                    Some(Tok::Slash) => BinOp::Div,
                    Some(Tok::Percent) => BinOp::Rem,
                    _ => break,
                };
                self.next();
                let right = self.parse_unary();
                left = JsExpr::Binary(op, Box::new(left), Box::new(right));
            }
            left
        }

        fn parse_unary(&mut self) -> JsExpr {
            match self.peek() {
                Some(Tok::Plus) => {
                    self.next();
                    JsExpr::Unary(UnOp::Plus, Box::new(self.parse_unary()))
                }
                Some(Tok::Minus) => {
                    self.next();
                    JsExpr::Unary(UnOp::Minus, Box::new(self.parse_unary()))
                }
                Some(Tok::Tilde) => {
                    self.next();
                    JsExpr::Unary(UnOp::BitNot, Box::new(self.parse_unary()))
                }
                Some(Tok::Bang) => {
                    self.next();
                    JsExpr::Unary(UnOp::Not, Box::new(self.parse_unary()))
                }
                _ => self.parse_primary(),
            }
        }

        fn parse_primary(&mut self) -> JsExpr {
            match self.next() {
                Tok::Num(n) => JsExpr::Int(n),
                Tok::Ident(ref name) if name == "x" => JsExpr::Param(0),
                Tok::Ident(ref name) if name == "y" => JsExpr::Param(1),
                Tok::LParen => {
                    let e = self.parse_bit_or();
                    assert_eq!(self.next(), Tok::RParen, "expected closing ')'");
                    e
                }
                other => panic!("unexpected token: {:?}", other),
            }
        }
    }

    pub fn parse_js_expr(src: &str) -> JsExpr {
        let mut p = Parser {
            toks: lex(src),
            pos: 0,
        };
        let expr = p.parse_bit_or();
        assert_eq!(p.pos, p.toks.len(), "trailing tokens in JS expression");
        expr
    }

    struct Emitter {
        next_value: u32,
        instr_words: Vec<u32>,
    }

    impl Emitter {
        fn emit_1(&mut self, op: Opcode, a: u32) -> u32 {
            let id = self.next_value;
            self.next_value += 1;
            ValueHead {
                opcode: op as u32,
                position: None,
            }
            .append_to(&mut self.instr_words);
            self.instr_words.push(a);
            id
        }

        fn emit_2(&mut self, op: Opcode, a: u32, b: u32) -> u32 {
            let id = self.next_value;
            self.next_value += 1;
            ValueHead {
                opcode: op as u32,
                position: None,
            }
            .append_to(&mut self.instr_words);
            self.instr_words.push(a);
            self.instr_words.push(b);
            id
        }

        // Exact lowering rules from Bun's src/aot/lower/operator.rs (lower_unary & emit_binary):
        // - UnOp::Not -> ToBoolean(v) followed by LogicalNot(b)
        // - BinOp::NotEqEq -> StrictEqual(l, r) followed by LogicalNot(t)
        fn lower(&mut self, expr: &JsExpr) -> u32 {
            match expr {
                JsExpr::Param(idx) => *idx,
                JsExpr::Int(n) => self.emit_1(Opcode::Int32, *n),
                JsExpr::Unary(op, inner) => {
                    let v = self.lower(inner);
                    match op {
                        UnOp::Plus => self.emit_1(Opcode::ToNumber, v),
                        UnOp::Minus => self.emit_1(Opcode::Negate, v),
                        UnOp::BitNot => self.emit_1(Opcode::BitNot, v),
                        UnOp::Not => {
                            let b = self.emit_1(Opcode::ToBoolean, v);
                            self.emit_1(Opcode::LogicalNot, b)
                        }
                    }
                }
                JsExpr::Binary(op, left, right) => {
                    let l = self.lower(left);
                    let r = self.lower(right);
                    match op {
                        BinOp::Add => self.emit_2(Opcode::Add, l, r),
                        BinOp::Sub => self.emit_2(Opcode::Sub, l, r),
                        BinOp::Mul => self.emit_2(Opcode::Mul, l, r),
                        BinOp::Div => self.emit_2(Opcode::Div, l, r),
                        BinOp::Rem => self.emit_2(Opcode::ModValue, l, r),
                        BinOp::BitAnd => self.emit_2(Opcode::BitAnd, l, r),
                        BinOp::BitOr => self.emit_2(Opcode::BitOr, l, r),
                        BinOp::BitXor => self.emit_2(Opcode::BitXor, l, r),
                        BinOp::Shl => self.emit_2(Opcode::LShift, l, r),
                        BinOp::Shr => self.emit_2(Opcode::RShift, l, r),
                        BinOp::Lt => self.emit_2(Opcode::Less, l, r),
                        BinOp::Le => self.emit_2(Opcode::LessOrEqual, l, r),
                        BinOp::Gt => self.emit_2(Opcode::Greater, l, r),
                        BinOp::Ge => self.emit_2(Opcode::GreaterOrEqual, l, r),
                        BinOp::EqEqEq => self.emit_2(Opcode::StrictEqual, l, r),
                        BinOp::NotEqEq => {
                            let t = self.emit_2(Opcode::StrictEqual, l, r);
                            self.emit_1(Opcode::LogicalNot, t)
                        }
                    }
                }
            }
        }
    }

    pub fn compile_js_to_function(src: &str, param_count: u32) -> Function {
        let expr = parse_js_expr(src);
        let mut em = Emitter {
            next_value: param_count,
            instr_words: Vec::new(),
        };
        let ret_val = em.lower(&expr);
        let local_value_count = em.next_value - param_count;

        let mut code = Vec::new();
        BlockHead {
            role: BlockRole::Normal,
            frequency: BlockFrequency::Normal,
            has_handler: false,
            subject: None,
            parameter_count: param_count,
            value_count: local_value_count,
        }
        .append_to(&mut code);
        for _ in 0..param_count {
            code.push(ABSENT_WORD);
        }
        code.extend_from_slice(&em.instr_words);
        TerminatorHead {
            kind: TerminatorKind::Return as u32,
            position: None,
            target_count: 0,
        }
        .append_to(&mut code);
        code.push(ret_val);

        let body = Body {
            code,
            block_count: 1,
            value_count: em.next_value,
        };
        // Validate against unmodified upstream Bun ir/body.rs + ir/body_decode.rs!
        body.check_stream()
            .expect("compiled Bun AOT bytecode must pass upstream Body::check_stream()");
        Function {
            body,
            raw_words: Vec::new(),
        }
    }
}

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

fn words_from_slice(bytes: &[u8]) -> Vec<u32> {
    assert_eq!(bytes.len() % 4, 0);
    bytes
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect()
}

fn csv_u32(words: &[u32]) -> String {
    words
        .iter()
        .map(|w| w.to_string())
        .collect::<Vec<_>>()
        .join(",")
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: bun_aot_oracle <cmd> [args...]");
        std::process::exit(2);
    }

    match args[1].as_str() {
        // End-to-end JS -> Bun AOT IR -> validated Body.code -> full 31-section binary image
        // through unmodified emit/{mod,layout,functions,output}.rs + ir/{sections,body,body_decode,ids}.rs!
        "compile-js" => {
            let expr_src = &args[2];
            let param_count: u32 = args.get(3).map_or(2, |s| s.parse().unwrap());
            let func = js_compiler::compile_js_to_function(expr_src, param_count);
            let mut program = ir::Program {
                strings: ir::StringTable {
                    entries: Vec::new(),
                    extra_counts: [0; ir::generated::ProgramList::COUNT],
                },
                functions: vec![func],
            };
            let unit = ();
            let program_bytes = emit::emit_from(&mut program, ir::InParallel(&unit))
                .expect("emit_from must succeed for JS expression");
            let slice = program_bytes.as_slice();
            let header_words = words_from_slice(&slice[0..ir::generated::Header::WORDS * 4]);
            let fn_idx = ir::generated::ProgramList::Functions as usize;
            let code_idx = ir::generated::ProgramList::Code as usize;
            let fn_off = header_words[4 + fn_idx * 2] as usize;
            let fn_cnt = header_words[4 + fn_idx * 2 + 1] as usize;
            let code_off = header_words[4 + code_idx * 2] as usize;
            let code_cnt = header_words[4 + code_idx * 2 + 1] as usize;
            let fn_words = words_from_slice(
                &slice[fn_off..fn_off + fn_cnt * ir::generated::ProgramList::Functions.element_size()],
            );
            let code_words = words_from_slice(&slice[code_off..code_off + code_cnt * 4]);
            println!(
                "OK {} {} {} {} {}",
                slice.len(),
                csv_u32(&header_words),
                csv_u32(&fn_words),
                csv_u32(&code_words),
                hex_bytes(slice)
            );
        }
        // Validates any Bun AOT Code stream through unmodified upstream ir/body.rs + ir/body_decode.rs!
        "check-bytecode" => {
            let block_count: u32 = args[2].parse().unwrap();
            let value_count: u32 = args[3].parse().unwrap();
            let code: Vec<u32> = args[4]
                .split(',')
                .filter(|s| !s.is_empty())
                .map(|s| s.parse().unwrap())
                .collect();
            let body = ir::generated::Body {
                code,
                block_count,
                value_count,
            };
            match body.check_stream() {
                Ok(()) => {
                    let mut opcodes = Vec::new();
                    let mut ret_word = 0u32;
                    for block in body.blocks() {
                        for val in block.values() {
                            opcodes.push(format!("{:?}", val.opcode));
                        }
                        let term = block.terminator();
                        ret_word = term.fields[0];
                    }
                    println!("VALID {} {}", opcodes.join(","), ret_word);
                }
                Err(e) => {
                    println!("INVALID {:?}", e.kind);
                    std::process::exit(1);
                }
            }
        }
        "emit-program" => {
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
                let mut raw_words = vec![0u32; 28];
                raw_words[0] = (i as u32) + 1;
                functions.push(ir::generated::Function {
                    body: ir::generated::Body::default(),
                    raw_words,
                });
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
                    let words = words_from_slice(&slice[0..ir::generated::Header::WORDS * 4]);
                    println!("OK {} {}", slice.len(), csv_u32(&words));
                }
                Err(err) => {
                    let emit::EmitError::ProgramTooLarge { bytes } = err;
                    println!("ERR {} {:?}", bytes, err.limit());
                }
            }
        }
        "emit-overflow" => {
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
            let text_id = ir::ids::StringId::from_word(args[3].parse().unwrap());
            let key = match args[2].as_str() {
                "Text" => ir::generated::PropertyKey::from_text(text_id),
                "EnginePrivateName" => {
                    ir::generated::PropertyKey::from_engine_private_name(text_id)
                }
                "ModulePrivateName" => {
                    ir::generated::PropertyKey::from_module_private_name(text_id)
                }
                "PrivateName" => ir::generated::PropertyKey::from_private_name(
                    text_id,
                    ir::ids::LayoutId::from_word(1),
                ),
                "WellKnownSymbol" => {
                    let mut k = ir::generated::PropertyKey::from_well_known_symbol(
                        ir::generated::WellKnownSymbol::Iterator,
                    );
                    k.text = Some(text_id);
                    k
                }
                "CreatedSymbol" => ir::generated::PropertyKey::from_created_symbol(
                    ir::ids::ModuleId::from_word(1),
                    0,
                    Some(text_id),
                ),
                other => panic!("unknown PropertyKeyKind: {other}"),
            };
            match key.string_name() {
                Some(id) => println!("Some({})", id.to_word()),
                None => println!("None"),
            }
        }
        other => panic!("unknown command: {other}"),
    }
}
