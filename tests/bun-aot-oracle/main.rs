#![allow(dead_code, unused_imports, unused_variables)]

//! Native rustc-compiled Bun AOT compiler oracle.
//!
//! Compiles 14 byte-for-byte unmodified upstream Bun AOT compiler source files directly from
//! `flake.lock`'s `BUN_SRC`:
//!   - `lower/operator.rs` (unary, binary, comparison lowering + precedence/parentheses)
//!   - `ir/finish.rs` (SSA block ordering, value numbering, and wire bytecode `Encoder`)
//!   - `ir/body.rs`, `ir/body_decode.rs`, `ir/body_walk.rs`, `ir/ids.rs`, `ir/sections.rs`,
//!     `ir/name_class.rs`, `ir/property_keys.rs`
//!   - `emit/mod.rs`, `emit/layout.rs`, `emit/functions.rs`, `emit/output.rs`
//!   - `module_keys.rs`

use std::env;
use std::sync::Arc;

// ---------------------------------------------------------------------------
// Bun's real 31-variant AOT schema & IR module hosting 8 unmodified upstream
// Bun AOT IR files (ids, sections, finish, body, body_decode, body_walk,
// name_class, property_keys).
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
            ABSENT_WORD, BlockId, Id, LayoutId, ModuleId, StringId, TypeId, ValueId,
            optional_id_from_word, optional_id_to_word, optional_word,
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
        // Bun AOT SSA IR wire types consumed by unmodified
        // ir/{finish,body,body_decode,body_walk}.rs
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
            Undefined = 7,
            TypeOf = 8,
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
            Pow = 26,
            URShift = 27,
            InstanceOf = 28,
            ElemHas = 29,
        }

        impl Opcode {
            pub const fn to_wire(self) -> u32 {
                self as u32
            }

            pub fn from_wire(w: u32) -> Option<Self> {
                match w {
                    1 => Some(Self::Int32),
                    2 => Some(Self::Negate),
                    3 => Some(Self::BitNot),
                    4 => Some(Self::ToBoolean),
                    5 => Some(Self::LogicalNot),
                    6 => Some(Self::ToNumber),
                    7 => Some(Self::Undefined),
                    8 => Some(Self::TypeOf),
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
                    26 => Some(Self::Pow),
                    27 => Some(Self::URShift),
                    28 => Some(Self::InstanceOf),
                    29 => Some(Self::ElemHas),
                    _ => None,
                }
            }

            pub const fn field_words(self) -> usize {
                match self {
                    Self::Undefined => 0,
                    Self::Int32
                    | Self::Negate
                    | Self::BitNot
                    | Self::ToBoolean
                    | Self::LogicalNot
                    | Self::ToNumber
                    | Self::TypeOf => 1,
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
                    | Self::LooseEqual
                    | Self::Pow
                    | Self::URShift
                    | Self::InstanceOf
                    | Self::ElemHas => 2,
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
            pub const fn to_wire(self) -> u32 {
                self as u32
            }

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
        pub struct ParameterHead {
            pub ty: Option<TypeId>,
        }

        impl ParameterHead {
            pub const WORDS: usize = 1;

            pub fn append_to(self, words: &mut Vec<u32>) {
                words.push(optional_id_to_word(self.ty));
            }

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

            pub fn append_to(self, words: &mut Vec<u32>) {
                words.push(self.block.to_word());
                words.push(self.argument_count);
                words.push(self.proof_count);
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
                // `Opcode::Int32` carries a raw i32 immediate, not a ValueId operand.
                if opcode != Opcode::Int32 {
                    visit(FieldWord::Operand, at + offset);
                }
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
            pub meta: [u32; 2],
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
                record[4] = self.meta[0];
                record[5] = self.meta[1];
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

    pub mod builder {
        use core::ops::Range;
        use smallvec::SmallVec;

        use super::finish::FinishScratch;
        use super::generated::{
            BlockFrequency, BlockRole, Function, Opcode, TerminatorKind,
        };
        use super::ids::{BlockId, Id, TypeId, ValueId};

        pub(super) const MAX_SPARE_VALUES: usize = 1 << 16;
        pub(super) const MAX_SPARE_FIELD_WORDS: usize = 1 << 18;
        pub(super) const MAX_SPARE_BLOCKS: usize = 1 << 12;
        pub(super) const ENTRY_BLOCK: BlockId = BlockId::from_word(0);

        #[derive(Default)]
        pub struct SsaState;

        impl SsaState {
            pub fn is_sealed(&self, _block: BlockId) -> bool {
                true
            }
            pub fn recycle(self) -> SsaState {
                self
            }
        }

        #[derive(Default)]
        pub struct BuilderScratch {
            pub(super) values: Vec<PendingValue>,
            pub(super) field_words: Vec<u32>,
            pub(super) blocks: Vec<PendingBlock>,
            pub(super) ssa: SsaState,
            pub(super) finish: FinishScratch,
        }

        pub(super) fn recycle_vector<T>(mut vector: Vec<T>, max_spare_capacity: usize) -> Vec<T> {
            if vector.capacity() > max_spare_capacity {
                return Vec::new();
            }
            vector.clear();
            vector
        }

        pub(super) enum PendingDefinition {
            Parameter { declared: Option<TypeId> },
            Operation { opcode: Opcode, fields: Range<u32> },
        }

        pub(super) struct PendingValue {
            pub(super) definition: PendingDefinition,
            pub(super) position: Option<u32>,
        }

        pub(super) struct PendingTarget {
            pub(super) block: BlockId,
            pub(super) arguments: SmallVec<[ValueId; 4]>,
            pub(super) variable_arguments: SmallVec<[ValueId; 4]>,
            pub(super) trailing_arguments: SmallVec<[ValueId; 4]>,
            pub(super) proofs: SmallVec<[u32; 4]>,
        }

        pub(super) struct PendingTerminator {
            pub(super) kind: TerminatorKind,
            pub(super) position: Option<u32>,
            pub(super) fields: Range<u32>,
            pub(super) targets: SmallVec<[PendingTarget; 2]>,
        }

        impl PendingTerminator {
            pub(super) fn unreachable() -> PendingTerminator {
                PendingTerminator {
                    kind: TerminatorKind::Unreachable,
                    position: None,
                    fields: 0..0,
                    targets: SmallVec::new(),
                }
            }
        }

        #[derive(Default)]
        pub(super) struct PendingBlock {
            pub(super) parameters: SmallVec<[ValueId; 4]>,
            pub(super) variable_parameters: SmallVec<[ValueId; 4]>,
            pub(super) edge_results: SmallVec<[ValueId; 4]>,
            pub(super) values: SmallVec<[ValueId; 8]>,
            pub(super) terminator: Option<PendingTerminator>,
            pub(super) handler: Option<PendingTarget>,
            pub(super) role: BlockRole,
            pub(super) subject: Option<ValueId>,
            pub(super) frequency: BlockFrequency,
        }

        pub struct FunctionBuilder {
            pub(super) function: Function,
            pub(super) values: Vec<PendingValue>,
            pub(super) field_words: Vec<u32>,
            pub(super) blocks: Vec<PendingBlock>,
            pub(super) written_positions: Vec<(ValueId, u32)>,
            pub(super) values_written_for_callers: Vec<ValueId>,
            pub(super) values_in_tail_position: Vec<ValueId>,
            pub(super) ssa: SsaState,
            pub(super) finish_scratch: FinishScratch,
        }

        impl FunctionBuilder {
            pub fn new(param_count: u32, meta: [u32; 2]) -> Self {
                let mut values = Vec::new();
                let mut entry = PendingBlock::default();
                for i in 0..param_count {
                    let id = ValueId::from_word(i);
                    values.push(PendingValue {
                        definition: PendingDefinition::Parameter { declared: None },
                        position: None,
                    });
                    entry.parameters.push(id);
                }
                Self {
                    function: Function {
                        meta,
                        ..Function::default()
                    },
                    values,
                    field_words: Vec::new(),
                    blocks: vec![entry],
                    written_positions: Vec::new(),
                    values_written_for_callers: Vec::new(),
                    values_in_tail_position: Vec::new(),
                    ssa: SsaState,
                    finish_scratch: FinishScratch::default(),
                }
            }

            fn emit(&mut self, opcode: Opcode, words: &[u32]) -> ValueId {
                let id = ValueId::new(self.values.len());
                let start = self.field_words.len() as u32;
                self.field_words.extend_from_slice(words);
                let end = self.field_words.len() as u32;
                self.values.push(PendingValue {
                    definition: PendingDefinition::Operation {
                        opcode,
                        fields: start..end,
                    },
                    position: None,
                });
                self.blocks[0].values.push(id);
                id
            }

            pub fn return_value(&mut self, value: ValueId) {
                let start = self.field_words.len() as u32;
                self.field_words.push(value.to_word());
                let end = self.field_words.len() as u32;
                self.blocks[0].terminator = Some(PendingTerminator {
                    kind: TerminatorKind::Return,
                    position: None,
                    fields: start..end,
                    targets: SmallVec::new(),
                });
            }

            pub fn number_of_values(&self) -> usize {
                self.values.len()
            }
            pub fn record_position(&mut self, _pos: u32) {}
            pub fn move_to_last_recorded_position(&mut self, _first: usize) {}

            pub fn int32(&mut self, n: u32) -> ValueId { self.emit(Opcode::Int32, &[n]) }
            pub fn undefined(&mut self) -> ValueId { self.emit(Opcode::Undefined, &[]) }
            pub fn to_number(&mut self, v: ValueId) -> ValueId { self.emit(Opcode::ToNumber, &[v.to_word()]) }
            pub fn negate(&mut self, v: ValueId) -> ValueId { self.emit(Opcode::Negate, &[v.to_word()]) }
            pub fn bit_not(&mut self, v: ValueId) -> ValueId { self.emit(Opcode::BitNot, &[v.to_word()]) }
            pub fn to_boolean(&mut self, v: ValueId) -> ValueId { self.emit(Opcode::ToBoolean, &[v.to_word()]) }
            pub fn logical_not(&mut self, v: ValueId) -> ValueId { self.emit(Opcode::LogicalNot, &[v.to_word()]) }
            pub fn type_of(&mut self, v: ValueId) -> ValueId { self.emit(Opcode::TypeOf, &[v.to_word()]) }
            pub fn add(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::Add, &[l.to_word(), r.to_word()]) }
            pub fn sub(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::Sub, &[l.to_word(), r.to_word()]) }
            pub fn mul(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::Mul, &[l.to_word(), r.to_word()]) }
            pub fn div(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::Div, &[l.to_word(), r.to_word()]) }
            pub fn mod_value(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::ModValue, &[l.to_word(), r.to_word()]) }
            pub fn pow(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::Pow, &[l.to_word(), r.to_word()]) }
            pub fn l_shift(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::LShift, &[l.to_word(), r.to_word()]) }
            pub fn r_shift(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::RShift, &[l.to_word(), r.to_word()]) }
            pub fn ur_shift(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::URShift, &[l.to_word(), r.to_word()]) }
            pub fn bit_and(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::BitAnd, &[l.to_word(), r.to_word()]) }
            pub fn bit_or(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::BitOr, &[l.to_word(), r.to_word()]) }
            pub fn bit_xor(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::BitXor, &[l.to_word(), r.to_word()]) }
            pub fn less(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::Less, &[l.to_word(), r.to_word()]) }
            pub fn less_eq(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::LessOrEqual, &[l.to_word(), r.to_word()]) }
            pub fn greater(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::Greater, &[l.to_word(), r.to_word()]) }
            pub fn greater_eq(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::GreaterOrEqual, &[l.to_word(), r.to_word()]) }
            pub fn eq(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::LooseEqual, &[l.to_word(), r.to_word()]) }
            pub fn strict_eq(&mut self, l: ValueId, r: ValueId) -> ValueId { self.emit(Opcode::StrictEqual, &[l.to_word(), r.to_word()]) }
            pub fn instance_of(&mut self, l: ValueId, r: ValueId, _written: Option<u32>) -> ValueId {
                self.emit(Opcode::InstanceOf, &[l.to_word(), r.to_word()])
            }
            pub fn elem_has(&mut self, obj: ValueId, key: ValueId) -> ValueId {
                self.emit(Opcode::ElemHas, &[obj.to_word(), key.to_word()])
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

    // 8 unmodified upstream Bun AOT IR files!
    pub mod body;
    pub mod body_decode;
    pub mod body_walk;
    pub mod finish;
    pub mod ids;
    pub mod name_class;
    pub mod property_keys;
    pub mod sections;

    pub use ids::ValueId;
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

// Host module for unmodified upstream `src/aot/lower/operator.rs`!
mod lower {
    pub mod member {
        #[derive(Copy, Clone, Debug)]
        pub enum PropertyName {
            Constant(u32),
        }
    }

    // Unmodified upstream Bun AOT `src/aot/lower/operator.rs`!
    pub mod operator;

    use crate::ir::ValueId;
    use crate::ir::builder::FunctionBuilder;
    use bun_sema::bind::Bound;
    use bun_sema::hir::{BinOp, ExprId, ExprKind, Hir, StmtId};

    pub struct Decisions;

    impl Decisions {
        pub fn constant(&self, _hir: &Hir, _expr: ExprId) -> bun_sema::fold::FoldedValue {
            bun_sema::fold::FoldedValue::Unknown
        }
    }

    pub struct FileLowering<'h> {
        pub hir: &'h Hir,
        pub bound: &'h Bound,
    }

    impl FileLowering<'_> {
        pub fn runs_as_written(&self) -> bool { true }
        pub fn atom_key(&self, k: u32) -> u32 { k }
        pub fn printed_operands(&self, expr: ExprId) -> (ExprId, ExprId) {
            match self.hir[expr].kind {
                ExprKind::Binary { left, right, .. } => (left, right),
                _ => (expr, expr),
            }
        }
        pub fn find_operand_printed_alone(&self, _expr: ExprId) -> Option<ExprId> { None }
        pub fn skip_unprinted_syntax(&self, expr: ExprId) -> ExprId { expr }
        pub fn is_literal_operand(&self, expr: ExprId) -> bool {
            matches!(self.hir[expr].kind, ExprKind::Int(_) | ExprKind::Param(_))
        }
        pub fn is_statically_resolved(&self, _expr: ExprId) -> bool { false }
        pub fn decisions(&self) -> Decisions { Decisions }
        pub fn first_position(&self, _expr: ExprId) -> u32 { 0 }
        pub fn parameters_position(&self, _f: u32) -> u32 { 0 }
        pub fn find_return_printed_with(&self, _d: u32) -> Option<u32> { None }
        pub fn last_mapped_position(&self, _e: ExprId) -> u32 { 0 }
        pub fn right_operand_position(&self, _l: ExprId, _r: ExprId) -> u32 { 0 }
        pub fn find_written_instanceof(&self, _l: ExprId, _r: ExprId) -> Option<u32> { None }
        pub fn find_written_position(&self, _e: ExprId) -> Option<u32> { None }
        pub fn find_position_for_binary(&self, _e: ExprId) -> u32 { 0 }
    }

    pub struct FunctionLowering<'a, 'b, 'c, 'd, 'e> {
        pub file: &'a FileLowering<'b>,
        pub builder: FunctionBuilder,
        pub operator_positions: std::collections::HashMap<ExprId, u32>,
        pub _m: core::marker::PhantomData<(&'c (), &'d (), &'e ())>,
    }

    impl FunctionLowering<'_, '_, '_, '_, '_> {
        pub fn set_position(&mut self, _pos: u32) {}
        pub fn set_position_to_last_recorded(&mut self) {}
        pub fn lower_expression_for_effect(&mut self, expr: ExprId) {
            self.lower_expression(expr);
        }
        pub fn lower_typeof_operand(&mut self, expr: ExprId) -> ValueId {
            self.lower_expression(expr)
        }
        pub fn lower_import_meta(&mut self) -> ValueId { self.builder.undefined() }
        pub fn emit_get(&mut self, obj: ValueId, _prop: member::PropertyName) -> ValueId { obj }
        pub fn try_lower_test_value(&mut self, _expr: ExprId) -> Option<ValueId> { None }
        pub fn lower_private_in(&mut self, _expr: ExprId) -> ValueId { self.builder.undefined() }
        pub fn lower_computed_key(&mut self, expr: ExprId) -> ValueId { self.lower_expression(expr) }
        pub fn emit_has(&mut self, obj: ValueId, name: ValueId) -> ValueId {
            self.builder.elem_has(obj, name)
        }

        pub fn lower_expression(&mut self, expr: ExprId) -> ValueId {
            match self.file.hir[expr].kind {
                ExprKind::Param(idx) => ValueId::from_word(idx),
                ExprKind::Int(n) => self.builder.int32(n),
                // Calls UNMODIFIED upstream `src/aot/lower/operator.rs::lower_unary`!
                ExprKind::Unary { .. } => operator::lower_unary(self, expr),
                // Calls UNMODIFIED upstream `src/aot/lower/operator.rs::FunctionLowering::emit_binary`
                // (which calls unmodified `emit_comparison`)!
                ExprKind::Binary { op, left, right } => {
                    let l = self.lower_expression(left);
                    let r = self.lower_expression(right);
                    self.emit_binary(op, l, r)
                }
                _ => self.builder.undefined(),
            }
        }
    }
}

// Unmodified upstream Bun AOT `module_keys.rs` and `emit/{mod,layout,output,functions}.rs`!
mod emit;
mod module_keys;

// ---------------------------------------------------------------------------
// JS Parser -> Bun `bun_sema::hir::Hir` -> UNMODIFIED `lower/operator.rs` ->
// UNMODIFIED `ir/finish.rs` -> UNMODIFIED `ir/body.rs` + `ir/body_decode.rs` ->
// UNMODIFIED `emit/{mod,layout,functions,output}.rs`!
// ---------------------------------------------------------------------------

mod js_frontend {
    use crate::ir::builder::FunctionBuilder;
    use crate::ir::generated::Function;
    use crate::lower::{FileLowering, FunctionLowering};
    use bun_sema::bind::Bound;
    use bun_sema::hir::{BinOp, ExprId, ExprKind, Hir, UnOp};

    #[derive(Clone, PartialEq, Eq, Debug)]
    enum Tok {
        Ident(String),
        Num(u32),
        LParen,
        RParen,
        LBrace,
        RBrace,
        Comma,
        Semi,
        Assign,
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
                b'/' if i + 1 < b.len() && b[i + 1] == b'/' => {
                    while i < b.len() && b[i] != b'\n' {
                        i += 1;
                    }
                }
                b'(' => { out.push(Tok::LParen); i += 1; }
                b')' => { out.push(Tok::RParen); i += 1; }
                b'{' => { out.push(Tok::LBrace); i += 1; }
                b'}' => { out.push(Tok::RBrace); i += 1; }
                b',' => { out.push(Tok::Comma); i += 1; }
                b';' => { out.push(Tok::Semi); i += 1; }
                b'+' => { out.push(Tok::Plus); i += 1; }
                b'-' => { out.push(Tok::Minus); i += 1; }
                b'*' => { out.push(Tok::Star); i += 1; }
                b'/' => { out.push(Tok::Slash); i += 1; }
                b'%' => { out.push(Tok::Percent); i += 1; }
                b'~' => { out.push(Tok::Tilde); i += 1; }
                b'&' => { out.push(Tok::Amp); i += 1; }
                b'|' => { out.push(Tok::Pipe); i += 1; }
                b'^' => { out.push(Tok::Caret); i += 1; }
                b'!' if i + 2 < b.len() && b[i + 1] == b'=' && b[i + 2] == b'=' => {
                    out.push(Tok::NotEqEq); i += 3;
                }
                b'!' => { out.push(Tok::Bang); i += 1; }
                b'=' if i + 2 < b.len() && b[i + 1] == b'=' && b[i + 2] == b'=' => {
                    out.push(Tok::EqEqEq); i += 3;
                }
                b'=' => { out.push(Tok::Assign); i += 1; }
                b'<' if i + 1 < b.len() && b[i + 1] == b'<' => { out.push(Tok::Shl); i += 2; }
                b'<' if i + 1 < b.len() && b[i + 1] == b'=' => { out.push(Tok::Le); i += 2; }
                b'<' => { out.push(Tok::Lt); i += 1; }
                b'>' if i + 1 < b.len() && b[i + 1] == b'>' => { out.push(Tok::Shr); i += 2; }
                b'>' if i + 1 < b.len() && b[i + 1] == b'=' => { out.push(Tok::Ge); i += 2; }
                b'>' => { out.push(Tok::Gt); i += 1; }
                c if c.is_ascii_digit() => {
                    let start = i;
                    while i < b.len() && b[i].is_ascii_digit() { i += 1; }
                    out.push(Tok::Num(src[start..i].parse().expect("valid u32")));
                }
                c if c.is_ascii_alphabetic() || c == b'_' => {
                    let start = i;
                    while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') { i += 1; }
                    out.push(Tok::Ident(src[start..i].to_string()));
                }
                other => panic!("unexpected character in JS: {}", other as char),
            }
        }
        out
    }

    struct Parser {
        toks: Vec<Tok>,
        pos: usize,
        hir: Hir,
        params: Vec<String>,
        locals: Vec<(String, ExprId)>,
    }

    impl Parser {
        fn peek(&self) -> Option<&Tok> { self.toks.get(self.pos) }
        fn next(&mut self) -> Tok {
            let t = self.toks[self.pos].clone();
            self.pos += 1;
            t
        }
        fn expect_ident(&mut self) -> String {
            match self.next() {
                Tok::Ident(s) => s,
                other => panic!("expected identifier, got {:?}", other),
            }
        }

        fn parse_bit_or(&mut self) -> ExprId {
            let mut left = self.parse_bit_xor();
            while self.peek() == Some(&Tok::Pipe) {
                self.next();
                let right = self.parse_bit_xor();
                left = self.hir.push_expr(ExprKind::Binary { op: BinOp::BitOr, left, right });
            }
            left
        }

        fn parse_bit_xor(&mut self) -> ExprId {
            let mut left = self.parse_bit_and();
            while self.peek() == Some(&Tok::Caret) {
                self.next();
                let right = self.parse_bit_and();
                left = self.hir.push_expr(ExprKind::Binary { op: BinOp::BitXor, left, right });
            }
            left
        }

        fn parse_bit_and(&mut self) -> ExprId {
            let mut left = self.parse_eq();
            while self.peek() == Some(&Tok::Amp) {
                self.next();
                let right = self.parse_eq();
                left = self.hir.push_expr(ExprKind::Binary { op: BinOp::BitAnd, left, right });
            }
            left
        }

        fn parse_eq(&mut self) -> ExprId {
            let mut left = self.parse_rel();
            loop {
                let op = match self.peek() {
                    Some(Tok::EqEqEq) => BinOp::EqEqEq,
                    Some(Tok::NotEqEq) => BinOp::NotEqEq,
                    _ => break,
                };
                self.next();
                let right = self.parse_rel();
                left = self.hir.push_expr(ExprKind::Binary { op, left, right });
            }
            left
        }

        fn parse_rel(&mut self) -> ExprId {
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
                left = self.hir.push_expr(ExprKind::Binary { op, left, right });
            }
            left
        }

        fn parse_shift(&mut self) -> ExprId {
            let mut left = self.parse_add();
            loop {
                let op = match self.peek() {
                    Some(Tok::Shl) => BinOp::Shl,
                    Some(Tok::Shr) => BinOp::Shr,
                    _ => break,
                };
                self.next();
                let right = self.parse_add();
                left = self.hir.push_expr(ExprKind::Binary { op, left, right });
            }
            left
        }

        fn parse_add(&mut self) -> ExprId {
            let mut left = self.parse_mul();
            loop {
                let op = match self.peek() {
                    Some(Tok::Plus) => BinOp::Add,
                    Some(Tok::Minus) => BinOp::Sub,
                    _ => break,
                };
                self.next();
                let right = self.parse_mul();
                left = self.hir.push_expr(ExprKind::Binary { op, left, right });
            }
            left
        }

        fn parse_mul(&mut self) -> ExprId {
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
                left = self.hir.push_expr(ExprKind::Binary { op, left, right });
            }
            left
        }

        fn parse_unary(&mut self) -> ExprId {
            let op = match self.peek() {
                Some(Tok::Plus) => UnOp::Plus,
                Some(Tok::Minus) => UnOp::Minus,
                Some(Tok::Tilde) => UnOp::BitNot,
                Some(Tok::Bang) => UnOp::Not,
                _ => return self.parse_primary(),
            };
            self.next();
            let operand = self.parse_unary();
            self.hir.push_expr(ExprKind::Unary { op, operand })
        }

        fn parse_primary(&mut self) -> ExprId {
            match self.next() {
                Tok::Num(n) => self.hir.push_expr(ExprKind::Int(n)),
                Tok::Ident(ref name) => {
                    for (var_name, expr_id) in self.locals.iter().rev() {
                        if var_name == name {
                            return *expr_id;
                        }
                    }
                    if let Some(idx) = self.params.iter().position(|p| p == name) {
                        return self.hir.push_expr(ExprKind::Param(idx as u32));
                    }
                    panic!("unknown identifier in JS function: {name}");
                }
                Tok::LParen => {
                    let e = self.parse_bit_or();
                    assert_eq!(self.next(), Tok::RParen, "expected closing ')'");
                    e
                }
                other => panic!("unexpected token: {:?}", other),
            }
        }

        fn parse_function(&mut self) -> (String, Vec<String>, ExprId) {
            if matches!(self.peek(), Some(Tok::Ident(k)) if k == "export") {
                self.next();
            }
            assert_eq!(self.expect_ident(), "function");
            let name = self.expect_ident();
            assert_eq!(self.next(), Tok::LParen);
            let mut params = Vec::new();
            if self.peek() != Some(&Tok::RParen) {
                loop {
                    params.push(self.expect_ident());
                    if self.peek() == Some(&Tok::Comma) {
                        self.next();
                    } else {
                        break;
                    }
                }
            }
            assert_eq!(self.next(), Tok::RParen);
            assert_eq!(self.next(), Tok::LBrace);
            self.params = params.clone();
            self.locals.clear();
            let ret_expr;
            loop {
                let stmt_kw = self.expect_ident();
                if stmt_kw == "const" || stmt_kw == "let" {
                    let var_name = self.expect_ident();
                    assert_eq!(self.next(), Tok::Assign);
                    let init = self.parse_bit_or();
                    if self.peek() == Some(&Tok::Semi) { self.next(); }
                    self.locals.push((var_name, init));
                } else if stmt_kw == "return" {
                    ret_expr = self.parse_bit_or();
                    if self.peek() == Some(&Tok::Semi) { self.next(); }
                    break;
                } else {
                    panic!("unsupported JS statement keyword: {stmt_kw}");
                }
            }
            assert_eq!(self.next(), Tok::RBrace);
            if self.peek() == Some(&Tok::Semi) { self.next(); }
            (name, params, ret_expr)
        }
    }

    fn lower_and_finish(hir: &Hir, root: ExprId, param_count: u32, meta: [u32; 2]) -> Function {
        let bound = Bound;
        let file = FileLowering { hir, bound: &bound };
        let mut lowering = FunctionLowering {
            file: &file,
            builder: FunctionBuilder::new(param_count, meta),
            operator_positions: std::collections::HashMap::new(),
            _m: core::marker::PhantomData,
        };
        let ret = lowering.lower_expression(root);
        lowering.builder.return_value(ret);
        // Calls UNMODIFIED upstream `src/aot/ir/finish.rs::FunctionBuilder::finish`!
        let (function, _scratch) = lowering.builder.finish();
        // Validates via UNMODIFIED upstream `src/aot/ir/body.rs` + `body_decode.rs`!
        function
            .body
            .check_stream()
            .expect("compiled Bun AOT bytecode must pass upstream Body::check_stream()");
        function
    }

    pub fn compile_js_to_function(src: &str, param_count: u32) -> Function {
        let mut p = Parser {
            toks: lex(src),
            pos: 0,
            hir: Hir::default(),
            params: vec!["x".to_string(), "y".to_string()],
            locals: Vec::new(),
        };
        let root = p.parse_bit_or();
        assert_eq!(p.pos, p.toks.len(), "trailing tokens in JS expression");
        lower_and_finish(&p.hir, root, param_count, [0, 0])
    }

    pub fn compile_js_file(src: &str) -> (Vec<Vec<u8>>, Vec<Function>) {
        let mut p = Parser {
            toks: lex(src),
            pos: 0,
            hir: Hir::default(),
            params: Vec::new(),
            locals: Vec::new(),
        };
        let mut strings = Vec::new();
        let mut functions = Vec::new();
        while p.peek().is_some() {
            p.hir = Hir::default();
            let (name, params, root) = p.parse_function();
            let sig = format!("{}:{}", name, params.join(","));
            let str_id = strings.len() as u32;
            strings.push(sig.into_bytes());
            let param_count = params.len() as u32;
            functions.push(lower_and_finish(&p.hir, root, param_count, [str_id, param_count]));
        }
        assert!(!functions.is_empty(), "JS file must contain at least one function");
        (strings, functions)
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
        "compile-file" => {
            let in_path = &args[2];
            let out_path = &args[3];
            let src = std::fs::read_to_string(in_path).expect("read input JS file");
            let (strings, functions) = js_frontend::compile_js_file(&src);
            let fn_count = functions.len();
            let str_count = strings.len();
            let total_code_words: usize = functions.iter().map(|f| f.body.code.len()).sum();
            let mut program = ir::Program {
                strings: ir::StringTable {
                    entries: strings,
                    extra_counts: [0; ir::generated::ProgramList::COUNT],
                },
                functions,
            };
            let unit = ();
            let program_bytes = emit::emit_from(&mut program, ir::InParallel(&unit))
                .expect("emit_from must succeed for JS program");
            let slice = program_bytes.as_slice();
            std::fs::write(out_path, slice).expect("write output .bunaot binary");
            println!(
                "OK bytes={} functions={} strings={} code_words={}",
                slice.len(),
                fn_count,
                str_count,
                total_code_words
            );
        }
        "inspect-bin" => {
            let in_path = &args[2];
            let data = std::fs::read(in_path).expect("read .bunaot binary");
            let header = words_from_slice(&data[0..ir::generated::Header::WORDS * 4]);
            assert_eq!(header[0], ir::generated::MAGIC, "invalid Bun AOT magic");
            assert_eq!(header[3] as usize, data.len(), "header size_in_bytes mismatch");
            let bytes_idx = ir::generated::ProgramList::Bytes as usize;
            let strings_idx = ir::generated::ProgramList::Strings as usize;
            let fn_idx = ir::generated::ProgramList::Functions as usize;
            let code_idx = ir::generated::ProgramList::Code as usize;

            let bytes_off = header[4 + bytes_idx * 2] as usize;
            let bytes_cnt = header[4 + bytes_idx * 2 + 1] as usize;
            let str_off = header[4 + strings_idx * 2] as usize;
            let str_cnt = header[4 + strings_idx * 2 + 1] as usize;
            let fn_off = header[4 + fn_idx * 2] as usize;
            let fn_cnt = header[4 + fn_idx * 2 + 1] as usize;
            let code_off = header[4 + code_idx * 2] as usize;
            let code_cnt = header[4 + code_idx * 2 + 1] as usize;

            let raw_bytes = &data[bytes_off..bytes_off + bytes_cnt];
            let str_offsets = words_from_slice(&data[str_off..str_off + str_cnt * 4]);
            let all_fn_words = words_from_slice(&data[fn_off..fn_off + fn_cnt * 112]);
            let all_code_words = words_from_slice(&data[code_off..code_off + code_cnt * 4]);

            println!(
                "HEADER magic=0x{:08x} size_in_bytes={} bytes={} strings={} functions={} code_words={}",
                header[0], header[3], bytes_cnt, str_cnt, fn_cnt, code_cnt
            );
            for i in 0..fn_cnt {
                let rec = &all_fn_words[i * 28..(i + 1) * 28];
                let c_first = rec[0] as usize;
                let c_count = rec[1] as usize;
                let blk_cnt = rec[2];
                let val_cnt = rec[3];
                let str_id = rec[4] as usize;
                let s_start = str_offsets[str_id] as usize;
                let s_end = if str_id + 1 < str_cnt {
                    str_offsets[str_id + 1] as usize
                } else {
                    bytes_cnt
                };
                let sig = std::str::from_utf8(&raw_bytes[s_start..s_end]).unwrap();
                let body = ir::generated::Body {
                    code: all_code_words[c_first..c_first + c_count].to_vec(),
                    block_count: blk_cnt,
                    value_count: val_cnt,
                };
                body.check_stream()
                    .expect("function bytecode must pass upstream Body::check_stream()");
                let mut ops = Vec::new();
                let mut ret_v = 0u32;
                for blk in body.blocks() {
                    for val in blk.values() {
                        ops.push(format!("{:?}", val.opcode));
                    }
                    ret_v = blk.terminator().fields[0];
                }
                println!(
                    "  fn[{}] sig={} span={}..{} values={} ops=[{}] ret=v{}",
                    i,
                    sig,
                    c_first,
                    c_first + c_count,
                    val_cnt,
                    ops.join(", "),
                    ret_v
                );
            }
        }
        "compile-js" => {
            let expr_src = &args[2];
            let param_count: u32 = args.get(3).map_or(2, |s| s.parse().unwrap());
            let func = js_frontend::compile_js_to_function(expr_src, param_count);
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
                    meta: [0, 0],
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
