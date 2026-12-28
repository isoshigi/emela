//! The fixed runtime layout: descriptors and static data objects emitted directly as LLVM
//! globals.
//!
//! All shapes follow `emela_runtime.h`. A by-value aggregate ([`crate::types::Agg`]) is a heap
//! reference at runtime boundaries, boxed in an object whose descriptor has `value_size =
//! 8 * leaves.len()` and `refs` all false, matching the C backend's `em_box_value`.

use emela_lir::Repr;
use emela_runtime_c::abi;
use inkwell::AddressSpace;
use inkwell::context::Context;
use inkwell::module::{Linkage as LlvmLinkage, Module as LlvmModule};
use inkwell::types::BasicTypeEnum;
use inkwell::values::{BasicValueEnum, FunctionValue, GlobalValue, PointerValue};
use rustc_hash::FxHashMap;

use crate::types::{Linkage, Scalar};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DescKey<'ctx> {
    pub kind: u32,
    pub nfields: usize,
    pub tag: u32,
    pub enum_id: i32,
    pub name: String,
    pub show: Option<FunctionValue<'ctx>>,
    pub refs: Vec<bool>,
    /// Byte size of one value stored inline in the slots (`em_desc.value_size`), 0 for a
    /// one-word element. A box of a by-value aggregate uses `8 * leaves.len()`.
    pub value_size: u32,
}

struct RelocData<'ctx> {
    offset: u32,
    target: PointerValue<'ctx>,
    addend: i64,
}

struct DataBuilder<'ctx> {
    name: String,
    linkage: Linkage,
    align: u32,
    constant: bool,
    bytes: Vec<u8>,
    relocs: Vec<RelocData<'ctx>>,
}

impl<'ctx> DataBuilder<'ctx> {
    fn new(name: impl Into<String>, linkage: Linkage, align: u32) -> Self {
        assert!(align.is_power_of_two() && align >= 1);
        DataBuilder {
            name: name.into(),
            linkage,
            align,
            constant: false,
            bytes: Vec::new(),
            relocs: Vec::new(),
        }
    }

    fn word(&mut self, n: i64) {
        self.bytes.extend_from_slice(&n.to_le_bytes());
    }

    fn i32(&mut self, n: i32) {
        self.bytes.extend_from_slice(&n.to_le_bytes());
    }

    fn u8(&mut self, n: u8) {
        self.bytes.push(n);
    }

    fn raw(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    fn pad_to(&mut self, align: usize) {
        while self.bytes.len() % align != 0 {
            self.bytes.push(0);
        }
    }

    fn reloc8(&mut self, target: PointerValue<'ctx>, addend: i64) {
        self.pad_to(8);
        let offset = self.bytes.len() as u32;
        self.bytes.extend_from_slice(&[0; 8]);
        self.relocs.push(RelocData {
            offset,
            target,
            addend,
        });
    }

    fn opt_reloc8(&mut self, target: Option<PointerValue<'ctx>>, otherwise: i64) {
        match target {
            Some(t) => self.reloc8(t, 0),
            None => self.word(otherwise),
        }
    }

    fn len(&self) -> usize {
        self.bytes.len()
    }

    fn set_constant(&mut self) {
        self.constant = true;
    }
}

pub struct Statics<'ctx, 'm> {
    context: &'ctx Context,
    module: &'m LlvmModule<'ctx>,
    descs: FxHashMap<DescKey<'ctx>, GlobalValue<'ctx>>,
    lits: FxHashMap<Vec<u8>, GlobalValue<'ctx>>,
    nullary: FxHashMap<GlobalValue<'ctx>, GlobalValue<'ctx>>,
    closures: FxHashMap<FunctionValue<'ctx>, GlobalValue<'ctx>>,
    name_counter: usize,
}

impl<'ctx, 'm> Statics<'ctx, 'm> {
    pub fn new(context: &'ctx Context, module: &'m LlvmModule<'ctx>) -> Self {
        Statics {
            context,
            module,
            descs: FxHashMap::default(),
            lits: FxHashMap::default(),
            nullary: FxHashMap::default(),
            closures: FxHashMap::default(),
            name_counter: 0,
        }
    }

    fn raw_array(&self, bytes: &[u8]) -> BasicValueEnum<'ctx> {
        let elems: Vec<_> = bytes
            .iter()
            .map(|&b| self.context.i8_type().const_int(b as u64, false))
            .collect();
        self.context.i8_type().const_array(&elems).into()
    }

    fn data_type(&self, bytes: &[u8], relocs: &[RelocData<'ctx>]) -> BasicTypeEnum<'ctx> {
        if relocs.is_empty() {
            return self.context.i8_type().array_type(bytes.len() as u32).into();
        }
        let mut fields: Vec<BasicTypeEnum<'ctx>> = Vec::new();
        let mut cursor = 0usize;
        for r in relocs {
            let start = r.offset as usize;
            if start > cursor {
                fields.push(
                    self.context
                        .i8_type()
                        .array_type((start - cursor) as u32)
                        .into(),
                );
            }
            fields.push(self.context.i64_type().into());
            cursor = start + 8;
        }
        if cursor < bytes.len() {
            fields.push(
                self.context
                    .i8_type()
                    .array_type((bytes.len() - cursor) as u32)
                    .into(),
            );
        }
        self.context.struct_type(&fields, true).into()
    }

    fn data_initializer(&self, bytes: &[u8], relocs: &[RelocData<'ctx>]) -> BasicValueEnum<'ctx> {
        if relocs.is_empty() {
            return self.raw_array(bytes);
        }
        let mut values: Vec<BasicValueEnum<'ctx>> = Vec::new();
        let mut cursor = 0usize;
        for r in relocs {
            let start = r.offset as usize;
            if start > cursor {
                values.push(self.raw_array(&bytes[cursor..start]));
            }
            let addr = r
                .target
                .const_to_int(self.context.i64_type())
                .const_add(self.context.i64_type().const_int(r.addend as u64, true));
            values.push(addr.into());
            cursor = start + 8;
        }
        if cursor < bytes.len() {
            values.push(self.raw_array(&bytes[cursor..]));
        }
        self.context.const_struct(&values, true).into()
    }

    fn add_data(&mut self, b: DataBuilder<'ctx>) -> GlobalValue<'ctx> {
        let DataBuilder {
            name,
            linkage,
            align,
            constant,
            bytes,
            relocs,
        } = b;
        let ty = self.data_type(&bytes, &relocs);
        let init = self.data_initializer(&bytes, &relocs);
        let g = self
            .module
            .add_global(ty, Some(AddressSpace::default()), &name);
        g.set_linkage(match linkage {
            Linkage::Internal => LlvmLinkage::Internal,
            Linkage::External => LlvmLinkage::External,
        });
        g.set_alignment(align);
        g.set_constant(constant);
        g.set_initializer(&init);
        g
    }

    /// A static C string literal (`const char[]`), with a unique data symbol.
    pub fn cstr(&mut self, bytes: &[u8]) -> GlobalValue<'ctx> {
        let name = format!("em_str{}", self.name_counter);
        self.name_counter += 1;
        let mut data = DataBuilder::new(name, Linkage::Internal, 1);
        data.set_constant();
        data.raw(bytes);
        data.u8(0);
        self.add_data(data)
    }

    /// A static string object (`EM_KIND_STRING`) of `bytes`, with header and length.
    pub fn literal(&mut self, bytes: &[u8]) -> GlobalValue<'ctx> {
        if let Some(&d) = self.lits.get(bytes) {
            return d;
        }
        let string_desc = self.desc(DescKey {
            kind: abi::EM_KIND_STRING,
            nfields: 0,
            tag: 0,
            enum_id: -1,
            name: "String".into(),
            show: None,
            refs: Vec::new(),
            value_size: 0,
        });
        let name = format!("em_s{}", self.lits.len());
        let mut b = DataBuilder::new(name, Linkage::Internal, 8);
        b.set_constant();
        // em_hdr: rc = 0, aux = 0, desc = &em_desc_string
        b.i32(0);
        b.i32(0);
        b.reloc8(string_desc.as_pointer_value(), 0);
        debug_assert_eq!(b.len(), abi::SLOT_OFFSET);
        b.word(bytes.len() as i64);
        b.raw(bytes);
        b.u8(0);
        let sym = self.add_data(b);
        self.lits.insert(bytes.to_vec(), sym);
        sym
    }

    /// The descriptor `em_d{n}` for `key` (the `em_desc` struct of `emela_runtime.h`).
    pub fn desc(&mut self, key: DescKey<'ctx>) -> GlobalValue<'ctx> {
        if let Some(&d) = self.descs.get(&key) {
            return d;
        }
        let n = self.descs.len();
        let refs = if key.refs.is_empty() {
            None
        } else {
            let mut b = DataBuilder::new(format!("em_r{n}"), Linkage::Internal, 1);
            b.set_constant();
            for &r in &key.refs {
                b.u8(u8::from(r));
            }
            Some(self.add_data(b))
        };
        let name = self.cstr(key.name.as_bytes());
        let mut b = DataBuilder::new(format!("em_d{n}"), Linkage::Internal, 8);
        b.set_constant();
        b.i32(key.kind as i32);
        b.i32(key.nfields as i32);
        b.i32(key.tag as i32);
        b.i32(key.enum_id);
        b.reloc8(name.as_pointer_value(), 0);
        b.opt_reloc8(key.show.map(|f| f.as_global_value().as_pointer_value()), 0);
        b.opt_reloc8(refs.map(|r| r.as_pointer_value()), 0);
        b.i32(key.value_size as i32);
        b.i32(0); // padding before `fin`
        b.word(0); // fin
        debug_assert_eq!(b.len(), abi::DESC_SIZE);
        let sym = self.add_data(b);
        self.descs.insert(key, sym);
        sym
    }

    /// A static nullary heap object (`static em_hdr`) of descriptor `desc`.
    pub fn nullary(&mut self, desc: GlobalValue<'ctx>) -> GlobalValue<'ctx> {
        if let Some(&d) = self.nullary.get(&desc) {
            return d;
        }
        let n = self.nullary.len();
        let mut b = DataBuilder::new(format!("em_n{n}"), Linkage::Internal, 8);
        b.set_constant();
        b.i32(0);
        b.i32(0);
        b.reloc8(desc.as_pointer_value(), 0);
        let sym = self.add_data(b);
        self.nullary.insert(desc, sym);
        sym
    }

    /// A static closure record `{em_hdr hdr; em_word fn}` for lifted function `func`.
    pub fn static_closure(&mut self, func: FunctionValue<'ctx>, name: &str) -> GlobalValue<'ctx> {
        if let Some(&d) = self.closures.get(&func) {
            return d;
        }
        let n = self.closures.len();
        let desc = self.desc(DescKey {
            kind: abi::EM_KIND_FIELDS,
            nfields: 1,
            tag: 0,
            enum_id: -1,
            name: name.to_owned(),
            show: None,
            refs: vec![false],
            value_size: 0,
        });
        let mut b = DataBuilder::new(format!("em_k{n}"), Linkage::Internal, 8);
        b.set_constant();
        b.i32(0);
        b.i32(0);
        b.reloc8(desc.as_pointer_value(), 0);
        b.reloc8(func.as_global_value().as_pointer_value(), 0);
        let sym = self.add_data(b);
        self.closures.insert(func, sym);
        sym
    }

    /// A `em_const` cell (`state = 0`).
    pub fn const_cell(&mut self, index: usize, name: &str, is_ref: bool) -> GlobalValue<'ctx> {
        let name_data = self.cstr(name.as_bytes());
        let mut b = DataBuilder::new(format!("em_c{index}"), Linkage::Internal, 8);
        b.i32(0);
        b.i32(0);
        b.word(0); // em_word value at CONST_VALUE_OFFSET
        b.u8(u8::from(is_ref)); // bool ref at CONST_REF_OFFSET
        b.pad_to(8);
        b.word(0); // em_ref defect at CONST_DEFECT_OFFSET
        b.reloc8(name_data.as_pointer_value(), 0);
        debug_assert_eq!(b.len(), abi::CONST_SIZE);
        self.add_data(b)
    }

    /// A mutable global 8-byte word (for an export's argument or result, or `em_sched`).
    pub fn global_word(
        &mut self,
        name: impl Into<String>,
        init: Option<GlobalValue<'ctx>>,
    ) -> GlobalValue<'ctx> {
        let mut b = DataBuilder::new(name.into(), Linkage::Internal, 8);
        b.opt_reloc8(init.map(|g| g.as_pointer_value()), 0);
        self.add_data(b)
    }

    /// An immutable table of function pointers (`em_sched_functions`).
    pub fn function_table(
        &mut self,
        name: impl Into<String>,
        functions: &[FunctionValue<'ctx>],
    ) -> GlobalValue<'ctx> {
        let mut b = DataBuilder::new(name.into(), Linkage::Internal, 8);
        b.set_constant();
        for &f in functions {
            b.reloc8(f.as_global_value().as_pointer_value(), 0);
        }
        self.add_data(b)
    }
}

/// The byte offset of slot `slot` of a heap object (`em_hdr` plus `slot` 8-byte `em_word`s).
pub(crate) fn slot_offset(slot: i64) -> i64 {
    abi::SLOT_OFFSET as i64 + slot * abi::SLOT_SIZE as i64
}

/// The ABI scalar for storing a value of representation `repr` in an `em_word` slot.
pub fn word_scalar(repr: Repr) -> Scalar {
    match repr {
        Repr::I32 => Scalar::I32,
        Repr::I64 => Scalar::I64,
        Repr::F64 => Scalar::F64,
        Repr::Ref | Repr::Void => Scalar::I64,
    }
}
