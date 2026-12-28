//! The fixed runtime layout: descriptors and static data objects emitted as NIR data.
//!
//! All shapes follow `emela_runtime.h`. A by-value aggregate ([`crate::nir::Agg`]) is a heap
//! reference at runtime boundaries, boxed in an object whose descriptor has `value_size =
//! 8 * leaves.len()` and `refs` all false, matching the C backend's `em_box_value`.

use crate::nir::{DataBuilder, DataId, FuncId, Linkage, Module, Scalar, Symbol};
use emela_lir::Repr;
use emela_runtime_c::abi;

use rustc_hash::FxHashMap;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DescKey {
    pub kind: u32,
    pub nfields: usize,
    pub tag: u32,
    pub enum_id: i32,
    pub name: String,
    pub show: Option<FuncId>,
    pub refs: Vec<bool>,
    /// Byte size of one value stored inline in the slots (`em_desc.value_size`), 0 for a
    /// one-word element. A box of a by-value aggregate uses `8 * leaves.len()`.
    pub value_size: u32,
}

pub struct Statics<'a> {
    m: &'a mut Module,
    descs: FxHashMap<DescKey, DataId>,
    lits: FxHashMap<Vec<u8>, DataId>,
    nullary: FxHashMap<DataId, DataId>,
    closures: FxHashMap<FuncId, DataId>,
    name_counter: usize,
}

impl<'a> Statics<'a> {
    pub fn new(m: &'a mut Module) -> Self {
        Statics {
            m,
            descs: FxHashMap::default(),
            lits: FxHashMap::default(),
            nullary: FxHashMap::default(),
            closures: FxHashMap::default(),
            name_counter: 0,
        }
    }

    pub fn module(&mut self) -> &mut Module {
        self.m
    }

    /// A static C string literal (`const char[]`), with a unique NIR data symbol.
    pub fn cstr(&mut self, bytes: &[u8]) -> DataId {
        let name = format!("em_str{}", self.name_counter);
        self.name_counter += 1;
        let mut data = DataBuilder::new(name, Linkage::Internal, 1);
        data.set_constant();
        data.raw(bytes);
        data.u8(0);
        self.m.add_data(data.finish())
    }

    /// A static string object (`EM_KIND_STRING`) of `bytes`, with header and length.
    pub fn literal(&mut self, bytes: &[u8]) -> DataId {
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
        let sym = self.m.add_data({
            let mut b = DataBuilder::new(name, Linkage::Internal, 8);
            b.set_constant();
            // em_hdr: rc = 0, aux = 0, desc = &em_desc_string
            b.i32(0);
            b.i32(0);
            b.reloc8(Symbol::Data(string_desc), 0);
            debug_assert_eq!(b.len(), abi::SLOT_OFFSET);
            b.word(bytes.len() as i64);
            b.raw(bytes);
            b.u8(0);
            b.finish()
        });
        self.lits.insert(bytes.to_vec(), sym);
        sym
    }

    /// The descriptor `em_d{n}` for `key` (the `em_desc` struct of `emela_runtime.h`).
    pub fn desc(&mut self, key: DescKey) -> DataId {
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
            Some(self.m.add_data(b.finish()))
        };
        let name = self.cstr(key.name.as_bytes());
        let sym = self.m.add_data({
            let mut b = DataBuilder::new(format!("em_d{n}"), Linkage::Internal, 8);
            b.set_constant();
            b.i32(key.kind as i32);
            b.i32(key.nfields as i32);
            b.i32(key.tag as i32);
            b.i32(key.enum_id);
            b.reloc8(Symbol::Data(name), 0);
            b.opt_reloc8(key.show.map(Symbol::Func), 0);
            b.opt_reloc8(refs.map(Symbol::Data), 0);
            b.i32(key.value_size as i32);
            b.i32(0); // padding before `fin`
            b.word(0); // fin
            debug_assert_eq!(b.len(), abi::DESC_SIZE);
            b.finish()
        });
        self.descs.insert(key, sym);
        sym
    }

    /// A static nullary heap object (`static em_hdr`) of descriptor `desc`.
    pub fn nullary(&mut self, desc: DataId) -> DataId {
        if let Some(&d) = self.nullary.get(&desc) {
            return d;
        }
        let n = self.nullary.len();
        let sym = self.m.add_data({
            let mut b = DataBuilder::new(format!("em_n{n}"), Linkage::Internal, 8);
            b.set_constant();
            b.i32(0);
            b.i32(0);
            b.reloc8(Symbol::Data(desc), 0);
            b.finish()
        });
        self.nullary.insert(desc, sym);
        sym
    }

    /// A static closure record `{em_hdr hdr; em_word fn}` for lifted function `func`.
    pub fn static_closure(&mut self, func: FuncId, name: &str) -> DataId {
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
        let sym = self.m.add_data({
            let mut b = DataBuilder::new(format!("em_k{n}"), Linkage::Internal, 8);
            b.set_constant();
            b.i32(0);
            b.i32(0);
            b.reloc8(Symbol::Data(desc), 0);
            b.reloc8(Symbol::Func(func), 0);
            b.finish()
        });
        self.closures.insert(func, sym);
        sym
    }

    /// A `em_const` cell (`state = 0`).
    pub fn const_cell(&mut self, index: usize, name: &str, is_ref: bool) -> DataId {
        let name_data = self.cstr(name.as_bytes());
        let mut b = DataBuilder::new(format!("em_c{index}"), Linkage::Internal, 8);
        b.i32(0);
        b.i32(0);
        b.word(0); // em_word value at CONST_VALUE_OFFSET
        b.u8(u8::from(is_ref)); // bool ref at CONST_REF_OFFSET
        b.pad_to(8);
        b.word(0); // em_ref defect at CONST_DEFECT_OFFSET
        b.reloc8(Symbol::Data(name_data), 0);
        debug_assert_eq!(b.len(), abi::CONST_SIZE);
        self.m.add_data(b.finish())
    }

    /// A mutable global 8-byte word (for an export's argument or result, or `em_sched`).
    pub fn global_word(&mut self, name: impl Into<String>, init: Option<Symbol>) -> DataId {
        let mut b = DataBuilder::new(name, Linkage::Internal, 8);
        b.opt_reloc8(init, 0);
        self.m.add_data(b.finish())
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
