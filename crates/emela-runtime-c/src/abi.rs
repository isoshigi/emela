//! The C ABI constants of the fixed Emela runtime (`emela_runtime.h`, `emela.h`).
//!
//! Native backends that emit code against the C runtime use these instead of spelling offsets and
//! discriminants as literals. Every value matches a declaration in [`crate::RUNTIME_H`]:
//!
//! - `em_hdr` is 16 bytes: `rc` (`u32` at +0), `aux` (`u32` at +4), `desc` (`em_desc *` at +8);
//!   the first 8 bytes double as a free-list link (`em_obj *`). 8-byte `em_word` slots start at
//!   +16 (`SLOT_OFFSET`).
//! - `em_desc` is a C struct in the host ABI (the offsets below are the x86-64 SysV ones used by
//!   `emela-codegen-llvm`); `em_const` holds the state, value, reference flag, defect and name of a
//!   const cell.

/// Size in bytes of `em_hdr` (`sizeof(em_hdr)`).
pub const HDR_SIZE: usize = 16;
/// Byte offset of `em_word slots[0]` from an `em_ref` (`offsetof(em_obj, slots)`).
pub const SLOT_OFFSET: usize = 16;
/// Size in bytes of one `em_word` slot.
pub const SLOT_SIZE: usize = 8;
/// Byte offset of `em_hdr.u.h.rc` (`u32`).
pub const RC_OFFSET: usize = 0;
/// Byte offset of `em_hdr.u.h.aux` (`u32`).
pub const AUX_OFFSET: usize = 4;
/// Byte offset of `em_hdr.desc` (`em_desc *`).
pub const DESC_OFFSET: usize = 8;
/// Byte offset of `em_hdr.u.next` (`em_obj *`), aliasing `rc`/`aux` on a free block.
pub const NEXT_OFFSET: usize = 0;

/// Byte offsets of the fields of the C struct `em_desc` (x86-64 SysV ABI, `sizeof == 56`).
pub const DESC_KIND_OFFSET: usize = 0;
pub const DESC_NFIELDS_OFFSET: usize = 4;
pub const DESC_TAG_OFFSET: usize = 8;
pub const DESC_ENUM_ID_OFFSET: usize = 12;
pub const DESC_NAME_OFFSET: usize = 16;
pub const DESC_SHOW_OFFSET: usize = 24;
pub const DESC_REFS_OFFSET: usize = 32;
pub const DESC_VALUE_SIZE_OFFSET: usize = 40;
pub const DESC_FIN_OFFSET: usize = 48;
/// Size in bytes of `em_desc` (x86-64 SysV ABI).
pub const DESC_SIZE: usize = 56;

/// Byte offsets of the fields of the C struct `em_const` (x86-64 SysV ABI, `sizeof == 40`).
pub const CONST_STATE_OFFSET: usize = 0;
pub const CONST_VALUE_OFFSET: usize = 8;
pub const CONST_REF_OFFSET: usize = 16;
pub const CONST_DEFECT_OFFSET: usize = 24;
pub const CONST_NAME_OFFSET: usize = 32;
/// Size in bytes of `em_const` (x86-64 SysV ABI).
pub const CONST_SIZE: usize = 40;
/// The state of a const cell whose value is ready (`em_const_enter` fast path).
pub const CONST_READY: i32 = 2;

/// `em_desc.kind`: fixed fields (enums, tuples, records, cons cells, closures, handlers, cells,
/// boxes).
pub const EM_KIND_FIELDS: u32 = 0;
/// `em_desc.kind`: a String or Bytes (slot 0 the byte length, then the bytes and a NUL).
pub const EM_KIND_STRING: u32 = 1;
/// `em_desc.kind`: an evidence table (slot 0 the binding count n, then n effect/handler pairs).
pub const EM_KIND_EVIDENCE: u32 = 2;
/// `em_desc.kind`: a host value of an `@external type`, never freed by Emela.
pub const EM_KIND_HOST: u32 = 3;
/// `em_desc.kind`: a runtime `HostCall` object with a finalizer.
pub const EM_KIND_RUNTIME: u32 = 4;
/// `em_desc.kind`: an Array (slot 0 the length n, then the n elements).
pub const EM_KIND_ARRAY: u32 = 5;

/// `EM_REPR_*` representation codes passed to the runtime (one word per value).
pub const EM_REPR_VOID: u32 = 0;
pub const EM_REPR_I32: u32 = 1;
pub const EM_REPR_I64: u32 = 2;
pub const EM_REPR_F64: u32 = 3;
pub const EM_REPR_REF: u32 = 4;

/// `EM_HOST_*` kinds for `suspend fn` external tasks (`em_task_new`).
pub const EM_HOST_UNIT: i32 = 0;
pub const EM_HOST_INT: i32 = 1;
pub const EM_HOST_INT64: i32 = 2;
pub const EM_HOST_FLOAT: i32 = 3;
pub const EM_HOST_BOOL: i32 = 4;
pub const EM_HOST_STRING: i32 = 5;
pub const EM_HOST_HANDLE: i32 = 6;
pub const EM_HOST_BYTES: i32 = 7;
pub const EM_HOST_UINT8: i32 = 8;
pub const EM_HOST_UINT: i32 = 9;
pub const EM_HOST_UINT64: i32 = 10;

/// The largest slot count that has a bin in `em_bins`.
pub const EM_BIN_MAX: usize = 30;
/// The number of entries in `em_bins` (`EM_BIN_MAX + 1`).
pub const EM_BIN_COUNT: usize = EM_BIN_MAX + 1;
/// The largest object size (in bytes, including the header) that `em_alloc` puts in a bin.
pub const EM_BIN_SIZE_MAX: usize = HDR_SIZE + EM_BIN_MAX * SLOT_SIZE;

/// The representation code of a scalar leaf of [`emela_lir::Repr`].
pub fn repr_code(r: emela_lir::Repr) -> u32 {
    match r {
        emela_lir::Repr::Void => EM_REPR_VOID,
        emela_lir::Repr::I32 => EM_REPR_I32,
        emela_lir::Repr::I64 => EM_REPR_I64,
        emela_lir::Repr::F64 => EM_REPR_F64,
        emela_lir::Repr::Ref => EM_REPR_REF,
    }
}

/// The fixed C runtime's array descriptor contract for an element form: `(refs[0], value_size)`.
/// An inline all-scalar element has `refs[0] = false` and `value_size = 8 * slots`; a one-word
/// element keeps `value_size = 0`.
pub fn array_descriptor_fields(form: &emela_lir::ArrayElementForm) -> (bool, u32) {
    (form.refs(), form.value_size())
}

/// The fixed C runtime's descriptor contract for the box of one inline element: fixed fields,
/// one slot per scalar leaf, no references, and `value_size = 8 * slots`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArrayElementDesc {
    pub kind: u32,
    pub nfields: usize,
    pub tag: u32,
    pub name: String,
    pub refs: Vec<bool>,
    pub value_size: u32,
}

/// The descriptor of the box of an inline element, or `None` for a one-word element (which the
/// runtime stores directly rather than through a box of this shape).
pub fn array_element_descriptor(form: &emela_lir::ArrayElementForm) -> Option<ArrayElementDesc> {
    let emela_lir::ArrayElementForm::Inline(layout) = form else {
        return None;
    };
    Some(ArrayElementDesc {
        kind: EM_KIND_FIELDS,
        nfields: layout.slots(),
        tag: layout.tag,
        name: layout.name.clone(),
        refs: vec![false; layout.slots()],
        value_size: layout.size as u32,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RUNTIME_H;

    #[test]
    fn constants_match_the_runtime_header() {
        assert_eq!(EM_BIN_COUNT, EM_BIN_MAX + 1);
        assert_eq!(EM_BIN_SIZE_MAX, HDR_SIZE + EM_BIN_MAX * SLOT_SIZE);
        assert_eq!(SLOT_OFFSET, HDR_SIZE);
        assert!(RUNTIME_H.contains("#define EM_BIN_MAX 30"));
        assert!(RUNTIME_H.contains("EM_KIND_ARRAY = 5"));
        assert!(RUNTIME_H.contains("EM_HOST_UINT64 = 10"));
        assert!(RUNTIME_H.contains(
            "enum { EM_REPR_VOID = 0, EM_REPR_I32 = 1, EM_REPR_I64 = 2, EM_REPR_F64 = 3, EM_REPR_REF = 4 }"
        ));
        assert_eq!(repr_code(emela_lir::Repr::Ref), EM_REPR_REF);
    }

    #[test]
    fn the_array_descriptor_contract_matches_the_runtime() {
        use emela_core::{EnumDef, Type, TypeId, VariantDef};
        let mut core = emela_core::Module::new();
        let point = {
            let def = EnumDef {
                name: "Point".to_owned(),
                params: 0,
                variants: vec![VariantDef::named(
                    "Point",
                    vec![("x", TypeId::INT), ("y", TypeId::INT)],
                )],
                error: false,
                external: false,
            };
            let id = core.add_enum(def);
            core.types.enum_type(id, vec![])
        };
        let array = core.types.intern(Type::Array(point));
        let form = emela_lir::ArrayElementForm::of_array(&core, array);
        assert_eq!(array_descriptor_fields(&form), (false, 16));
        let desc = array_element_descriptor(&form).expect("an inline element box");
        assert_eq!(desc.kind, EM_KIND_FIELDS);
        assert_eq!(desc.nfields, 2);
        assert_eq!(desc.refs, [false, false]);
        assert_eq!(desc.value_size, 16);
        assert_eq!(desc.name, "Point");

        let ints = core.types.intern(Type::Array(TypeId::INT));
        let word = emela_lir::ArrayElementForm::of_array(&core, ints);
        assert_eq!(array_descriptor_fields(&word), (false, 0));
        assert!(array_element_descriptor(&word).is_none());
    }

    /// An `Any` box of a value held by value holds the box of the value in slot 0 and owns it;
    /// a box of a scalar holds no reference.
    #[test]
    fn the_any_box_descriptor_contract_matches_the_runtime() {
        assert!(RUNTIME_H.contains("extern const em_desc em_desc_box_val;"));
        assert!(RUNTIME_H.contains("extern const em_desc em_desc_box_ref;"));
        assert!(RUNTIME_H.contains("em_ref em_box(em_word w);"));
        assert!(RUNTIME_H.contains("em_ref em_box_ref(em_word w);"));
        assert!(RUNTIME_H.contains("typedef struct em_views {"));
        assert!(RUNTIME_H.contains("} em_views;"));
        assert!(RUNTIME_H.contains("void em_views_release(em_views *v);"));
        assert!(RUNTIME_H.contains("em_ref em_box_view(em_views *v, em_word w);"));
        assert!(crate::RUNTIME_C.contains(
            "const em_desc em_desc_box_val = {EM_KIND_FIELDS, 1, 0, -1, \"box\", NULL, em_refs_none};"
        ));
        assert!(crate::RUNTIME_C.contains(
            "const em_desc em_desc_box_ref = {EM_KIND_FIELDS, 1, 0, -1, \"box\", NULL, em_refs_one};"
        ));
    }

    /// The LLVM allocator shims read the guard constants exported by the runtime; the header
    /// and the runtime source must agree on their definitions.
    #[test]
    fn allocator_guard_constants_match_the_runtime() {
        assert!(RUNTIME_H.contains("extern const uint8_t emela_rt_alloc_guarded;"));
        assert!(RUNTIME_H.contains("extern const uint8_t emela_rt_cell_guarded;"));
        assert!(RUNTIME_H.contains("#if !defined(EM_ASAN) && !defined(EMELA_ALLOC_STATS)"));
        assert!(RUNTIME_H.contains("#if defined(EM_ASAN) || defined(EMELA_ALLOC_STATS)"));
        assert!(
            crate::RUNTIME_C
                .contains("const uint8_t emela_rt_alloc_guarded = EMELA_RT_ALLOC_GUARDED;")
        );
        assert!(
            crate::RUNTIME_C
                .contains("const uint8_t emela_rt_cell_guarded = EMELA_RT_CELL_GUARDED;")
        );
    }
}
