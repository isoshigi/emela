//! POC (`Std.State.States`, trial): region-tracked cells in linear memory.
//!
//! A tracked cell is a descriptor-kind-3 block of 4 slots: [0] the cell value (the slot a
//! plain cell uses, so `CellGet`/`CellSet` need no change), [1] the previous cell in its
//! region, [2] the next, [3] the owning region (a non-owning back-pointer, so the region
//! list never keeps a cell alive). A region is a kind-4 block whose slot 0 is the list head.
//! `alloc::free` unlinks a tracked cell when its count reaches zero (`unlink` below), and
//! `region_end` severs every cell still linked, so cycles in a region die with it.

use super::*;

pub(super) const FUNCS: &[Sig] = &[
    ("region_begin", &[], &[ValType::I32]),
    (
        "region_cell_new",
        &[ValType::I32, ValType::I32, ValType::I32],
        &[ValType::I32],
    ),
    ("region_end", &[ValType::I32], &[]),
];

pub(super) fn locals(name: &str) -> Vec<(u32, ValType)> {
    match name {
        // cell
        "region_begin" => i32s(1),
        // cell, head, desc
        "region_cell_new" => i32s(3),
        // cell, old, prev, next, reg, refs (after the region parameter)
        "region_end" => i32s(6),
        _ => Vec::new(),
    }
}

pub(super) fn used(b: &Builder) -> bool {
    b.uses_regions()
}

pub(super) fn emit(b: &mut Builder, name: &str, ins: &mut InstructionSink) -> bool {
    match name {
        "region_begin" => region_begin(b, ins),
        "region_cell_new" => region_cell_new(b, ins),
        "region_end" => region_end(b, ins),
        _ => return false,
    }
    true
}

/// The descriptor of a region block.
pub(crate) fn region_desc(b: &mut Builder) -> u32 {
    b.desc(DescKey {
        kind: DESC_KIND_REGION,
        tag: 0,
        enum_id: -1,
        name: "Region".to_owned(),
        show: None,
        refs: vec![false],
        stride: 0,
    })
}

fn load_at(ins: &mut InstructionSink, base: u32, off: u32) {
    ins.local_get(base);
    ins.i32_const(off as i32);
    ins.i32_add();
    ins.i32_load(mem(0, 4));
}

fn store_at(ins: &mut InstructionSink, base: u32, off: u32, value: impl FnOnce(&mut InstructionSink)) {
    ins.local_get(base);
    ins.i32_const(off as i32);
    ins.i32_add();
    value(ins);
    ins.i32_store(mem(0, 4));
}

/// Unlinks the tracked cell in local `cell` from its region, using `reg`/`prev`/`next` as
/// scratch. A cell `region_end` already severed has a null region slot and is left alone.
pub(super) fn unlink(
    ins: &mut InstructionSink,
    cell: u32,
    reg: u32,
    prev: u32,
    next: u32,
) {
    load_at(ins, cell, HDR + 24);
    ins.local_set(reg);
    ins.local_get(reg);
    ins.if_(BlockType::Empty);
    load_at(ins, cell, HDR + 8);
    ins.local_set(prev);
    load_at(ins, cell, HDR + 16);
    ins.local_set(next);
    ins.local_get(prev);
    ins.if_(BlockType::Empty);
    store_at(ins, prev, HDR + 16, |ins| { ins.local_get(next); });
    ins.else_();
    store_at(ins, reg, HDR, |ins| { ins.local_get(next); });
    ins.end();
    ins.local_get(next);
    ins.if_(BlockType::Empty);
    store_at(ins, next, HDR + 8, |ins| { ins.local_get(prev); });
    ins.end();
    for off in [HDR + 8, HDR + 16, HDR + 24] {
        store_at(ins, cell, off, |ins| { ins.i32_const(0); });
    }
    ins.end();
}

fn region_begin(b: &mut Builder, ins: &mut InstructionSink) {
    const CELL: u32 = 0;
    let desc = region_desc(b);
    ins.i32_const(1);
    ins.i32_const(desc as i32);
    ins.call(rt(b, "alloc"));
    ins.local_set(CELL);
    store_at(ins, CELL, HDR, |ins| { ins.i32_const(0); });
    ins.local_get(CELL);
}

fn region_cell_new(b: &mut Builder, ins: &mut InstructionSink) {
    const CELL: u32 = 3;
    const HEAD: u32 = 4;
    ins.i32_const(4);
    ins.local_get(2);
    ins.call(rt(b, "alloc"));
    ins.local_set(CELL);
    store_at(ins, CELL, HDR, |ins| { ins.local_get(1); });
    load_at(ins, 0, HDR);
    ins.local_set(HEAD);
    store_at(ins, CELL, HDR + 8, |ins| { ins.i32_const(0); });
    store_at(ins, CELL, HDR + 16, |ins| { ins.local_get(HEAD); });
    store_at(ins, CELL, HDR + 24, |ins| { ins.local_get(0); });
    ins.local_get(HEAD);
    ins.if_(BlockType::Empty);
    store_at(ins, HEAD, HDR + 8, |ins| { ins.local_get(CELL); });
    ins.end();
    store_at(ins, 0, HDR, |ins| { ins.local_get(CELL); });
    ins.local_get(CELL);
}

fn region_end(b: &mut Builder, ins: &mut InstructionSink) {
    const CELL: u32 = 1;
    const OLD: u32 = 2;
    const PREV: u32 = 3;
    const NEXT: u32 = 4;
    const REG: u32 = 5;
    const REFS: u32 = 6;
    ins.block(BlockType::Empty);
    ins.loop_(BlockType::Empty);
    load_at(ins, 0, HDR);
    ins.local_set(CELL);
    ins.local_get(CELL);
    ins.i32_eqz();
    ins.br_if(1);
    unlink(ins, CELL, REG, PREV, NEXT);
    load_at(ins, CELL, HDR);
    ins.local_set(OLD);
    store_at(ins, CELL, HDR, |ins| { ins.i32_const(0); });
    // Drop the severed value only when slot 0 of the cell's descriptor holds a reference.
    ins.local_get(CELL);
    ins.i32_load(mem(8, 4));
    ins.local_set(REFS);
    ins.local_get(REFS);
    ins.i32_load(mem(DESC_REFS, 4));
    ins.local_set(REFS);
    ins.local_get(REFS);
    ins.if_(BlockType::Empty);
    ins.local_get(REFS);
    ins.i32_load8_u(mem(0, 1));
    ins.if_(BlockType::Empty);
    ins.local_get(OLD);
    ins.call(rt(b, "drop"));
    ins.end();
    ins.end();
    ins.br(0);
    ins.end();
    ins.end();
}
