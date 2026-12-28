//! Low-level machine types shared by the runtime ABI catalogue and the direct LLVM builder.
//!
//! These are type descriptors only: there is no intermediate instruction or CFG IR. Values are
//! emitted straight into LLVM through the builder wrapper in [`crate::emit::builder`].

/// A machine-level ABI type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ty {
    /// 32-bit integer (Emela Int, Bool, enum tags, `em_word` parts).
    I32,
    /// 64-bit integer (Emela Int64, `size_t`, raw 64-bit word).
    I64,
    /// IEEE 754 double (Emela Float).
    F64,
    /// A pointer to a heap object, static data, function or C host value.
    Ptr,
    /// No value. Allowed only as a function result.
    Void,
    /// `{ uint8_t *data; size_t len; }` (`em_bytes`), returned in two integer registers on
    /// x86-64 SysV. Allowed only as a function result.
    Pair,
    /// A by-value aggregate: [`crate::values::Values`] holds its scalar leaves in field order.
    /// Each leaf occupies one 8-byte slot when the value is boxed at a runtime boundary.
    Agg(AggId),
}

/// An index into the module's by-value aggregate layouts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AggId(u32);

impl AggId {
    #[inline]
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    /// The zero-based index into the layout table.
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl std::fmt::Display for AggId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

/// The by-value layout of a record or tuple: its scalar leaves, in field order.
///
/// A nested record or tuple expands in place, so the leaves are the slots a box of the value
/// has (`I32` occupies one 8-byte slot, with the high four bytes zero). A value of this type
/// is held as one scalar LLVM value per leaf in locals, parameters and results; it is boxed
/// only where the runtime ABI needs a heap reference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Agg {
    /// The record, tuple or variant name (for box descriptors and dumps).
    pub name: String,
    /// The flattened scalar leaves.
    pub leaves: Vec<Scalar>,
    /// The leaf span `[start, start + len)` of each field in field-definition order.
    pub fields: Vec<FieldSpan>,
}

/// The leaf range of one field of an [`Agg`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FieldSpan {
    pub start: usize,
    pub len: usize,
}

impl Agg {
    pub fn slots(&self) -> usize {
        self.leaves.len()
    }

    pub fn field(&self, index: usize) -> FieldSpan {
        self.fields[index]
    }
}

/// The scalar types that may appear in arithmetic, comparison, load and store.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Scalar {
    I32,
    I64,
    F64,
    Ptr,
}

impl From<Scalar> for Ty {
    fn from(s: Scalar) -> Self {
        match s {
            Scalar::I32 => Ty::I32,
            Scalar::I64 => Ty::I64,
            Scalar::F64 => Ty::F64,
            Scalar::Ptr => Ty::Ptr,
        }
    }
}

impl Scalar {
    pub fn ty(self) -> Ty {
        Ty::from(self)
    }

    pub fn is_int(self) -> bool {
        matches!(self, Scalar::I32 | Scalar::I64 | Scalar::Ptr)
    }
}

/// A function signature in the C ABI.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Sig {
    pub params: Vec<Ty>,
    pub ret: Ty,
}

impl Sig {
    pub fn new(params: impl IntoIterator<Item = Ty>, ret: Ty) -> Self {
        Sig {
            params: params.into_iter().collect(),
            ret,
        }
    }

    /// The number of values a `return` of this signature carries.
    pub fn ret_count(&self) -> usize {
        match self.ret {
            Ty::Void => 0,
            Ty::Pair => 2,
            _ => 1,
        }
    }
}

/// A constant operand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Const {
    I32(i32),
    I64(i64),
    /// The IEEE 754 bit pattern, so `-0.0` and NaNs are preserved exactly.
    F64Bits(u64),
}

impl Const {
    pub fn ty(self) -> Ty {
        match self {
            Const::I32(_) => Ty::I32,
            Const::I64(_) => Ty::I64,
            Const::F64Bits(_) => Ty::F64,
        }
    }
}

/// Whether a symbol has external (ELF global) linkage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Linkage {
    Internal,
    External,
}

/// Integer and pointer binary operations. Integer operations wrap; division and remainder are
/// defined by the runtime wrappers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntBinOp {
    Add,
    Sub,
    Mul,
    /// Unsigned division (the operands' bits are interpreted as unsigned).
    UDiv,
    /// Unsigned remainder.
    URem,
    BitAnd,
    BitOr,
    BitXor,
    /// Shift left by `b` (low 6/5 bits of `b` on x86-64).
    Shl,
    /// Arithmetic (signed) shift right.
    Shr,
    /// Logical (unsigned) shift right.
    UShr,
}

/// Floating-point binary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum F64BinOp {
    Add,
    Sub,
    Mul,
    Div,
}

/// Unary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnOp {
    /// Two's-complement negation (integers) or sign flip (floats).
    Neg,
    /// Bitwise complement (integers).
    BitNot,
    /// Logical negation, returning 0 or 1.
    LogNot,
}

/// Comparison operations, producing an `I32` (0 or 1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    /// Signed less than.
    Lt,
    /// Signed less than or equal.
    Le,
    /// Signed greater than.
    Gt,
    /// Signed greater than or equal.
    Ge,
    /// Unsigned less than.
    Ult,
    /// Unsigned less than or equal.
    Ule,
    /// Unsigned greater than.
    Ugt,
    /// Unsigned greater than or equal.
    Uge,
}
