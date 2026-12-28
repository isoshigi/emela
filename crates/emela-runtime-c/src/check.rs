//! What the native target does not support yet, found on the Flow IR before the Heap IR passes.
//!
//! The check runs after monomorphisation from the entry, so it only sees what the entry reaches
//! (`[target.native.unsupported]`). The C and LLVM backends share it; each maps [`ErrorKind`] to
//! its own diagnostic type.

use emela_core::Type;
use emela_lir::{Function, Module};

/// A construct the native target cannot compile yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub kind: ErrorKind,
    pub message: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorKind {
    /// A feature the native target does not support yet.
    Unsupported,
    /// An external function reachable from the entry takes or returns a callback (E5201).
    Callback,
    /// An external function reachable from the entry, or an exported fn, takes or returns a type
    /// the native target does not support at the boundary yet: an Array (E5204,
    /// `[ext.boundary]`).
    BoundaryType,
}

impl Error {
    fn new(kind: ErrorKind, message: impl Into<String>) -> Self {
        Error {
            kind,
            message: message.into(),
        }
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

impl From<ErrorKind> for emela_lir::prepare::ErrorKind {
    fn from(kind: ErrorKind) -> Self {
        match kind {
            ErrorKind::Unsupported => emela_lir::prepare::ErrorKind::Unsupported,
            ErrorKind::Callback => emela_lir::prepare::ErrorKind::Callback,
            ErrorKind::BoundaryType => emela_lir::prepare::ErrorKind::BoundaryType,
        }
    }
}

impl From<Error> for emela_lir::prepare::Error {
    fn from(error: Error) -> Self {
        emela_lir::prepare::Error::new(error.kind.into(), error.message)
    }
}

/// Every construct reachable from the entry (the module holds only reachable functions after
/// monomorphisation) that the native target cannot compile yet.
pub fn unsupported(m: &Module) -> Vec<Error> {
    let mut found = Found::default();
    for (_, f) in m.functions.iter() {
        if let Some(ext) = &f.external {
            if ext.binding("c").is_some() {
                external(m, f, &mut found);
            }
            continue;
        }
    }
    found.errors
}

#[derive(Default)]
struct Found {
    errors: Vec<Error>,
}

impl Found {
    fn report(&mut self, kind: ErrorKind, message: String) {
        if !self.errors.iter().any(|e| e.message == message) {
            self.errors.push(Error::new(kind, message));
        }
    }
}

/// An external function with `@external(c, ...)`: E5201 for callbacks and E5204 for Arrays,
/// whose C form is not decided yet (`[ext.boundary]`). A `suspend fn` external function completes
/// its task later (spec 12.6).
fn external(m: &Module, f: &Function, found: &mut Found) {
    let name = display_name(&f.name);
    let params = f.params.iter().map(|&p| (f.vars[p].ty, "takes"));
    for (ty, verb) in params.chain([(f.ret, "returns")]) {
        match m.core.ty(ty) {
            Type::Fn(_) => found.report(
                ErrorKind::Callback,
                format!(
                    "external function `{name}` {verb} a callback, which target `native` does not support yet"
                ),
            ),
            Type::Array(_) => {
                let ty = emela_lir::core_ty(&m.core, ty);
                found.report(
                    ErrorKind::BoundaryType,
                    format!(
                        "external function `{name}` {verb} `{ty}`, which target `native` does not support yet"
                    ),
                );
            }
            _ => {}
        }
    }
}

/// The source name of an IR function: without the suffixes of generated functions (`$closure0`)
/// and monomorphized copies (`[Int]`).
pub fn display_name(name: &str) -> &str {
    name.split(['$', '[']).next().unwrap_or(name)
}
