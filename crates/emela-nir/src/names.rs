//! Symbol names used by the NIR lowering.
//!
//! These match the names the C backend uses for its functions, so the two native representations
//! of the same program have the same symbol names. They are local to NIR: no dependency on the
//! C emitter.

/// A C-ABI symbol for the IR function `index` named `name`: `e12_show_List_Int_`.
pub(crate) fn function(index: usize, name: &str) -> String {
    let mut out = format!("e{index}_");
    for c in name.chars().take(48) {
        out.push(if c.is_ascii_alphanumeric() { c } else { '_' });
    }
    out
}

/// Whether `name` can be used as a C identifier (a host function name, spec 12.1).
pub(crate) fn is_c_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The source name of an IR function: without generated suffixes.
pub(crate) fn display_name(name: &str) -> &str {
    name.split(['$', '[']).next().unwrap_or(name)
}
