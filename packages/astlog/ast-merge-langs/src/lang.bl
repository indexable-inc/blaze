use crate::{profiles, types::Profile};

/// The grammars blaze lints: its code, its manifests and configs, and its scripts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Lang {
    Rust,
    Toml,
    Python,
}

impl Lang {
    #[must_use]
    pub fn to_tree_sitter(self) -> tree_sitter::Language {
        match self {
            Self::Rust => tree_sitter_rust::LANGUAGE.into(),
            Self::Toml => tree_sitter_toml_ng::LANGUAGE.into(),
            Self::Python => tree_sitter_python::LANGUAGE.into(),
        }
    }

    #[must_use]
    pub fn profile(self) -> &'static Profile {
        profiles::get(self)
    }

    #[must_use]
    pub const fn all() -> &'static [Self] {
        &[Self::Rust, Self::Toml, Self::Python]
    }

    #[must_use]
    pub fn name(self) -> &'static str {
        self.profile().name
    }
}

/// The language of the file at `path`, a `/`-separated path's text: by its file name (the last
/// component, trailing `/`s ignored; `Cargo.toml`), then by its extension (what follows the
/// name's last `.`, when the name does not start with it: `rs` of `main.rs`, none of `.bashrc`).
#[must_use]
pub fn detect(path: &str) -> Option<Lang> {
    let file_name = file_name(path)?;
    for lang in Lang::all() {
        if lang.profile().file_names.contains(&file_name) {
            return Some(*lang);
        }
    }

    let ext = extension(file_name)?;
    for lang in Lang::all() {
        if lang.profile().extensions.contains(&ext) {
            return Some(*lang);
        }
    }

    None
}

/// The last component of `path`, trailing `/`s ignored; none for an empty one, `.` or `..`.
fn file_name(path: &str) -> Option<&str> {
    let name = path.trim_end_matches('/').rsplit('/').next()?;
    match name {
        "" | "." | ".." => None,
        name => Some(name),
    }
}

/// What follows the last `.` of `file_name`, unless that `.` is its first byte.
fn extension(file_name: &str) -> Option<&str> {
    match file_name.rsplit_once('.') {
        Some(("", _)) | None => None,
        Some((_, ext)) => Some(ext),
    }
}

#[must_use]
pub fn detect_from_extension(ext: &str) -> Option<Lang> {
    let ext = ext.strip_prefix('.').unwrap_or(ext);
    for lang in Lang::all() {
        if lang.profile().extensions.contains(&ext) {
            return Some(*lang);
        }
    }
    None
}
