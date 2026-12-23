//! The small enums of `compiler/rustc_ast_ir/src/lib.rs` at rust-lang/rust 12433c307 (MIT or
//! Apache-2.0) that the syntax tree uses.

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Mutability {
    Not,
    Mut,
}

impl Mutability {
    pub fn prefix_str(self) -> &'static str {
        match self {
            Mutability::Mut => "mut ",
            Mutability::Not => "",
        }
    }

    pub fn ptr_str(self) -> &'static str {
        match self {
            Mutability::Not => "const",
            Mutability::Mut => "mut",
        }
    }

    pub fn is_mut(self) -> bool {
        matches!(self, Mutability::Mut)
    }

    pub fn is_not(self) -> bool {
        matches!(self, Mutability::Not)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Movability {
    Static,
    Movable,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Pinnedness {
    Not,
    Pinned,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IntTy {
    Isize,
    I8,
    I16,
    I32,
    I64,
    I128,
}

impl IntTy {
    pub fn name_str(&self) -> &'static str {
        match self {
            Self::Isize => "isize",
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
        }
    }

    pub(super) fn from_suffix(suffix: crate::span::Symbol) -> Option<Self> {
        [Self::Isize, Self::I8, Self::I16, Self::I32, Self::I64, Self::I128]
            .into_iter()
            .find(|ty| ty.name_str() == suffix.as_str())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum UintTy {
    Usize,
    U8,
    U16,
    U32,
    U64,
    U128,
}

impl UintTy {
    pub fn name_str(&self) -> &'static str {
        match self {
            Self::Usize => "usize",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::U128 => "u128",
        }
    }

    pub(super) fn from_suffix(suffix: crate::span::Symbol) -> Option<Self> {
        [Self::Usize, Self::U8, Self::U16, Self::U32, Self::U64, Self::U128]
            .into_iter()
            .find(|ty| ty.name_str() == suffix.as_str())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FloatTy {
    F16,
    F32,
    F64,
    F128,
}

impl FloatTy {
    pub fn name_str(&self) -> &'static str {
        match self {
            Self::F16 => "f16",
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::F128 => "f128",
        }
    }

    pub(super) fn from_suffix(suffix: crate::span::Symbol) -> Option<Self> {
        [Self::F16, Self::F32, Self::F64, Self::F128]
            .into_iter()
            .find(|ty| ty.name_str() == suffix.as_str())
    }
}
