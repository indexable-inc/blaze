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

// Keep parsing and printing of numeric suffixes inverse by construction.
macro_rules! numeric_type {
    ($ty:ident { $($variant:ident => $suffix:ident),+ }) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        pub enum $ty {
            $($variant),+
        }

        impl $ty {
            pub fn name_str(&self) -> &'static str {
                match self {
                    $(Self::$variant => stringify!($suffix)),+
                }
            }

            pub(super) fn from_suffix(suffix: crate::span::Symbol) -> Option<Self> {
                match suffix {
                    $(crate::span::sym::$suffix => Some(Self::$variant),)+
                    _ => None,
                }
            }
        }
    };
}

numeric_type!(IntTy { Isize => isize, I8 => i8, I16 => i16, I32 => i32, I64 => i64, I128 => i128 });
numeric_type!(UintTy { Usize => usize, U8 => u8, U16 => u16, U32 => u32, U64 => u64, U128 => u128 });
numeric_type!(FloatTy { F16 => f16, F32 => f32, F64 => f64, F128 => f128 });
