//! Defines a bunch of data-less enums for unary and binary operators.
//!
//! Types here don't know about AST, this allows re-using them for both AST and
//! HIR.
use core::fmt;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RangeOp {
    /// `..`
    Exclusive,
    /// `..=`
    Inclusive,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    /// `*`
    Deref,
    /// `!`
    Not,
    /// `-`
    Neg,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    LogicOp(LogicOp),
    ArithOp(ArithOp),
    CmpOp(CmpOp),
    Assignment { op: Option<ArithOp> },
    /// Kotlin Elvis null-coalescing operator `?:`.
    Coalesce,
    /// Function pipe operator `|>`.
    Pipe,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum LogicOp {
    And,
    Or,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq { negated: bool },
    Ord { ordering: Ordering, strict: bool },
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ordering {
    Less,
    Greater,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ArithOp {
    Add,
    Mul,
    Sub,
    Div,
    Rem,
    Shl,
    Shr,
    BitXor,
    BitOr,
    BitAnd,
}

impl ArithOp {
    /// Every operator in persisted code order, shared by arithmetic and compound assignments.
    pub const ALL: [ArithOp; 10] = [
        Self::Add, Self::Mul, Self::Sub, Self::Div, Self::Rem,
        Self::Shl, Self::Shr, Self::BitXor, Self::BitOr, Self::BitAnd,
    ];

    /// Its place in [`ArithOp::ALL`], independent of the enum layout.
    pub const fn code(self) -> u32 {
        match self {
            Self::Add => 0,
            Self::Mul => 1,
            Self::Sub => 2,
            Self::Div => 3,
            Self::Rem => 4,
            Self::Shl => 5,
            Self::Shr => 6,
            Self::BitXor => 7,
            Self::BitOr => 8,
            Self::BitAnd => 9,
        }
    }

    const fn decode(code: u32) -> Option<Self> {
        let Some((_, tail)) = Self::ALL.split_at_checked(blaze_own::blaze_int::idx(code)) else {
            return None;
        };
        tail.first().copied()
    }
}

impl BinaryOp {
    /// How many [`BinaryOp::code`]s there are.
    pub const CODES: u32 = 31;

    /// `&&` and `||` at 0 and 1, the ten arithmetic operators from 2 in [`ArithOp::ALL`]'s
    /// order, `==` and `!=` at 12, `<=`, `<`, `>=`, `>` from 14, `=` at 18, the compound
    /// assignments from 19, `?:` at 29, and `|>` at 30: persisted codes, which never change.
    pub const fn code(self) -> u32 {
        match self {
            BinaryOp::LogicOp(LogicOp::And) => 0,
            BinaryOp::LogicOp(LogicOp::Or) => 1,
            BinaryOp::ArithOp(op) => 2 + op.code(),
            BinaryOp::CmpOp(CmpOp::Eq { negated }) => if negated { 13 } else { 12 },
            BinaryOp::CmpOp(CmpOp::Ord { ordering, strict }) => {
                let base = match ordering {
                    Ordering::Less => 14,
                    Ordering::Greater => 16,
                };
                if strict { base + 1 } else { base }
            }
            BinaryOp::Assignment { op: None } => 18,
            BinaryOp::Assignment { op: Some(op) } => 19 + op.code(),
            BinaryOp::Coalesce => 29,
            BinaryOp::Pipe => 30,
        }
    }

    /// The operator [`BinaryOp::code`] gave `code`.
    pub const fn from_code(code: u32) -> Option<BinaryOp> {
        Some(match code {
            0 => BinaryOp::LogicOp(LogicOp::And),
            1 => BinaryOp::LogicOp(LogicOp::Or),
            2..12 => {
                let Some(op) = ArithOp::decode(code - 2) else { return None };
                BinaryOp::ArithOp(op)
            }
            12 | 13 => BinaryOp::CmpOp(CmpOp::Eq { negated: code == 13 }),
            14..18 => BinaryOp::CmpOp(CmpOp::Ord {
                ordering: if code >= 16 { Ordering::Greater } else { Ordering::Less },
                strict: code % 2 == 1,
            }),
            18 => BinaryOp::Assignment { op: None },
            19..29 => {
                let Some(op) = ArithOp::decode(code - 19) else { return None };
                BinaryOp::Assignment { op: Some(op) }
            }
            29 => BinaryOp::Coalesce,
            30 => BinaryOp::Pipe,
            _ => return None,
        })
    }
}

impl fmt::Display for LogicOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let res = match self {
            LogicOp::And => "&&",
            LogicOp::Or => "||",
        };
        f.write_str(res)
    }
}

impl fmt::Display for ArithOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let res = match self {
            ArithOp::Add => "+",
            ArithOp::Mul => "*",
            ArithOp::Sub => "-",
            ArithOp::Div => "/",
            ArithOp::Rem => "%",
            ArithOp::Shl => "<<",
            ArithOp::Shr => ">>",
            ArithOp::BitXor => "^",
            ArithOp::BitOr => "|",
            ArithOp::BitAnd => "&",
        };
        f.write_str(res)
    }
}

impl fmt::Display for CmpOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let res = match self {
            CmpOp::Eq { negated: false } => "==",
            CmpOp::Eq { negated: true } => "!=",
            CmpOp::Ord { ordering: Ordering::Less, strict: false } => "<=",
            CmpOp::Ord { ordering: Ordering::Less, strict: true } => "<",
            CmpOp::Ord { ordering: Ordering::Greater, strict: false } => ">=",
            CmpOp::Ord { ordering: Ordering::Greater, strict: true } => ">",
        };
        f.write_str(res)
    }
}

impl fmt::Display for BinaryOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BinaryOp::LogicOp(op) => fmt::Display::fmt(op, f),
            BinaryOp::ArithOp(op) => fmt::Display::fmt(op, f),
            BinaryOp::CmpOp(op) => fmt::Display::fmt(op, f),
            BinaryOp::Assignment { op } => {
                if let Some(op) = op {
                    fmt::Display::fmt(op, f)?;
                }
                f.write_str("=")?;
                Ok(())
            }
            BinaryOp::Coalesce => f.write_str("?:"),
            BinaryOp::Pipe => f.write_str("|>"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ArithOp, BinaryOp, CmpOp, LogicOp, Ordering};

    /// hir-ty's `binary_code`, as it was.
    fn infer_code(op: BinaryOp) -> u32 {
        let arith = |op: ArithOp| {
            let Some(index) = ArithOp::ALL.iter().position(|it| *it == op) else {
                panic!("missing {op:?} in ArithOp::ALL");
            };
            let Ok(code) = u32::try_from(index) else {
                panic!("operator index {index} exceeds u32");
            };
            code
        };
        match op {
            BinaryOp::LogicOp(LogicOp::And) => 0,
            BinaryOp::LogicOp(LogicOp::Or) => 1,
            BinaryOp::ArithOp(op) => 2 + arith(op),
            BinaryOp::CmpOp(CmpOp::Eq { negated }) => 12 + u32::from(negated),
            BinaryOp::CmpOp(CmpOp::Ord { ordering, strict }) => {
                14 + 2 * u32::from(ordering == Ordering::Greater) + u32::from(strict)
            }
            BinaryOp::Assignment { op: None } => 18,
            BinaryOp::Assignment { op: Some(op) } => 19 + arith(op),
            BinaryOp::Coalesce => 29,
            BinaryOp::Pipe => 30,
        }
    }

    /// hir-def's `binary_op_word`, as it was.
    fn column_word(op: Option<BinaryOp>) -> u32 {
        match op {
            None => 0,
            Some(BinaryOp::LogicOp(LogicOp::And)) => 1,
            Some(BinaryOp::LogicOp(LogicOp::Or)) => 2,
            Some(BinaryOp::ArithOp(op)) => 3 + op.code(),
            Some(BinaryOp::CmpOp(CmpOp::Eq { negated })) => 13 + u32::from(negated),
            Some(BinaryOp::CmpOp(CmpOp::Ord { ordering, strict })) => {
                15 + 2 * u32::from(ordering == Ordering::Greater) + u32::from(strict)
            }
            Some(BinaryOp::Assignment { op: None }) => 19,
            Some(BinaryOp::Assignment { op: Some(op) }) => 20 + op.code(),
            Some(BinaryOp::Coalesce) => 30,
            Some(BinaryOp::Pipe) => 31,
        }
    }

    #[test]
    fn codes_are_the_ones_persisted() {
        for code in 0..BinaryOp::CODES {
            let Some(op) = BinaryOp::from_code(code) else {
                panic!("missing operator for code {code}");
            };
            assert_eq!(op.code(), code);
            assert_eq!(infer_code(op), code, "hir-ty's code of {op:?}");
            assert_eq!(column_word(Some(op)), code + 1, "hir-def's word of {op:?}");
        }
        assert_eq!(BinaryOp::from_code(BinaryOp::CODES), None);
        for (code, op) in ArithOp::ALL.into_iter().enumerate() {
            assert_eq!(blaze_own::blaze_int::idx(op.code()), code);
        }
    }
}
