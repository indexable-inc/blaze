//! Language items for failed integer arithmetic checks.

/// A failed arithmetic check: which of the pinned core's `panic_const_*` lang fns it calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PanicConst {
    AddOverflow,
    SubOverflow,
    MulOverflow,
    DivOverflow,
    RemOverflow,
    NegOverflow,
    ShrOverflow,
    ShlOverflow,
    DivByZero,
    RemByZero,
}

impl PanicConst {
    /// Every check's entry point: a front end tables each one the program declares, as it
    /// tables `panic_bounds_check`.
    pub const ALL: [PanicConst; 10] = [
        PanicConst::AddOverflow,
        PanicConst::SubOverflow,
        PanicConst::MulOverflow,
        PanicConst::DivOverflow,
        PanicConst::RemOverflow,
        PanicConst::NegOverflow,
        PanicConst::ShrOverflow,
        PanicConst::ShlOverflow,
        PanicConst::DivByZero,
        PanicConst::RemByZero,
    ];

    /// Its `#[lang = ".."]` name (the pinned core's `panic_const!` list).
    pub const fn lang(self) -> &'static str {
        let &[name] = self.names();
        name
    }

    /// The names a library declares it under: the pinned core's one name.
    pub const fn declared_as(self) -> &'static [&'static str] {
        self.names()
    }

    const fn names(self) -> &'static [&'static str; 1] {
        match self {
            PanicConst::AddOverflow => &["panic_const_add_overflow"],
            PanicConst::SubOverflow => &["panic_const_sub_overflow"],
            PanicConst::MulOverflow => &["panic_const_mul_overflow"],
            PanicConst::DivOverflow => &["panic_const_div_overflow"],
            PanicConst::RemOverflow => &["panic_const_rem_overflow"],
            PanicConst::NegOverflow => &["panic_const_neg_overflow"],
            PanicConst::ShrOverflow => &["panic_const_shr_overflow"],
            PanicConst::ShlOverflow => &["panic_const_shl_overflow"],
            PanicConst::DivByZero => &["panic_const_div_by_zero"],
            PanicConst::RemByZero => &["panic_const_rem_by_zero"],
        }
    }
}
