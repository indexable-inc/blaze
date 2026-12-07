//! Emit constraints into BorrowAir at the latest statement or at a specific statement.
//! An outlives-static constraint is a subset into the body's `'static` origin.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_air::borrow::{BorrowAirBuilder, Origin, Stmt};

use crate::relate::{Constraints, Kind};

/// [`Constraints`] into a [`BorrowAirBuilder`].
pub struct AirConstraints<'b, A: Allocator + Copy> {
    builder: &'b mut BorrowAirBuilder<A>,
    stmt: Option<Stmt>,
    static_: Origin,
}

impl<'b, A: Allocator + Copy> AirConstraints<'b, A> {
    /// Emit at the last pushed statement.
    pub fn new(builder: &'b mut BorrowAirBuilder<A>, static_: Origin) -> Self {
        Self { builder, stmt: None, static_ }
    }

    /// Emit at the given statement.
    pub fn at(builder: &'b mut BorrowAirBuilder<A>, stmt: Stmt, static_: Origin) -> Self {
        Self { builder, stmt: Some(stmt), static_ }
    }
}

impl<A: Allocator + Copy> Constraints for AirConstraints<'_, A> {
    fn subset(&mut self, a: Origin, b: Origin) {
        match self.stmt {
            Some(stmt) => self.builder.subset_at(stmt, a, b),
            None => self.builder.subset(a, b),
        }
    }

    fn outlives_static(&mut self, a: Origin) {
        self.subset(a, self.static_);
    }

    fn fresh(&mut self, kind: Kind) -> Origin {
        self.builder.origin(kind == Kind::Placeholder)
    }
}
