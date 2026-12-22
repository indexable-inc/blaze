const Origin = @import("../body/hir.zig").Origin;
pub const Fault = struct {
    code: enum(u16) {
        lifetime = 1,
        uninitialized = 381,
        moved = 382,
        immutable = 384,
        double_mut = 499,
        conflict = 502,
        borrowed_use = 503,
        borrowed_move = 505,
        borrowed_assign = 506,
        borrowed_content = 507,
        indexed_move = 508,
        escape = 515,
        readonly = 594,
        borrow_mut = 596,
        dangling = 597,
        // Rules of the blaze edition; rustc has no number for them.
        arithmetic_may_overflow = 60002,
        divisor_may_be_zero = 60003,
        index_may_be_outside = 60004,
    },
    origin: Origin,
};
