const State = @import("../state.zig").State;
const Origin = @import("../body/hir.zig").Origin;
const Symbol = @import("../ids.zig").Symbol;
pub const Copy = struct { name: Symbol = .empty, origin: Origin, size: u64 };
pub const Provider = struct { name: Symbol, origin: Origin };
pub const Fault = struct {
    providers: []const Provider = &.{},
    moved_name: Symbol = .empty,
    second_provider: ?Origin = null,
    copy: ?Copy = null,
    code: Code,
    origin: Origin,
    /// The move or loan that made this access invalid.
    related: ?Origin = null,
    /// What the move at `related` took.
    moved_type: ?@import("../types/ty.zig").Ty = null,
    /// What was refused because its value moves and is not copied.
    of: ?@import("../types/ty.zig").Ty = null,
    binding: ?Origin = null,
    through: @import("../ids.zig").Symbol = .empty,
    look_param: bool = false,
    lengths: ?struct { left: u32, right: u32 } = null,
    /// The arithmetic whose result may not fit, or never fits.
    operation: ?Operation = null,
};

/// Integer arithmetic whose result can lie outside its type.
pub const Operation = enum {
    add,
    sub,
    mul,
    div,
    rem,
    shl,
    shr,
    neg,

    pub fn sign(o: Operation) []const u8 {
        return switch (o) {
            .add => "+",
            .sub, .neg => "-",
            .mul => "*",
            .div => "/",
            .rem => "%",
            .shl => "<<",
            .shr => ">>",
        };
    }

    /// The methods that say what happens when the result does not fit.
    pub fn explicit(o: Operation) []const u8 {
        return switch (o) {
            .add => "`checked_add`, `wrapping_add` or `saturating_add`",
            .sub => "`checked_sub`, `wrapping_sub` or `saturating_sub`",
            .mul => "`checked_mul`, `wrapping_mul` or `saturating_mul`",
            .div => "`checked_div`, `wrapping_div` or `saturating_div`",
            .rem => "`checked_rem` or `wrapping_rem`",
            .shl => "`checked_shl` or `wrapping_shl`",
            .shr => "`checked_shr` or `wrapping_shr`",
            .neg => "`checked_neg`, `wrapping_neg` or `saturating_neg`",
        };
    }

    /// Whether a wider type leaves room for every result.
    pub fn widens(o: Operation) bool {
        return switch (o) {
            .add, .sub, .mul, .div, .neg => true,
            .rem, .shl, .shr => false,
        };
    }
};

pub const Code = enum(u16) {
    lifetime = 1,
    /// What a coroutine holds while it is suspended lacks an auto trait.
    bound = 277,
    /// Two types that differ in what a binder within them ties together.
    mismatched = 308,
    uninitialized = 381,
    moved = 382,
    /// A destructor that evaluation cannot run.
    constant_drop = 493,
    /// A constant or static keeps a borrow of a temporary that can change through it.
    kept_cell = 492,
    kept_mut = 764,
    immutable = 384,
    double_mut = 499,
    conflict = 502,
    /// The second borrow, the first, or both are a closure's exclusive one through a reference.
    capture_after = 500,
    before_capture = 501,
    captured_twice = 524,
    borrowed_use = 503,
    borrowed_move = 505,
    borrowed_assign = 506,
    borrowed_content = 507,
    indexed_move = 508,
    destructor_move = 509,
    tested = 510,
    /// What a closure captured by reference ends before the closure does.
    captured_escape = 373,
    escape = 515,
    /// What the end of a value ends has no end.
    unending = 320,
    readonly = 594,
    borrow_mut = 596,
    dangling = 597,
    /// A coroutine that can be moved borrows from itself while it is suspended.
    suspended_borrow = 626,
    temporary = 716,
    /// The destructor of what holds the place could still use it.
    destroyed = 713,
    thread_borrow = 712,
    /// The two types of a `transmute`.
    sizes_differ = 512,
    /// A reference to a field of a packed type.
    unaligned = 793,
    /// A coroutine that holds itself.
    endless = 733,
    // Rules of the blaze edition; rustc has no number for them.
    /// The function promised not to panic.
    arithmetic_may_overflow = 60002,
    divisor_may_be_zero = 60003,
    index_may_be_outside = 60004,
    arithmetic_always_overflows = 60017,
    head_temporary = 60018,
    /// No proof that a lifetime is long enough. The body may be right.
    unproved_lifetime = 60022,
    length_mismatch = 60023,
    /// No proof that a loan has ended. The body may be right.
    unproved_loan = 60024,
    // Obligations of the language's own marks. Not rustc codes.
    linear_drop = 9001,
    linear_overwrite = 9002,
    linear_lost = 9003,
    linear_suspend = 9004,
    unhandled = 9005,
    /// More than one binding could end the value.
    linear_context = 9006,
    code_once = 9007,
    code_effect = 9008,
    wrong_provider = 9009,
    provider_gone = 9010,
    /// Some fields moved out, and the others have no end of their own.
    linear_divided = 9011,

    /// Flow reports what it does not support as an error, and as a fault only where it knows the place.
    pub fn state(c: Code) State {
        return switch (c) {
            .unproved_lifetime, .unproved_loan => .gap,
            else => .wrong,
        };
    }
};
