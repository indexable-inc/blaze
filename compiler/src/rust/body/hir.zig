//! One body with names resolved, macros gone and sugar removed, in dense ids.
//! `lower` builds it from trees, `check` types it, `flow/` reads both.
//!
//! Sugar that is removed here: `for`, `while`, `?`, `.await`, `if let` chains
//! (kept as `let_` conditions), ranges, compound shorthand, `format_args!`,
//! struct shorthand, parentheses and attributes. An operator stays an operator:
//! only types say whether it is a method call.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const names = @import("../names/defs.zig");
const ty = @import("../types/ty.zig");
const LangItem = @import("../types/query.zig").LangItem;
const Def = ids.Def;

pub const Expr = enum(u32) { _ };
pub const Pat = enum(u32) { _ };
/// A binding, parameter or desugaring temporary.
pub const Local = enum(u32) { _ };
/// A type written in the body, or omitted (`_`).
pub const TyNode = enum(u32) { _ };
/// Target of `break` and `continue`: the loop or labelled block itself.
pub const Label = Expr;

pub fn Opt(comptime T: type) type {
    return enum(u32) {
        none = std.math.maxInt(u32),
        _,
        pub fn of(v: T) @This() {
            return @fromBackingInt(@backingInt(v));
        }
        pub fn unwrap(self: @This()) ?T {
            return if (self == .none) null else @fromBackingInt(@backingInt(self));
        }
    };
}

/// Ids in `Body.extra`.
pub fn Range(comptime T: type) type {
    return struct {
        start: u32 = 0,
        len: u32 = 0,
        pub const Item = T;
    };
}

pub const Origin = struct { place: names.Place, token: tree.Token };

pub const Lit = union(enum) {
    /// The suffix, when written, fixes the type.
    int: struct { value: u128, suffix: ?ty.Prim, width: ?@FieldType(names.Res, "arbitrary_int") = null, negated: bool = false },
    /// Decimal text; parsed once the width is known.
    float: struct { text: ids.Symbol, suffix: ?ty.Prim },
    bool: bool,
    char: u21,
    byte: u8,
    str: ids.Symbol,
    byte_str: ids.Symbol,
    c_str: ids.Symbol,
};

/// A path whose first part has a meaning; `rest` is resolved from types.
pub const Path = struct {
    base: union(enum) {
        res: names.Res,
        /// `<T>::..`, or `T::..` where T is a type or parameter.
        ty: TyNode,
        /// `<T as Trait<..>>::..`
        qualified: struct { self: TyNode, trait: Def },
        lang: LangItem,
        /// `.Name`: the type is the one expected at that place.
        expected,
    },
    /// Arguments per segment of the resolved part that takes any, and of `rest`.
    args: []const Args,
    rest: []const ids.Symbol,

    pub const Args = struct {
        segment: u32,
        // Resolution removes module prefixes, so the ordinal alone cannot
        // distinguish arguments on an owner from those on its member.
        on_owner: bool = false,
        explicit: []const Arg,
        inferred_lifetimes: bool,
    };
    pub const Arg = union(enum) { ty: TyNode, const_: Def, lifetime: names.Res, infer };
};

pub const Callee = union(enum) { method: struct { name: ids.Symbol, args: ?Path.Args } };

pub const Op = tree.Binary;

pub const Node = union(enum) {
    lit: Lit,
    path: *const Path,
    local: Local,
    unary: struct { op: tree.Unary, value: Expr },
    binary: struct { op: Op, lhs: Expr, rhs: Expr },
    assign: struct { lhs: Expr, rhs: Expr },
    assign_op: struct { op: Op, lhs: Expr, rhs: Expr },
    /// Left side of a destructuring assignment that is a pattern of places.
    assign_pat: struct { pat: Pat, rhs: Expr },
    borrow: struct { raw: bool, mutability: ty.Mutability, value: Expr },
    cast: struct { value: Expr, ty: TyNode },
    call: struct { callee: Expr, args: Range(Expr) },
    method: struct { receiver: Expr, name: ids.Symbol, args_generic: ?*const Path.Args, args: Range(Expr) },
    field: struct { value: Expr, name: ids.Symbol },
    index: struct { value: Expr, index: Expr },
    if_: struct { cond: Expr, then: Expr, else_: Opt(Expr) },
    /// Boolean; its bindings live in the rest of the condition and the `then`.
    let_: struct { pat: Pat, value: Expr },
    match: struct { value: Expr, arms: Range(Arm), source: MatchSource },
    loop: struct { body: Expr, source: LoopSource },
    block: struct { stmts: Range(Stmt), tail: Opt(Expr), is_unsafe: bool, grant: @import("../syntax/hazard.zig").Set = .all, labelled: bool, with: ?*const With = null },
    /// `const { .. }`; a body of its own.
    const_block: Def,
    break_: struct { label: Label, value: Opt(Expr) },
    continue_: Label,
    return_: Opt(Expr),
    become_: Expr,
    /// Only generated while polling a future held in a stable local.
    pin_mut: Expr,
    /// Mutable reference to the task context of the current resume.
    task_context,
    /// No operand in the pending arm of a lowered await.
    yield_: Opt(Expr),
    closure: *const Closure,
    tuple: Range(Expr),
    array: Range(Expr),
    repeat: struct { value: Expr, len: Def },
    struct_: struct { path: *const Path, fields: Range(FieldInit), base: Base },
    /// `offset_of!`
    offset_of: struct { ty: TyNode, fields: Range(ids.Symbol) },
    /// Unit of `format_args!` after flattening; see `Format`.
    format: *const Format,
    asm_: *const Asm,
    /// Keeps a temporary alive as if it were written in place (`super let`, `for` heads).
    use_temp: Expr,
    /// `inline for`, once for all members. `mono/expand.zig` removes it, `member` and
    /// the labels in its body from each instance before flow.
    inline_for: *const Unroll,
    /// `x.[f]`
    member: struct { value: Expr, member: Expr },
    /// The enum behind a `VariantOf`, as this variant. Made by unrolling.
    downcast: struct { value: Expr, variant: u32 },
    /// The only value of a type without bytes. Made by unrolling.
    zero_sized,
    /// Reported; has the error type.
    err,

    pub const Base = union(enum) { none, rest, value: Expr };
};

/// `value` is a `local` that only `check` can make part of `call`.
pub const Capability = struct { call: Expr, value: Expr, scope: u32 };

/// What a `with` block puts in scope for its tail; its bindings are the statements before.
pub const With = struct { witnesses: []const Def, values: []const Local };

pub const Unroll = struct {
    /// Counts the unrolled loops of the body.
    index: u32,
    pat: Pat,
    domain: Expr,
    body: Expr,
    /// Everything `pat` and `body` own lies between these two in each column.
    first: Mark,
    last: Mark,
    pub const Mark = struct { expr: u32, pat: u32, local: u32 };
    pub fn holds(x: *const Unroll, e: Expr) bool {
        return @backingInt(e) >= x.first.expr and @backingInt(e) < x.last.expr;
    }
};

pub const MatchSource = enum { match, for_, question, await_, assign };
pub const LoopSource = enum { loop, while_, for_ };

pub const Arm = struct { pat: Pat, guard: Opt(Expr), body: Expr };
pub const FieldInit = struct { name: ids.Symbol, value: Expr };

pub const Stmt = union(enum) {
    let: struct { pat: Pat, ty: Opt(TyNode), init: Opt(Expr), else_: Opt(Expr) },
    /// With `;`. A block-like expression without one must be `()`.
    expr: struct { value: Expr, semi: bool },
    item: Def,
};

pub const PatNode = union(enum) {
    wild,
    rest,
    never,
    bind: struct { local: Local, mode: tree.BindingFlags, sub: Opt(Pat) },
    /// A unit constructor or a constant. `value` is the same path as an expression, present
    /// where it can be a constant.
    path: struct { path: *const Path, value: Opt(Expr) },
    /// A literal or const block.
    value: Expr,
    range: struct { start: Opt(Expr), end: Opt(Expr), closed: bool },
    ref: struct { mutability: ty.Mutability, pat: Pat },
    deref: Pat,
    box: Pat,
    tuple: Range(Pat),
    slice: Range(Pat),
    tuple_struct: struct { path: *const Path, elems: Range(Pat) },
    struct_: struct { path: *const Path, fields: Range(FieldPat), rest: bool },
    or_: Range(Pat),
    guard: struct { pat: Pat, cond: Expr },
    err,
};
pub const FieldPat = struct { name: ids.Symbol, pat: Pat };

pub const Closure = struct {
    def: Def,
    params: []const struct { pat: Pat, ty: Opt(TyNode) },
    ret: Opt(TyNode),
    body: Expr,
    by_move: bool,
    is_const: bool = false,
    kind: enum { closure, async_closure, async_block, gen_block, async_gen_block, coroutine },
};

pub const Format = struct {
    /// Decoded text and placeholders in order.
    pieces: []const union(enum) { text: ids.Symbol, arg: struct { index: u32, constructor: ids.Symbol, options: Options } },
    args: []const Expr,
    pub const Count = union(enum) { none, literal: u32, arg: u32 };
    pub const Options = struct { fill: u21 = ' ', alignment: enum { none, left, right, center } = .none, plus: bool = false, minus: bool = false, alternate: bool = false, zero: bool = false, debug_hex: enum { none, lower, upper } = .none, width: Count = .none, precision: Count = .none };
};

pub const Asm = struct {
    template: []const union(enum) { text: ids.Symbol, operand: struct { index: u32, modifier: ?u8 } },
    operands: []const Operand,
    clobber_abis: []const ids.Symbol,
    options: packed struct(u16) { pure: bool = false, nomem: bool = false, readonly: bool = false, preserves_flags: bool = false, noreturn: bool = false, nostack: bool = false, att_syntax: bool = false, raw: bool = false, may_unwind: bool = false, _: u7 = 0 },
    pub const Reg = struct { name: ids.Symbol, explicit: bool };
    pub const Operand = union(enum) {
        in: struct { reg: Reg, value: Expr },
        out: struct { reg: Reg, late: bool, place: Opt(Expr) },
        in_out: struct { reg: Reg, late: bool, value: Expr, place: Opt(Expr) },
        const_: Def,
        sym: *const Path,
        label: Expr,
    };
};

/// What a local is, for diagnostics and debug information.
pub const LocalInfo = struct { name: ids.Symbol, origin: Origin, kind: enum { param, binding, self, temp } };

/// Closures are part of the body that contains them. Everything lives in one arena.
pub const Body = struct {
    owner: Def,
    exprs: []const Node,
    expr_origins: []const Origin,
    pats: []const PatNode,
    pat_origins: []const Origin,
    /// Trees of the types written in the body; `check` lowers them through `items/`.
    ty_nodes: []const Origin,
    locals: []const LocalInfo,
    arms: []const Arm,
    stmts: []const Stmt,
    field_inits: []const FieldInit,
    field_pats: []const FieldPat,
    /// Backing words of `Range(Expr)`, `Range(Pat)` and `Range(Symbol)`.
    extra: []const u32,
    params: []const Pat,
    value: Expr,
    /// What each call could take for a `using` parameter; by call, then from the innermost scope out.
    capabilities: []const Capability = &.{},
    /// How many `inline_for` there are.
    unrolled: u32 = 0,

    pub fn list(self: *const Body, r: anytype) []const @TypeOf(r).Item {
        return switch (@TypeOf(r).Item) {
            Arm => self.arms[r.start..][0..r.len],
            Stmt => self.stmts[r.start..][0..r.len],
            FieldInit => self.field_inits[r.start..][0..r.len],
            FieldPat => self.field_pats[r.start..][0..r.len],
            else => @ptrCast(self.extra[r.start..][0..r.len]),
        };
    }
};
