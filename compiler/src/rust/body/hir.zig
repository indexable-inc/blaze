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

pub const Expr = ids.Expr;
pub const Pat = ids.Pat;
pub const Opt = ids.Opt;
const math = std.math;
/// A binding, parameter or desugaring temporary.
pub const Local = enum(u32) { _ };
/// A type written in the body, or omitted (`_`).
pub const TyNode = enum(u32) { _ };
/// Target of `break` and `continue`: the loop or labelled block itself.
pub const Label = Expr;

/// Ids in `Body.extra`.
pub fn Range(comptime T: type) type {
    return struct {
        start: u32 = 0,
        len: u32 = 0,
        labels: ids.Symbol = .empty,
        pub const Item = T;
    };
}

pub const Origin = names.Origin;
pub const Format = @import("../names/format.zig").Lowered;
pub const Asm = @import("../names/builtin/asm.zig").Asm(Path);
pub const Unroll = @import("../types/members.zig").Unroll;

pub fn reflection(n: Node) ?*const Path {
    if (n != .path or n.path.base != .lang) return null;
    const item = n.path.base.lang;
    return if (item == .blaze_fields or item == .blaze_variants) n.path else null;
}

pub const Metadata = enum {
    index,
    name,
    tag,
    value,
    payload,
    lower,
    snake,
    kebab,
    screaming,
    offset,
    size,
    @"align",
    ty_name,
    type_tag,
};

pub const Lit = union(enum) {
    /// The suffix, when written, fixes the type.
    int: struct {
        value: u128,
        suffix: ?ty.Prim,
        width: ?@FieldType(names.Res, "arbitrary_int") = null,
        negated: bool = false,
        /// The lint level set by the attributes around it inside the body.
        wraps: ?@import("../package/model.zig").Overflowing = null,
    },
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
    /// A parameter default uses the generic arguments of the enclosing call.
    parameter_default: bool = false,
    base: union(enum) {
        res: names.Res,
        /// `<T>::..`, or `T::..` where T is a type or parameter.
        ty: TyNode,
        /// `<T as Trait<..>>::..`
        qualified: struct { self: TyNode, trait: Def, args: ?*const Args = null },
        lang: LangItem,
        /// `.Name`: the type is the one expected at that place.
        expected,
    },
    /// Arguments of the last segment and of the one before it. Those of a `qualified` trait are in `base`.
    args: []const Args,
    rest: []const ids.Symbol,

    pub const Args = struct {
        segment: u32,
        // Resolution removes module prefixes, so the ordinal alone cannot
        // distinguish arguments on an owner from those on its member.
        on_owner: bool = false,
        explicit: []const Arg,
        inferred_lifetimes: bool,
        /// Types that are not given are inferred when none is. In `<T as Tr<..>>` they have their defaults.
        infers: bool = true,
    };
    pub const Arg = union(enum) { ty: TyNode, const_: Def, lifetime: names.Place, infer };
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
    let_: struct { pat: Pat, value: Expr, look: Look = .moves },
    match: struct { value: Expr, arms: Range(Arm), source: MatchSource, look: Look = .moves },
    loop: struct { body: Expr, source: LoopSource },
    block: struct {
        record_update: bool = false,
        stmts: Range(Stmt),
        tail: Opt(Expr),
        is_unsafe: bool,
        grant: @import("../syntax/hazard.zig").Set = .all,
        labelled: bool,
        with: bool = false,
        /// The compiler binds patterns here. The tail is the entire written body.
        parameter_scope: bool = false,
    },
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
    /// Of an `await` whose future is pending: the next resume continues here, and it brings no value.
    suspend_,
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

/// How a pattern takes the place it is matched with: apart, or by a shared or unique reference to each part that it
/// names.
pub const Look = enum { moves, looks, changes };

/// What the 2027 edition writes without a `&` where a call or a loop takes it. `move e` is not among them: it is `e`.
/// `argument`: borrowed for a `&T`, refused for a `&mut T`, and refused for a `T` that is a named place and not `Copy`.
/// `iterated`: what a `for` takes, borrowed unless it is a reference already.
/// `changed`: `mut e`, borrowed to change it, or lent again if it is a `&mut T` already.
pub const Pass = struct {
    expr: Expr,
    kind: enum { argument, iterated, changed },

    pub fn order(e: Expr, x: Pass) math.Order {
        return math.order(@backingInt(e), @backingInt(x.expr));
    }
};

pub const MatchSource = enum { match, for_, question, await_, assign };
pub const LoopSource = enum { loop, while_, for_ };

pub const Arm = struct { pat: Pat, guard: Opt(Expr), body: Expr };
pub const FieldInit = struct { name: ids.Symbol, value: Expr };

pub const Stmt = union(enum) {
    /// `assigned` for `(a, b) = ..`, whose pattern looks through no reference.
    let: struct {
        pat: Pat,
        ty: Opt(TyNode),
        init: Opt(Expr),
        else_: Opt(Expr),
        assigned: bool = false,
        look: Look = .moves,
        short_head: bool = false,
        limit: Opt(Expr) = .none,
    },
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
    /// A literal, negated or not.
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
    params: []const Param,
    ret: Opt(TyNode),
    body: Expr,
    by_move: bool,
    is_const: bool = false,
    /// Of an async closure: the name of the future that `call_once` returns when that of `call` borrows.
    moved: ?Def = null,
    kind: enum { closure, async_closure, async_block, gen_block, async_gen_block, coroutine },
};

/// What a local is, for diagnostics and debug information.
///
/// `through`: the local holds a reference, and its name stands for what that points to. `lower` writes each use as the
/// `deref` of the local, so nothing after it has to know.
pub const LocalInfo = struct {
    name: ids.Symbol,
    origin: Origin,
    kind: enum { param, binding, self, temp },
    through: bool = false,
};

/// The low bits of an integer literal, or of one behind a minus, as it is written. Its type says how many count.
pub fn integerBits(exprs: []const Node, e: Expr) ?u128 {
    const n = exprs[@backingInt(e)];
    if (n == .unary and n.unary.op == .neg) {
        const x = exprs[@backingInt(n.unary.value)];
        return if (x == .lit and x.lit == .int) 0 -% x.lit.int.value else null;
    }
    return if (n == .lit and n.lit == .int) n.lit.int.value else null;
}

/// Closures are part of the body that contains them. Everything lives in one arena.
pub const Body = struct {
    pub const InputBound = struct { pat: Pat, limit: Expr };
    /// `before(value)` in the condition `clause`: the value on entry, which `local` keeps.
    pub const Before = struct { value: Expr, local: Local, clause: u32 };
    /// `success`: an `ensures` that speaks of the value of a function that can fail. Its closure is a `match` whose
    /// first arm has the condition. `text`: the condition as it is written, for the program that stops at it.
    pub const Contract = struct {
        condition: Expr,
        origin: Origin,
        ensures: bool,
        native: bool,
        law: bool = false,
        success: bool = false,
        text: ids.Symbol = .empty,
    };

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
    /// Backing words of `Range(Expr)` and `Range(Pat)`.
    extra: []const u32,
    /// Of `Range(Symbol)`.
    fields: []const ids.Symbol = &.{},
    params: []const Pat,
    /// Independent roots. Flow checks native clauses around value.
    contracts: []const Contract = &.{},
    befores: []const Before = &.{},
    input_bounds: []const InputBound = &.{},
    output_limit: Opt(Expr) = .none,
    value: Expr,
    /// What each call could take for a `using` parameter; by call, then from the innermost scope out.
    capabilities: []const Capability = &.{},
    /// By expression.
    passes: []const Pass = &.{},
    /// How many `inline_for` there are.
    unrolled: u32 = 0,
    /// Of the owner's own tokens.
    edition: ids.Edition = .rust2024,
    /// Places of another edition: a macro keeps the one of the crate that wrote it. Sorted.
    foreign: []const Foreign = &.{},

    pub const Foreign = struct {
        place: names.Place,
        edition: ids.Edition,

        pub fn order(place: names.Place, x: Foreign) math.Order {
            const buffer = math.order(@backingInt(place.buffer), @backingInt(x.place.buffer));
            return if (buffer != .eq) buffer else math.order(@backingInt(place.node), @backingInt(x.place.node));
        }

        pub fn before(_: void, x: Foreign, y: Foreign) bool {
            return order(x.place, y) == .lt;
        }
    };

    /// Whether an exit with `e` gives the value of a function that returns `T ! E`. Every other exit is an error: `fail`
    /// or `?`.
    pub fn succeeds(self: *const Body, e: Opt(Expr)) bool {
        const node = self.exprs[@backingInt(e.unwrap() orelse return false)];
        return node == .call and wraps(self.exprs, node.call.callee);
    }

    pub fn hasContracts(self: *const Body) bool {
        return self.contracts.len != 0 or self.input_bounds.len != 0 or self.output_limit != .none;
    }

    /// The pattern after `@`, except the `..` that binds the rest of a slice.
    pub fn nested(self: *const Body, p: Pat) ?Pat {
        const sub = self.pats[@backingInt(p)].bind.sub.unwrap() orelse return null;
        return if (self.pats[@backingInt(sub)] == .rest) null else sub;
    }

    /// Every pattern directly inside `p`. The alternatives of `|` bind the same names.
    pub fn part(self: *const Body, p: Pat, i: usize) ?Pat {
        const parts = switch (self.pats[@backingInt(p)]) {
            .tuple, .slice, .or_ => |r| self.list(r),
            .tuple_struct => |x| self.list(x.elems),
            .struct_ => |x| {
                const fields = self.list(x.fields);
                return if (i < fields.len) fields[i].pat else null;
            },
            .bind => return if (i == 0) self.nested(p) else null,
            .ref => |r| return if (i == 0) r.pat else null,
            .guard => |x| return if (i == 0) x.pat else null,
            .deref, .box => |x| return if (i == 0) x else null,
            .wild, .rest, .never, .value, .range, .path, .err => return null,
        };
        return if (i < parts.len) parts[i] else null;
    }

    /// Only an `is` test gives its wildcard the origin of the match itself.
    pub fn isPatternTest(self: *const Body, e: Expr) bool {
        const node = self.exprs[@backingInt(e)];
        if (node != .match or node.match.source != .match or node.match.arms.len != 2) return false;
        const p = self.list(node.match.arms)[1].pat;
        return self.pats[@backingInt(p)] == .wild and
            std.meta.eql(self.pat_origins[@backingInt(p)].place, self.expr_origins[@backingInt(e)].place);
    }

    pub fn passed(self: *const Body, e: Expr) ?@FieldType(Pass, "kind") {
        const i = std.sort.binarySearch(Pass, self.passes, e, Pass.order) orelse return null;
        return self.passes[i].kind;
    }

    pub fn editionAt(self: *const Body, origin: Origin) ids.Edition {
        const i = std.sort.binarySearch(Foreign, self.foreign, origin.place, Foreign.order) orelse return self.edition;
        return self.foreign[i].edition;
    }

    /// Until edition 2024 what an `if let` made lives through its `else`, and what a block's tail made
    /// outlives the block's locals.
    pub fn longTemporaries(self: *const Body, origin: Origin) bool {
        return switch (self.editionAt(origin)) {
            .rust2015, .rust2018, .rust2021 => true,
            .rust2024, .blaze, .blaze2027 => false,
        };
    }

    pub fn list(self: *const Body, r: anytype) []const @TypeOf(r).Item {
        return switch (@TypeOf(r).Item) {
            Arm => self.arms[r.start..][0..r.len],
            Stmt => self.stmts[r.start..][0..r.len],
            FieldInit => self.field_inits[r.start..][0..r.len],
            FieldPat => self.field_pats[r.start..][0..r.len],
            ids.Symbol => self.fields[r.start..][0..r.len],
            else => @ptrCast(self.extra[r.start..][0..r.len]),
        };
    }
};
pub const Param = struct { pat: Pat, ty: Opt(TyNode) };

/// Whether `callee` is the variant that lowering puts around an exit of a function that returns `T ! E`. Nothing that a
/// program writes has a language item for its path.
pub fn wraps(exprs: []const Node, callee: Expr) bool {
    const node = exprs[@backingInt(callee)];
    return node == .path and node.path.base == .lang and node.path.base.lang == .Ok;
}
