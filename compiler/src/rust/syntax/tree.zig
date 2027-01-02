//! Full-fidelity syntax. A node is a tag, its first token and a typed payload.
//! `Tree.get(node)` returns the payload as a `Node` union, so users switch over
//! named fields and the compiler checks they handle every kind.
const std = @import("std");
const tokens = @import("tokens.zig");
const A = std.mem.Allocator;
const Near = @import("../../store/near.zig").Near;
const Sparse = @import("../../store/sparse.zig").Sparse;
const Hazards = @import("hazard.zig").Set;
const ArrayList = std.ArrayList;
const meta = std.meta;

pub const Index = enum(u32) {
    /// Node 0 is the root, which nothing refers to. An absent child is 0.
    none = 0,
    _,

    pub fn unwrap(self: Index) ?Index {
        return if (self == .none) null else self;
    }
};

/// Token index. Token 0 is a legal token, so optional tokens use `OptToken`.
pub const Token = enum(u32) { _ };
pub const OptToken = enum(u32) {
    none = std.math.maxInt(u32),
    _,

    pub fn unwrap(self: OptToken) ?Token {
        return if (self == .none) null else @fromBackingInt(@backingInt(self));
    }
};

/// Children in `extra`: nodes unless the field says otherwise.
pub const List = struct { start: u32 = 0, len: u32 = 0 };

/// Tokens from `start` up to `end`.
pub const Range = struct { start: Token, end: Token };

pub const Mutability = enum(u32) { not, mut };
/// What a parameter of the 2027 edition does with its argument, and what a call says it does. `rust` is a parameter of
/// any other edition, of a closure, of a function type or of a foreign ABI: the type says it all.
pub const Mode = enum(u32) { rust, look, change, keep };
pub const RawBorrow = enum(u32) { not, raw_const, raw_mut };

pub const FnFlags = packed struct(u32) {
    is_const: bool = false,
    is_async: bool = false,
    is_gen: bool = false,
    is_unsafe: bool = false,
    is_safe: bool = false,
    is_extern: bool = false,
    is_default: bool = false,
    variadic: bool = false,
    is_final: bool = false,
    /// `unsafe(ptr) fn`: the body is not one big unsafe block.
    names_hazard: bool = false,
    pure: bool = false,
    callback_limit: bool = false,
    code_params: bool = false,
    /// `yields T` stands where `-> T` would. It says what `is_gen` says, in the words of the blaze editions.
    yields: bool = false,
    /// A module test. Only the harness can name this body.
    runner: bool = false,
    _: u17 = 0,

    /// Whether a call only makes a value that runs the body later: a future, or a walk.
    pub fn suspends(f: FnFlags) bool {
        return f.is_async or f.is_gen;
    }
};
pub const ItemFlags = packed struct(u32) {
    is_unsafe: bool = false,
    is_auto: bool = false,
    is_const: bool = false,
    is_default: bool = false,
    is_negative: bool = false,
    is_mut: bool = false,
    is_safe: bool = false,
    _: u25 = 0,
};
pub const BoundFlags = packed struct(u32) {
    maybe: bool = false, // ?Trait
    is_const: bool = false, // const Trait
    maybe_const: bool = false, // [const] Trait or ~const Trait
    is_async: bool = false,
    negative: bool = false, // !Trait
    callback: bool = false,
    once: bool = false,
    _: u25 = 0,
};
pub const BindingFlags = packed struct(u32) {
    by_ref: bool = false,
    is_mut: bool = false,
    ref_mut: bool = false,
    _: u29 = 0,
};
pub const BlockKind = enum(u32) {
    plain,
    unsafe_,
    const_,
    async_,
    async_move,
    gen,
    gen_move,
    async_gen,
    async_gen_move,
    try_,
};
pub const ClosureFlags = packed struct(u32) {
    is_move: bool = false,
    is_async: bool = false,
    is_gen: bool = false,
    is_const: bool = false,
    is_static: bool = false,
    row: bool = false,
    result: bool = false,
    _: u25 = 0,
};
pub const UseKind = enum(u32) { simple, glob, nested };
pub const VisKind = enum(u32) { public, crate, self, super, in_path };
pub const Seal = enum(u32) { no, yes };
/// `dotted` is `...`, which only patterns have.
pub const RangeKind = enum(u32) { half_open, closed, dotted };
pub const Unary = enum(u32) { neg, not, deref };
pub const Binary = enum(u32) {
    add,
    sub,
    mul,
    div,
    rem,
    bit_and,
    bit_or,
    bit_xor,
    shl,
    shr,
    eq,
    ne,
    lt,
    le,
    gt,
    ge,
    and_,
    or_,
};

/// Attributes, visibility and name live in the item's payload, never in a side table.
/// `attrs` lists `attr` nodes, inner ones last. Doc comments are `attr` nodes too.
pub const Node = union(enum(u8)) {
    root: struct { attrs: List, items: List },

    /// `#[path args]`. `path` is a `path`. `args` holds the tokens after the path:
    /// `(..)`, `[..]`, `{..}` or `= expr`. Empty when there are none.
    attr: struct { path: Index, args: Range, inner: enum(u32) { outer, inner }, is_unsafe: enum(u32) { no, yes } },
    /// The comment's text token.
    doc: struct { inner: enum(u32) { outer, inner } },
    visibility: struct { kind: VisKind, path: Index },
    /// `never a, b` and `may a, b` after a signature. They end the function's `attrs`, where `#[blaze::limit(..)]` and
    /// `#[blaze::may(..)]` say the same. `words` has the effects and the commas between them.
    clause: struct { kind: enum(u32) { never, may }, words: Range },
    /// `requires e` and `ensures e`, in `attrs` too. The value of `ensures` is a closure over `result`.
    /// `end` is the token behind it.
    condition: struct { kind: enum(u32) { requires, ensures }, value: Index, end: Token },

    // Items. `vis` is none when nothing was written.
    item_use: struct { attrs: List, vis: Index, tree: Index },
    item_mod: struct {
        attrs: List,
        vis: Index,
        name: Token,
        flags: ItemFlags,
        inline_: enum(u32) { file, inline_ },
        items: List,
    },
    item_extern_crate: struct { attrs: List, vis: Index, name: Token, rename: OptToken },
    /// Members are `item_fn`, `item_static`, `item_type` or `item_macro_call`.
    item_foreign_mod: struct { attrs: List, vis: Index, flags: ItemFlags, abi: OptToken, items: List },
    /// `body` is a `block`, a `lazy_body`, or none for a declaration.
    item_fn: struct {
        attrs: List,
        vis: Index,
        name: Token,
        flags: FnFlags,
        abi: OptToken,
        generics: Index,
        params: List,
        ret: Index,
        hazards: Hazards = .{},
        effects: Range = .{ .start = @fromBackingInt(0), .end = @fromBackingInt(0) },
        using: OptToken = .none,
        from: List = .{},
        body: Index,
    },
    item_struct: struct { attrs: List, vis: Index, name: Token, generics: Index, data: Index, sealed: Seal = .no },
    item_union: struct { attrs: List, vis: Index, name: Token, generics: Index, data: Index, sealed: Seal = .no },
    item_enum: struct { attrs: List, vis: Index, name: Token, generics: Index, variants: List },
    item_trait: struct {
        impl_vis: Index = .none,
        attrs: List,
        vis: Index,
        name: Token,
        flags: ItemFlags,
        generics: Index,
        bounds: List,
        items: List,
    },
    item_trait_alias: struct { attrs: List, vis: Index, name: Token, generics: Index, bounds: List },
    item_impl: struct {
        attrs: List,
        vis: Index,
        flags: ItemFlags,
        generics: Index,
        trait: Index,
        self: Index,
        items: List,
    },
    /// Also associated types: `bounds` and an absent `ty` occur there.
    item_type: struct {
        attrs: List,
        vis: Index,
        name: Token,
        flags: ItemFlags,
        generics: Index,
        bounds: List,
        ty: Index,
    },
    /// Also associated constants. The name may be `_`.
    item_const: struct {
        attrs: List,
        vis: Index,
        name: Token,
        flags: ItemFlags,
        generics: Index,
        ty: Index,
        value: Index,
    },
    item_static: struct { attrs: List, vis: Index, name: Token, flags: ItemFlags, ty: Index, value: Index },
    /// `macro_rules! name {..}`. `body` is inside the delimiters.
    item_macro_rules: struct { attrs: List, name: Token, body: Range },
    /// `macro name {..}` or `macro name(..) {..}`. `body` starts at the first delimiter.
    item_macro: struct { attrs: List, vis: Index, name: Token, body: Range },
    /// `path!{..}`. `args` is inside the delimiters; `open` is the opener.
    item_macro_call: struct { attrs: List, path: Index, open: Token, args: Range },
    /// `reuse path as name { body }`
    item_reuse: struct { attrs: List, vis: Index, path: Index, rename: OptToken, body: Index },
    item_global_asm: struct { attrs: List, args: Range },

    /// `prefix` is a `path` or none. Nested children are `use_tree` nodes. The
    /// rename may be `_`.
    use_tree: struct { prefix: Index, kind: UseKind, rename: OptToken, children: List },

    /// `where_` holds `where_bound`, `where_const` and `where_outlives` nodes.
    generics: struct { params: List, where_: List },
    param_lifetime: struct { attrs: List, name: Token, bounds: List },
    param_type: struct { attrs: List, name: Token, bounds: List, default: Index },
    param_const: struct { attrs: List, name: Token, ty: Index, default: Index },
    /// `for<..> ty: bounds`. A binder declares lifetimes or one field.
    where_bound: struct { binder: List, ty: Index, bounds: List, each: enum(u32) { no, yes } = .no },
    where_const: struct { value: Index },
    where_outlives: struct { lifetime: Token, bounds: List },
    /// `for<..> ?Trait<..>` with its binder.
    bound_trait: struct { binder: List, flags: BoundFlags, path: Index },
    bound_outlives: struct { lifetime: Token },
    /// `use<'a, T>`; each child is a one-token `path` or a `lifetime`.
    bound_use: struct { args: List },
    lifetime: struct {},

    data_unit: struct {},
    /// Children are `field` nodes. A tuple field has no name.
    data_tuple: struct { fields: List },
    data_record: struct { fields: List },
    field: struct { attrs: List, vis: Index, name: OptToken, flags: ItemFlags, ty: Index, default: Index },
    variant: struct { attrs: List, vis: Index, name: Token, data: Index, discriminant: Index },
    /// `ty` is absent for untyped closure parameters. A function declared without
    /// parameter names in edition 2015 has no pattern.
    /// `mut` and `move` before the pattern are `mode`, not part of the pattern.
    param: struct {
        attrs: List,
        pat: Index,
        ty: Index,
        default: Index = .none,
        mode: Mode = .rust,
        code: enum(u32) { no, yes } = .no,
    },
    /// `a` or `a.b` in `-> &T from a, b.c`: the parameter, or its field, that the result borrows from.
    from_source: struct { name: Token, field: OptToken },
    /// `self`, `mut self`, `&'a mut self` or `self: ty`.
    param_self: struct {
        attrs: List,
        by_ref: enum(u32) { no, yes },
        lifetime: OptToken,
        mutability: Mutability,
        name: Token,
        ty: Index,
    },

    /// Segments are `segment` nodes. `global` means a leading `::`.
    /// With `qself`, `<qself as a::b>::c` has the segments a, b, c and `trait_len` 2;
    /// `<qself>::c` has `trait_len` 0.
    /// With `expected`, the type is left out: `.c` has the segment c, `.{ .. }` has none.
    path: struct { global: enum(u32) { no, yes, expected }, qself: Index, trait_len: u32, segments: List },
    /// The name is the node's token: an identifier, `self`, `Self`, `super`, `crate`,
    /// or `$crate` as the one token `kw_crate` with the macro's context.
    segment: struct { args: Index },
    /// Children are types, `lifetime`, `arg_const` and `assoc_*` nodes in source order.
    angle_args: struct { args: List, length: Index = .none },
    /// `(A, B) -> C`
    paren_args: struct { inputs: List, output: Index },
    /// `(..)` return type notation.
    rtn_args: struct {},
    /// A constant argument that cannot be a type: a literal, `-literal` or a block.
    /// A lone path parses as a type; name resolution decides.
    arg_const: struct { value: Index },
    /// `Name<args> = value`; `value` is a type or an `arg_const`.
    assoc_eq: struct { name: Token, args: Index, value: Index },
    assoc_bound: struct { name: Token, args: Index, bounds: List },

    // Types
    ty_path: struct { path: Index },
    ty_ref: struct { lifetime: OptToken, mutability: Mutability, ty: Index },
    ty_ptr: struct { mutability: Mutability, ty: Index },
    ty_slice: struct { elem: Index },
    ty_array: struct { elem: Index, len: Index },
    ty_record: struct { elems: List },
    ty_tuple: struct { elems: List },
    ty_union: struct { elems: List },
    /// `T ! E`. `ok` is none where nothing stands before the `!`: the unit type.
    ty_fails: struct { ok: Index, err: Index },
    /// `T?`, a value that may be missing.
    ty_maybe: struct { ty: Index },
    ty_paren: struct { ty: Index },
    ty_never: struct {},
    ty_infer: struct {},
    ty_impl: struct {
        bounds: List,
        callback: Index = .none,
        effects: Range = .{ .start = @fromBackingInt(0), .end = @fromBackingInt(0) },
    },
    /// `dyn A + B`, or the bare 2015 form.
    ty_dyn: struct { bounds: List, bare: enum(u32) { no, yes } },
    /// Parameters are `param` nodes; a name, when written, is a binding pattern.
    ty_fn: struct { binder: List, flags: FnFlags, abi: OptToken, params: List, ret: Index },
    ty_macro: struct { path: Index, open: Token, args: Range },
    ty_const: struct { value: Index },
    ty_typeof: struct { value: Index },
    /// `for<'a> Trait<'a>` without `dyn`, unsafe binders and pattern types.
    ty_unsafe_binder: struct { binder: List, ty: Index },
    /// `!null` is a pointer validity constraint, not the never pattern.
    // An omitted base is a count range with the target's addressable domain.
    // A `bound` one, which has the token behind it, is a parameter or an answer. Its value travels as the base, and a
    // condition in `attrs` has the range.
    ty_pattern: struct { ty: Index, pat: Index, non_null: OptToken = .none, bound: OptToken = .none },
    ty_self_implicit: struct {},

    // Patterns
    pat_wild: struct {},
    pat_rest: struct {},
    pat_never: struct {},
    /// A lone identifier: a binding, or a constant or unit struct; names decide.
    pat_bind: struct { flags: BindingFlags, name: Token, sub: Index },
    pat_path: struct { path: Index },
    /// `value` is a literal, a negated literal or, only in the pattern of a type, a const block.
    pat_lit: struct { value: Index },
    /// Either end may be absent.
    pat_range: struct { start: Index, end: Index, kind: RangeKind },
    pat_ref: struct { mutability: Mutability, pat: Index },
    pat_deref: struct { pat: Index },
    pat_box: struct { pat: Index },
    pat_tuple: struct { elems: List },
    pat_slice: struct { elems: List },
    pat_tuple_struct: struct { path: Index, elems: List },
    pat_struct: struct { path: Index, fields: List, rest: enum(u32) { no, yes } },
    /// Shorthand `x` sets `shorthand`; `pat` is then a `pat_bind`. The name may be an integer.
    pat_field: struct { attrs: List, name: Token, pat: Index, shorthand: enum(u32) { no, yes } },
    pat_or: struct { alts: List },
    pat_paren: struct { pat: Index },
    pat_guard: struct { pat: Index, cond: Index },
    pat_macro: struct { path: Index, open: Token, args: Range },

    // Statements. An item, or a macro call in statement position, is its own node.
    stmt_let: struct {
        is_super: enum(u32) { no, yes } = .no,
        attrs: List,
        pat: Index,
        ty: Index,
        init: Index,
        else_: Index,
    },
    /// `semi` tells `e;` from `e`.
    stmt_expr: struct { attrs: List, value: Index, semi: enum(u32) { no, yes } },
    /// `braces` or `semi` decide whether its value can be the block's tail.
    stmt_macro: struct { attrs: List, path: Index, open: Token, args: Range, semi: enum(u32) { no, yes } },
    stmt_empty: struct {},

    // Expressions
    /// The last `stmt_expr` without a semicolon is the tail.
    /// `grant` is what an `unsafe_` block allows.
    block: struct { kind: BlockKind, grant: Hazards = .{}, label: OptToken, attrs: List, stmts: List },
    /// A function body not parsed yet. `body` includes the braces.
    lazy_body: struct { body: Range },
    lit: struct {},
    expr_path: struct { path: Index },
    expr_unary: struct { op: Unary, value: Index },
    expr_binary: struct { op: Binary, op_token: Token, lhs: Index, rhs: Index },
    expr_assign: struct { lhs: Index, rhs: Index },
    expr_assign_op: struct { op: Binary, op_token: Token, lhs: Index, rhs: Index },
    expr_borrow: struct { raw: RawBorrow, mutability: Mutability, value: Index },
    expr_cast: struct { value: Index, ty: Index },
    /// `mut e` and `move e`: an argument, what a `match`, an `if let`, a `let` with a pattern or a `for` takes. `mode`
    /// is `change` or `keep`.
    expr_mode: struct { mode: Mode, value: Index },
    /// `value is pat`. Its bindings live as those of `let pat = value` in a condition do.
    expr_is: struct { value: Index, pat: Index },
    /// `value ?? other`
    expr_default: struct { value: Index, other: Index },
    /// `f"..{e}.."`. The token is the string; names make a `format!` of it.
    expr_text: struct {},
    expr_range: struct { start: Index, end: Index, kind: RangeKind },
    expr_call: struct { callee: Index, args: List },
    expr_method: struct { receiver: Index, name: Token, generics: Index, args: List },
    /// The name is an identifier or an unsuffixed integer. `x.0.1` is two nodes: the
    /// second half of the float token `0.1` is named by `part`.
    expr_field: struct { value: Index, name: Token, part: enum(u32) { whole, first, second } },
    expr_index: struct { value: Index, index: Index },
    /// `x.[f]`: the field of `x` that the value `f` stands for.
    expr_member: struct { value: Index, member: Index },
    expr_try: struct { value: Index },
    expr_await: struct { value: Index },
    /// `cond` may contain `expr_let` joined by `and_`.
    expr_if: struct { cond: Index, then: Index, else_: Index },
    expr_let: struct { pat: Index, value: Index },
    expr_match: struct { value: Index, arms: List },
    /// `value else { arms }`, where each arm takes errors. With a `?` behind it the function returns the `rest`.
    expr_handle: struct { value: Index, arms: List, rest: enum(u32) { no, yes } },
    arm: struct { attrs: List, pat: Index, guard: Index, body: Index },
    expr_while: struct { label: OptToken, cond: Index, body: Index },
    expr_for: struct {
        label: OptToken,
        pat: Index,
        iter: Index,
        body: Index,
        kind: enum(u32) { plain, await, @"inline" },
    },
    expr_loop: struct { label: OptToken, body: Index },
    expr_break: struct { label: OptToken, value: Index },
    expr_continue: struct { label: OptToken },
    expr_return: struct { value: Index },
    expr_yield: struct { value: Index },
    expr_become: struct { value: Index },
    expr_yeet: struct { value: Index },
    /// `fail e`.
    expr_fail: struct { value: Index },
    /// `before(value)` in an `ensures`: what `value` is when the function starts.
    expr_before: struct { value: Index },
    /// Whether the parameter that `binding` names, or `result` where it is none, is in the range `pat` of its type.
    expr_within: struct { binding: Index, pat: Index },
    /// Each entry is a `stmt_let` for `name = value`.
    expr_with: struct { entries: List, body: Index },
    expr_closure: struct { binder: List, flags: ClosureFlags, params: List, ret: Index, body: Index },
    expr_tuple: struct { elems: List },
    expr_array: struct { elems: List },
    expr_repeat: struct { value: Index, len: Index },
    /// `base` is `..base`; `rest` marks a lone `..`.
    expr_struct: struct { path: Index, fields: List, base: Index, rest: enum(u32) { no, yes } },
    /// Shorthand `x` has the value `expr_path` x. The name may be an integer.
    expr_struct_field: struct { attrs: List, name: Token, value: Index, shorthand: enum(u32) { no, yes } },
    expr_paren: struct { value: Index },
    /// `_` on the left of an assignment.
    expr_infer: struct {},
    expr_row: struct {},
    expr_builtin: struct { name: Token, args: Range },
    expr_macro: struct { path: Index, open: Token, args: Range },
    /// Attributes on an expression that has no attribute list of its own.
    expr_attrs: struct { attrs: List, value: Index },

    /// Where parsing failed. The tree also has the message in `errors`.
    invalid: struct {},
};

pub const Tag = meta.Tag(Node);

pub const Error = struct { token: Token, message: []const u8 };

/// Payloads of up to two words sit in the node; longer ones in `extra`. A `path` of nothing but segments, which nearly
/// all are, has only their list in the node. Any other has `long_path` in `b`.
/// A path of one segment, like most, has a `b` of zero.
pub const Row = struct { tag: Tag, token: Token, a: u32, b: u32 };

const long_path = std.math.maxInt(u32);
const Path = @FieldType(Node, "path");

pub const Tree = struct {
    /// The nodes of a parsed tree. Those in `grown` came after them.
    kept: Kept = .{},
    lists: ArrayList(Index) = .empty,
    /// A crate has a tree for each macro call, and hardly one of them grows once it is made.
    grown: ?*Grown = null,

    /// Copies of a tree share it. `fork` gives one its own.
    pub const Grown = struct {
        rows: std.MultiArrayList(Row) = .empty,
        /// The words of a node that has more than two.
        payloads: ArrayList(u32) = .empty,
        /// Messages are static text.
        errors: ArrayList(Error) = .empty,
        /// The functions whose body was replaced after the tree was made, by an edit, and where it is now.
        bodies: []const Body = &.{},
    };

    pub const Body = struct { function: Index, body: Index };

    pub fn deinit(self: *Tree, a: A) void {
        if (self.grown) |g| {
            g.rows.deinit(a);
            g.payloads.deinit(a);
            g.errors.deinit(a);
            a.destroy(g);
        }
        self.lists.deinit(a);
        self.* = undefined;
    }

    pub fn more(self: *Tree, a: A) A.Error!*Grown {
        if (self.grown) |g| return g;
        const g = try a.create(Grown);
        g.* = .{};
        self.grown = g;
        return g;
    }

    /// What is added to the copy does not show in `self`. `a` is an arena: neither frees what both have.
    pub fn fork(self: *const Tree, a: A) A.Error!Tree {
        var out = self.*;
        out.grown = null;
        out.lists = try self.lists.clone(a);
        const g = try out.more(a);
        if (self.grown) |from| g.* = .{
            .rows = try from.rows.clone(a),
            .payloads = try from.payloads.clone(a),
            .errors = try from.errors.clone(a),
            .bodies = from.bodies,
        };
        return out;
    }

    pub fn faults(self: *const Tree) []const Error {
        return if (self.grown) |g| g.errors.items else &.{};
    }

    fn payloadsGrown(self: *const Tree) []const u32 {
        return if (self.grown) |g| g.payloads.items else &.{};
    }

    const Kept = struct {
        tags: []const Tag = &.{},
        tokens: Near = .empty,
        a: Near = .empty,
        /// Zero for most.
        b: Sparse(u32) = .{},
        payloads: Near = .empty,

        fn of(keep: A, rows: std.MultiArrayList(Row).Slice, payloads: []const u32) A.Error!Kept {
            return .{
                .tags = try keep.dupe(Tag, rows.items(.tag)),
                .tokens = try .of(keep, @ptrCast(rows.items(.token))),
                .a = try .of(keep, rows.items(.a)),
                .b = try .of(keep, rows.items(.b), 0),
                .payloads = try .of(keep, payloads),
            };
        }
    };

    pub fn len(self: *const Tree) usize {
        return self.kept.tags.len + if (self.grown) |g| g.rows.len else 0;
    }

    /// How many nodes it can have before it moves.
    pub fn capacity(self: *const Tree) usize {
        return self.kept.tags.len + if (self.grown) |g| g.rows.capacity else 0;
    }

    /// A copy at its exact size, for a tree built in scratch memory, with room for `paths` more
    /// attributes of one segment.
    pub fn exact(self: *const Tree, a: A, paths: usize) A.Error!Tree {
        var lists: ArrayList(Index) = try .initCapacity(a, self.lists.items.len + paths);
        lists.appendSliceAssumeCapacity(self.lists.items);
        std.debug.assert(self.kept.tags.len == 0);
        const from: Grown = if (self.grown) |g| g.* else .{};
        var out: Tree = .{ .kept = try .of(a, from.rows.slice(), from.payloads.items), .lists = lists };
        if (paths != 0) {
            const g = try out.more(a);
            try g.rows.setCapacity(a, 3 * paths);
            g.payloads = try .initCapacity(a, paths * comptime words(@FieldType(Node, "attr")));
        }
        if (from.errors.items.len != 0) {
            (try out.more(a)).errors = .fromOwnedSlice(try a.dupe(Error, from.errors.items));
        }
        return out;
    }

    /// A length after the last type argument refines the result without
    /// adding a generic argument to the type constructor.
    pub fn resultLength(self: *const Tree, n: Index) ?Index {
        if (n == .none or self.tag(n) != .ty_path) return self.lengthPath(n);
        const path = self.as(.ty_path, n).path;
        if (self.tag(path) != .path) return null;
        const args = self.lastArgs(path);
        if (args == .none or self.tag(args) != .angle_args) return null;
        return self.as(.angle_args, args).length.unwrap();
    }

    /// A candidate only. Resolution distinguishes a length binding from a constant.
    pub fn lengthPath(self: *const Tree, n: Index) ?Index {
        if (n == .none or self.tag(n) != .ty_array) return null;
        const count_node = self.as(.ty_array, n).len;
        if (self.tag(count_node) != .expr_path) return null;
        const path = self.as(.expr_path, count_node).path;
        if (self.tag(path) != .path) return null;
        const p = self.as(.path, path);
        if (p.global != .no or p.qself != .none or p.segments.len != 1) return null;
        if (self.as(.segment, self.list(p.segments)[0]).args != .none) return null;
        return path;
    }

    pub fn measure(self: *const Tree, n: Index) ?Index {
        if (n == .none or self.tag(n) != .ty_pattern) return null;
        const x = self.as(.ty_pattern, n);
        if (x.ty != .none or self.tag(x.pat) != .pat_range) return null;
        const end = self.as(.pat_range, x.pat).end;
        return if (end != .none and self.tag(end) == .expr_method) end else null;
    }

    /// `T` of `T ! E`, and any other type itself.
    pub fn value(self: *const Tree, n: Index) Index {
        return if (self.fails(n)) |x| x.ok else n;
    }

    /// The range that a parameter or an answer of type `n` promises, also as the value of `T ! E`.
    pub fn promised(self: *const Tree, n: Index) Index {
        const at = self.value(n);
        if (at == .none or self.tag(at) != .ty_pattern) return .none;
        const x = self.as(.ty_pattern, at);
        return if (x.bound != .none) x.pat else .none;
    }

    /// The type `T ! E` as it is written, perhaps in parentheses. An alias of one is a name.
    pub fn fails(self: *const Tree, n: Index) ?@FieldType(Node, "ty_fails") {
        var at = n;
        while (at != .none and self.tag(at) == .ty_paren) at = self.as(.ty_paren, at).ty;
        return if (at != .none and self.tag(at) == .ty_fails) self.as(.ty_fails, at) else null;
    }

    pub fn tag(self: *const Tree, n: Index) Tag {
        const i = @backingInt(n);
        const kept = self.kept.tags;
        return if (i < kept.len) kept[i] else self.grown.?.rows.items(.tag)[i - kept.len];
    }

    pub fn token(self: *const Tree, n: Index) Token {
        const i = @backingInt(n);
        const kept = self.kept.tags.len;
        return if (i < kept) @fromBackingInt(self.kept.tokens.at(i)) else self.grown.?.rows.items(.token)[i - kept];
    }

    /// Both spellings bind the projected type of one field of container.
    /// Only an explicit domain has a path to resolve and check for identity.
    pub const FieldBinder = struct {
        container: Index,
        written: ?struct { path: Index, parameter: Token, subject: Token, projection: Token } = null,
    };

    pub fn fieldBinder(self: *const Tree, b: @FieldType(Node, "where_bound")) ?FieldBinder {
        if (b.each == .yes) return .{ .container = b.ty };
        if (b.binder.len != 1 or b.bounds.len == 0 or self.tag(b.ty) != .ty_path) return null;
        const n = self.list(b.binder)[0];
        if (self.tag(n) != .param_type) return null;
        const f = self.as(.param_type, n);
        if (f.attrs.len != 0 or f.default != .none or f.bounds.len != 1) return null;
        const bound = self.list(f.bounds)[0];
        if (self.tag(bound) != .bound_trait) return null;
        const tr = self.as(.bound_trait, bound);
        if (tr.binder.len != 0 or @as(u32, @bitCast(tr.flags)) != 0) return null;
        if (self.as(.path, tr.path).qself != .none) return null;
        const args = self.lastArgs(tr.path);
        if (args == .none or self.tag(args) != .angle_args or self.as(.angle_args, args).args.len != 1) return null;
        const subject = self.as(.path, self.as(.ty_path, b.ty).path);
        if (subject.global != .no or subject.qself != .none or subject.segments.len != 2) return null;
        const parts = self.list(subject.segments);
        for (parts) |part| if (self.as(.segment, part).args != .none) return null;
        return .{
            .container = self.list(self.as(.angle_args, args).args)[0],
            .written = .{
                .path = tr.path,
                .parameter = f.name,
                .subject = self.token(parts[0]),
                .projection = self.token(parts[1]),
            },
        };
    }

    /// Whether a type that is written at `n` leaves a part of itself, a `_`, to inference.
    pub fn inferred(self: *const Tree, n: Index) bool {
        if (n == .none) return false;
        switch (self.tag(n)) {
            .ty_infer, .expr_infer => return true,
            inline else => |t| {
                const node = self.as(t, n);
                inline for (comptime meta.fieldNames(@TypeOf(node))) |name| switch (@FieldType(@TypeOf(node), name)) {
                    Index => if (self.inferred(@field(node, name))) return true,
                    List => for (self.list(@field(node, name))) |child| if (self.inferred(child)) return true,
                    else => {},
                };
                return false;
            },
        }
    }

    /// How many of a function's last parameters its `using` clause declares. `params` are the ones that no `cfg`
    /// removes.
    pub fn hidden(self: *const Tree, f: @FieldType(Node, "item_fn"), params: []const Index) u32 {
        const using = f.using.unwrap() orelse return 0;
        var n: u32 = 0;
        for (params) |param| n += @intFromBool(@backingInt(self.token(param)) > @backingInt(using));
        return n;
    }

    /// The attributes of `n` that can set the level of a lint for what is in it. Those of a macro call set none.
    pub fn leveling(self: *const Tree, n: Index) List {
        return switch (self.get(n)) {
            .stmt_macro => .{},
            inline .stmt_expr, .expr_attrs => |x| if (self.tag(x.value) == .expr_macro) .{} else x.attrs,
            inline else => |x| if (@hasField(@TypeOf(x), "attrs")) x.attrs else .{},
        };
    }

    /// The path of the attribute `n`, if that is one word.
    pub fn attributeWord(self: *const Tree, n: Index) ?Token {
        if (self.tag(n) != .attr) return null;
        const path = self.as(.path, self.as(.attr, n).path);
        if (path.global == .yes or path.segments.len != 1) return null;
        return self.token(self.list(path.segments)[0]);
    }

    pub fn list(self: *const Tree, l: List) []const Index {
        return self.lists.items[l.start..][0..l.len];
    }

    /// The arguments of the last segment of `path`, or none.
    pub fn lastArgs(self: *const Tree, path: Index) Index {
        const segments = self.list(self.as(.path, path).segments);
        return if (segments.len == 0) .none else self.as(.segment, segments[segments.len - 1]).args;
    }

    pub fn get(self: *const Tree, n: Index) Node {
        switch (self.tag(n)) {
            inline else => |t| return @unionInit(Node, @tagName(t), self.as(t, n)),
        }
    }

    /// The payload of a node whose tag is known.
    pub fn as(self: *const Tree, comptime t: Tag, n: Index) @FieldType(Node, @tagName(t)) {
        std.debug.assert(self.tag(n) == t);
        if (t == .item_fn) {
            if (self.grown) |g| {
                for (g.bodies) |x| {
                    if (x.function == n) {
                        var out = self.stored(t, n);
                        out.body = x.body;
                        return out;
                    }
                }
            }
        }
        return self.stored(t, n);
    }

    fn stored(self: *const Tree, comptime t: Tag, n: Index) @FieldType(Node, @tagName(t)) {
        const P = @FieldType(Node, @tagName(t));
        const n_words = comptime words(P);
        if (n_words == 0) return decode(P, &.{});
        const a = self.word(.a, n);
        if (P == Path) {
            const b = self.word(.b, n);
            if (b != long_path) {
                return .{ .global = .no, .qself = .none, .trait_len = 0, .segments = .{ .start = a, .len = b ^ 1 } };
            }
        }
        if (n_words > 2) {
            const kept = self.kept.payloads.len();
            if (a >= kept) return decode(P, self.payloadsGrown()[a - kept ..][0..n_words]);
            var from: [n_words]u32 = undefined;
            for (&from, a..) |*x, i| x.* = self.kept.payloads.at(i);
            return decode(P, &from);
        }
        return decode(P, ([2]u32{ a, if (n_words == 2) self.word(.b, n) else 0 })[0..n_words]);
    }

    inline fn word(self: *const Tree, comptime which: enum { a, b }, n: Index) u32 {
        const i = @backingInt(n);
        const kept = self.kept.tags.len;
        if (i >= kept) return self.grown.?.rows.items(@field(std.MultiArrayList(Row).Field, @tagName(which)))[i - kept];
        return if (which == .a) self.kept.a.at(i) else self.kept.b.get(i) orelse 0;
    }

    pub fn add(self: *Tree, a: A, at: Token, node: Node) A.Error!Index {
        const id: Index = @fromBackingInt(@as(u32, @intCast(self.len())));
        const g = try self.more(a);
        switch (node) {
            inline else => |payload, t| {
                const encoded = encode(@TypeOf(payload), payload);
                var row: Row = .{ .tag = t, .token = at, .a = 0, .b = 0 };
                const short = t == .path and
                    payload.global == .no and
                    payload.qself == .none and
                    payload.trait_len == 0;
                if (short) {
                    row.a = payload.segments.start;
                    row.b = payload.segments.len ^ 1;
                } else if (encoded.len > 2) {
                    if (t == .path) row.b = long_path;
                    row.a = @intCast(self.kept.payloads.len() + g.payloads.items.len);
                    try g.payloads.appendSlice(a, &encoded);
                } else {
                    if (encoded.len > 0) row.a = encoded[0];
                    if (encoded.len > 1) row.b = encoded[1];
                }
                try g.rows.append(a, row);
            },
        }
        return id;
    }

    pub fn addList(self: *Tree, a: A, nodes: []const Index) A.Error!List {
        const start: u32 = @intCast(self.lists.items.len);
        try self.lists.appendSlice(a, nodes);
        return .{ .start = start, .len = @intCast(nodes.len) };
    }
};

fn words(comptime T: type) usize {
    return @sizeOf(T) / 4;
}

fn encode(comptime T: type, value: T) [words(T)]u32 {
    var out: [words(T)]u32 = undefined;
    comptime var at: usize = 0;
    inline for (comptime meta.fieldNames(T)) |name| {
        const F = @FieldType(T, name);
        const n = comptime words(F);
        const part: [n]u32 = if (F == List or F == Range)
            encode(F, @field(value, name))
        else
            @bitCast(@field(value, name));
        out[at..][0..n].* = part;
        at += n;
    }
    return out;
}

fn decode(comptime T: type, from: []const u32) T {
    var out: T = undefined;
    comptime var at: usize = 0;
    inline for (comptime meta.fieldNames(T)) |name| {
        const F = @FieldType(T, name);
        const n = comptime words(F);
        const part = from[at..][0..n];
        @field(out, name) = if (F == List or F == Range) decode(F, part) else @bitCast(part.*);
        at += n;
    }
    return out;
}

test "rust.syntax every node kind survives a round trip through its words" {
    const t = std.testing;
    var tree: Tree = .{};
    defer tree.deinit(t.allocator);
    inline for (comptime meta.fieldNames(Node), 0..) |name, i| {
        const P = @FieldType(Node, name);
        var raw: [words(P)]u32 = undefined;
        // One is a legal value of every enum field that has two or more.
        for (&raw, 0..) |*w, k| w.* = if (P == @FieldType(Node, "root")) @intCast(k + i) else 1;
        const payload = decode(P, &raw);
        const id = try tree.add(t.allocator, @fromBackingInt(@as(u32, i)), @unionInit(Node, name, payload));
        try t.expectEqual(payload, tree.as(@field(Tag, name), id));
        try t.expectEqual(@field(Tag, name), meta.activeTag(tree.get(id)));
    }
    const full = tree.payloadsGrown().len;
    for ([_]Path{
        .{ .global = .no, .qself = .none, .trait_len = 0, .segments = .{ .start = 7, .len = 2 } },
        .{ .global = .yes, .qself = .none, .trait_len = 0, .segments = .{ .start = 7, .len = 2 } },
        .{ .global = .no, .qself = @fromBackingInt(1), .trait_len = 0, .segments = .{ .start = 7, .len = 1 } },
    }) |path| {
        const id = try tree.add(t.allocator, @fromBackingInt(0), .{ .path = path });
        try t.expectEqual(path, tree.as(.path, id));
    }
    try t.expectEqual(full + 2 * words(Path), tree.payloadsGrown().len);
    // A copy has the same nodes, and takes more.
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var other = try tree.fork(arena.allocator());
    const before = tree.len();
    try t.expectEqual(before, @backingInt(try other.add(arena.allocator(), @fromBackingInt(1), .{ .invalid = .{} })));
    try t.expectEqual(before, tree.len());
    try t.expectEqual(null, (try tree.exact(arena.allocator(), 0)).grown);
    var copy = try tree.exact(arena.allocator(), 1);
    const more: Node = .{ .path = .{
        .global = .no,
        .qself = .none,
        .trait_len = 0,
        .segments = .{ .start = 9, .len = 3 },
    } };
    const added = try copy.add(arena.allocator(), @fromBackingInt(5), more);
    try t.expectEqual(added, try tree.add(t.allocator, @fromBackingInt(5), more));
    try t.expectEqual(tree.len(), copy.len());
    for (0..tree.len()) |i| {
        const n: Index = @fromBackingInt(@as(u32, @intCast(i)));
        try t.expectEqual(tree.token(n), copy.token(n));
        try t.expectEqual(tree.get(n), copy.get(n));
    }
}
