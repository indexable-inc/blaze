//! Primitive operators constrain inference now. Legality follows numeric fallback.
const literals = @import("literal.zig");
const std = @import("std");
const ty = @import("../../types/ty.zig");
const fold = @import("../../types/fold.zig");
const eq = @import("../../types/relate.zig").eq;
const h = @import("../hir.zig");
const omitted = @import("expected.zig").omitted;
const T = ty.Term;
const operator = @import("operator.zig");
const Join = join.Join;
const calls = @import("calls.zig");
const E = h.Expr;
const join = @import("join.zig");

pub fn reference(ts: ty.Types, v: T, m: ty.Mutability) !T {
    return ts.make(.{ .ref = .{ .ty = v, .region = .re_erased, .mutability = m } });
}

fn pointer(ts: ty.Types, v: T, m: ty.Mutability) !T {
    return ts.make(.{ .ptr = .{ .ty = v, .mutability = m } });
}

/// Whether an undecided type is that of a binding, or already has to be `Sized`.
fn hasSize(c: anytype, e: E, v: T) bool {
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return false;
    const x = c.b.exprs[@backingInt(e)];
    if (x == .borrow and c.b.exprs[@backingInt(x.borrow.value)] == .local) return true;
    return pendingSize(c, v);
}

/// A goal raised by the call at hand is still `pending`. One that was tried without an answer `waits`.
pub fn pendingSize(c: anytype, v: T) bool {
    const tr = c.q.lang(.sized) orelse return false;
    const root = c.table.root(v) orelse return false;
    for (c.pending.items) |goal| if (asksSize(c, tr, goal.pred, v)) return true;
    var it = c.waits.on(root);
    while (it.next()) |goal| if (asksSize(c, tr, goal.pred, v)) return true;
    return false;
}

fn asksSize(c: anytype, sized: anytype, pred: anytype, v: T) bool {
    const p = c.ts.get(pred);
    return p == .is_trait and p.is_trait.trait == sized and p.is_trait.polarity == .positive and
        c.table.shallow(c.ts.items(p.is_trait.args)[0].term()) == v;
}

/// `Box<?E>` for a `Box<dyn Error>`, where `?E` has a size and so is not the object itself.
fn turnsToObject(c: anytype, e: E, x: ty.Kind, y: ty.Kind) bool {
    if (x != .adt or y != .adt or x.adt.def != y.adt.def) return false;
    for (c.ts.items(x.adt.args), c.ts.items(y.adt.args)) |u, v| {
        if (u.sort != .ty or v.sort != .ty) continue;
        const from = c.table.shallow(u.term());
        const k = c.ts.get(from);
        if (k == .infer and
            k.infer.kind == .general and
            c.ts.tag(c.table.shallow(v.term())) == .dynamic and
            hasSize(c, e, from))
        {
            return true;
        }
    }
    return false;
}

fn unsizes(c: anytype, e: E, from: T, to: T) !bool {
    const a = c.table.shallow(from);
    const b = c.table.shallow(to);
    const x = c.ts.get(a);
    const y = c.ts.get(b);
    const structural = x == .adt and y == .adt and x.adt.def == y.adt.def;
    // Relating `K<T>` to `K<?P>` would choose `?P`, which a goal can already say is `T::P`.
    if (comptime @hasField(@TypeOf(c.*), "waits")) {
        if (structural and ((try c.table.holds(a)).has_infer or (try c.table.holds(b)).has_infer)) {
            try calls.solve(c, false);
        }
    }
    if (structural and try eq(&c.table, a, b)) return false;
    // `&1` is a `&dyn Debug` whichever integer it turns out to be, and so is `&e` once `e` is known to have a size.
    if ((y == .dynamic or structural or x == .param) and
        !(x == .infer and x.infer.kind == .general and !(y == .dynamic and hasSize(c, e, a))) and
        y != .infer and
        a != b)
    {
        // Only a bound makes a parameter unsize to such a type. Without one, `&T` can still deref to it.
        if (x == .param and y != .dynamic and !try join.proves(c, .unsize, a, b)) return false;
        const tr = c.q.lang(.unsize) orelse return error.MissingUnsize;
        const args = try c.ts.list(&.{ .of(.ty, a), .of(.ty, b) });
        const pred = try c.ts.traitGoal(tr, args);
        // `&Class<T>` can still deref to `&Class<T::Parent>`.
        if (structural and try join.refutes(c, .unsize, a, b)) return false;
        try c.pending.append(c.a, .{ .at = e, .pred = pred });
        return true;
    }
    if (x != .array or y != .slice) return false;
    if (try eq(&c.table, x.array.elem, y.slice.elem)) return true;
    if (!c.ts.flags(x.array.elem).has_alias and !c.ts.flags(y.slice.elem).has_alias) return false;
    const normalize = calls.deferProjections;
    const mark = c.pending.items.len;
    const snap = c.table.snapshot();
    var accepted = false;
    defer if (accepted) c.table.commit(snap) else {
        c.table.rollback(snap);
        c.pending.shrinkRetainingCapacity(mark);
    };
    accepted = try eq(&c.table, try normalize(c, e, x.array.elem), try normalize(c, e, y.slice.elem));
    return accepted;
}

// A coercion depends on both outer types. Comparing with a variable would
// choose it, although a waiting goal can already say what it is.
pub fn outer(c: anytype, term: T) !T {
    const t = try calls.known(c, term);
    switch (c.ts.get(t)) {
        inline .ref, .ptr => |r| _ = try calls.known(c, r.ty),
        else => {},
    }
    return t;
}

/// Rewrites both sides' aliases, or says that one waits for a variable.
fn settle(c: anytype, e: E, a: *T, b: *T) !bool {
    // A variable inside can be bound to an alias, which only the resolved type shows.
    for ([_]*T{ a, b }) |t| {
        if (t.*.isLocal()) {
            if ((try c.table.holds(t.*)).has_alias) t.* = try c.table.resolve(t.*);
        }
    }
    if (!c.ts.flags(a.*).has_alias and !c.ts.flags(b.*).has_alias) return true;
    if (comptime !@hasField(@TypeOf(c.q.*), "db")) return false;
    var s = @import("../../types/solve/root.zig").Solver(@TypeOf(c.q)).init(
        c.q,
        &c.table,
        c.cache,
        try calls.environment(c),
    );
    const owed = c.table.owed.items.len;
    defer calls.place(c, owed, e);
    var left = a.*;
    var right = b.*;
    if ((try s.normalize(&left)).status != .yes or (try s.normalize(&right)).status != .yes) return false;
    a.* = left;
    b.* = right;
    return true;
}

pub fn undecided(c: anytype, t: T) bool {
    const p = c.ts.get(t);
    return p == .ref and c.ts.tag(c.table.shallow(p.ref.ty)) == .infer;
}

fn object(c: anytype, t: T) bool {
    return switch (c.ts.get(t)) {
        inline .ref, .ptr => |p| c.ts.tag(c.table.shallow(p.ty)) == .dynamic,
        else => false,
    };
}

pub fn coerce(c: anytype, e: E, from: T, to: T) anyerror!T {
    return coerceFrom(c, e, from, to, false);
}

/// A borrow just added to this expression can unsize directly. Reborrowing it would
/// activate a two-phase loan before the remaining arguments are evaluated.
pub fn coerceFrom(c: anytype, e: E, from: T, to: T, fresh_borrow: bool) anyerror!T {
    var a = try outer(c, from);
    var b = try outer(c, to);
    // `hasSize` reads goals by their variable, and `|x: &_|` has just made two into one.
    if (undecided(c, a) and object(c, b)) {
        try calls.solve(c, false);
        a = try outer(c, a);
    }
    if (a == ty.Term.never and a != b) {
        if (c.ts.tag(b) == .infer) try c.diverging.append(c.a, b);
        try c.adjust(e, .never_to_any, b);
        return b;
    }
    // Relating `P<?T>` to `P<[u8]>` would choose `?T`, which a goal can already say is `[u8; 1]`.
    // `Rc<?T>` can already be the `Rc<dyn Tr>` that the source unsizes to.
    if (a != b and
        c.ts.tag(a) == .adt and
        c.ts.tag(b) == .adt and
        c.ts.field(a, .adt, .def) == c.ts.field(b, .adt, .def) and
        ((try c.table.holds(a)).has_infer or (try c.table.holds(b)).has_infer))
        try calls.solve(c, false);
    // `Hp<{ LEN }>` and `Hp<32>` are one type, and not one that unsizes to the other.
    const settled = a == b or try settle(c, e, &a, &b);
    a = c.table.shallow(a);
    b = c.table.shallow(b);
    const x = c.ts.get(a);
    const y = c.ts.get(b);
    if (x == .ref and (y == .ref or y == .ptr)) {
        const m = if (y == .ref) y.ref.mutability else y.ptr.mutability;
        const target = if (y == .ref) y.ref.ty else y.ptr.ty;
        var v = a;
        var mutable = true;
        var count: usize = 0;
        while (c.ts.get(v) == .ref) {
            const r = c.ts.get(v).ref;
            mutable = mutable and r.mutability == .mut;
            if (!mutable and m == .mut) break;
            // `&unsafe { v.get_unchecked(0) }`: what the index gives is a variable until its goal is solved.
            v = try calls.known(c, r.ty);
            count += 1;
            // Only the outermost reference unsizes: `&&[u8; 2]` is no `&[u8]`.
            const unsize = count == 1 and try unsizes(c, e, v, target);
            if (!unsize and !try eq(&c.table, v, target)) continue;
            if (fresh_borrow and count == 1 and y == .ref and x.ref.mutability == m) {
                if (unsize) try c.adjust(e, .unsize, b);
                return b;
            }
            // The same value either way, but a closure captures what the reference points at.
            if (count == 1 and
                !unsize and
                y == .ref and
                m == .not and
                x.ref.mutability == .not and
                c.lambda.scope == null)
            {
                return b;
            }
            if (y == .ref and m == .mut) try operator.mutateValue(c, e);
            var current = a;
            for (0..count) |_| {
                current = c.table.shallow(c.ts.field(current, .ref, .ty));
                try c.adjust(e, .{ .deref = null }, current);
            }
            if (y == .ref) {
                try c.adjust(e, .{ .borrow = .{ .mutability = m, .two_phase = false } }, try reference(c.ts, v, m));
            } else {
                try c.adjust(e, .{ .borrow_raw = m }, try pointer(c.ts, v, m));
            }
            if (unsize) try c.adjust(e, .unsize, b);
            return b;
        }
    }
    if (x == .ptr and y == .ptr and (x.ptr.mutability == .mut or y.ptr.mutability == .not)) {
        const unsize = try unsizes(c, e, x.ptr.ty, y.ptr.ty);
        if (unsize or try eq(&c.table, x.ptr.ty, y.ptr.ty)) {
            if (x.ptr.mutability != y.ptr.mutability) {
                try c.adjust(e, .mut_to_const_ptr, try pointer(c.ts, x.ptr.ty, .not));
            }
            if (unsize) try c.adjust(e, .unsize, b);
            return b;
        }
    }
    if (x == .closure and y == .fn_ptr) {
        const cl = try c.lambda.get(x.closure.def);
        if (cl.captures.len != 0 or c.lambda.mentioned.contains(x.closure.def)) {
            return c.fault(e, .mismatched_types, a, b);
        }
        const target = c.ts.get(y.fn_ptr.sig).sig;
        var actual = c.ts.get(cl.signature.sig).sig;
        actual.flags.is_unsafe = target.flags.is_unsafe;
        // The instance effect check discharges the obligation at reification.
        actual.flags.pure = target.flags.pure;
        // A binder whose lifetimes the signature does not name asks nothing: `|| {}` is a `for<'a> fn()`.
        if ((cl.signature.regions == 0 and c.ts.flags(y.fn_ptr.sig).outer != 0) or
            !try eq(&c.table, try c.ts.make(.{ .sig = actual }), try fold.erase(c.ts, y.fn_ptr.sig)))
        {
            return c.fault(e, .mismatched_types, a, b);
        }
        try c.adjust(e, .{ .closure_fn = .{ .is_unsafe = target.flags.is_unsafe } }, b);
        return b;
    }
    if (x == .fn_def and y == .fn_ptr and calls.addressed(c.q, x.fn_def.def)) {
        const reified = try calls.pointer(c, x.fn_def.def, x.fn_def.args);
        // One step for changes in binder, safety or purity: a pointer between would lose what the item's lifetimes
        // promise.
        var left = reified;
        var right = b;
        if (try settle(c, e, &left, &right) and try rebinds(c, c.ts.get(left).fn_ptr, c.ts.get(right).fn_ptr, true)) {
            try c.adjust(e, .reify_fn, b);
            return b;
        }
        try c.adjust(e, .reify_fn, reified);
        return coerce(c, e, reified, b);
    }
    if (x == .fn_ptr and y == .fn_ptr and try rebinds(c, x.fn_ptr, y.fn_ptr, false)) {
        try c.adjust(e, .unsafe_fn, b);
        return b;
    }

    if (!turnsToObject(c, e, x, y) and try eq(&c.table, a, b)) return c.table.shallow(b);
    if (!settled and (c.ts.flags(a).has_alias or c.ts.flags(b).has_alias)) {
        // An alias that waits for a variable is compared once it is known.
        const mark = c.pending.items.len;
        const snap = c.table.snapshot();
        var accepted = false;
        defer if (accepted) c.table.commit(snap) else {
            c.table.rollback(snap);
            c.pending.shrinkRetainingCapacity(mark);
        };
        const left = try calls.deferProjections(c, e, a);
        const right = try calls.deferProjections(c, e, b);
        if (try eq(&c.table, left, right)) {
            accepted = true;
            return c.table.shallow(right);
        }
    }
    if (y == .adt and c.q.lang(.error_union) == y.adt.def) {
        if (a.isLocal() or c.ts.flags(a).has_param) return error.UnresolvedUnionSource;
        if (try @import("../../types/unions.zig").injection(c.ts, y.adt.def, b, a) == null)
            return c.fault(e, .mismatched_types, a, b);
        const widen = c.q.lang(.error_union_widen) orelse return error.MissingUnionWiden;
        const args = try c.ts.list(&.{ .of(.ty, a), .of(.ty, b) });
        const sig = c.ts.get(try calls.signature(c, widen, args)).sig;
        const terms = c.ts.items(sig.tys);
        if (sig.flags.is_unsafe or
            sig.flags.variadic or
            terms.len != 2 or
            terms[0].term() != a or
            terms[1].term() != b)
        {
            return error.InvalidUnionWiden;
        }
        try calls.bounds(c, e, widen, args);
        try c.adjust(e, .{ .convert = widen }, b);
        return b;
    }
    if (x == .adt and y == .adt and x.adt.def == y.adt.def) {
        if (c.q.lang(.coerce_unsized)) |tr| {
            const args = try c.ts.list(&.{ .of(.ty, a), .of(.ty, b) });
            const pred = try c.ts.traitGoal(tr, args);
            try c.pending.append(c.a, .{ .at = e, .pred = pred });
            try c.adjust(e, .unsize, b);
            return b;
        }
    }
    if (x == .ref and y == .ref) {
        // `&&String` reaches `&str` too.
        var inner = c.table.shallow(x.ref.ty);
        while (c.ts.tag(inner) == .ref) inner = c.table.shallow(c.ts.field(inner, .ref, .ty));
        switch (c.ts.tag(inner)) {
            .adt, .param, .dynamic => return operator.coerceReference(c, e, a, b),
            .alias => if (settled) return operator.coerceReference(c, e, a, b),
            else => if (c.ts.tag(c.table.shallow(y.ref.ty)) == .adt) return operator.coerceReference(c, e, a, b),
        }
    }
    // Outside its defining body an opaque type is only itself.
    const query = @import("../../types/query.zig");
    const hides = (x == .alias and x.alias.kind == .opaque_ and query.defines(c.q, c.b.owner, x.alias.def)) or
        (y == .alias and y.alias.kind == .opaque_ and query.defines(c.q, c.b.owner, y.alias.def));
    // `CoerceUnsized` relates only two forms of one struct, so nothing else turns into an `adt`.
    if (hides or !settled and (c.ts.flags(a).has_alias or c.ts.flags(b).has_alias)) return error.UserCoercion;
    return c.fault(e, .mismatched_types, a, b);
}

/// Whether the language, not a trait, gives an operand its operators.
fn builtin(ts: ty.Types, v: T) bool {
    return switch (ts.get(v)) {
        // `!` has the impls of the library.
        .prim => |p| p != .str and p != .never,
        .infer => |x| x.kind != .general,
        else => false,
    };
}

/// `1 << &n` on numbers is the built-in operator, whose type is that of its left side: many impls fit the literal.
fn throughReference(c: anytype, e: E, op: h.Op, written_left: T, written_right: T, out: T) !void {
    const left = behind(c, written_left);
    const right = behind(c, written_right);
    const l = number(c.ts, left) orelse return;
    const r = number(c.ts, right) orelse return;
    const shift = op == .shl or op == .shr;
    if (l != r or (shift and l == .float)) return;
    if (!shift and !try eq(&c.table, left, right)) return c.fault(e, .mismatched_types, right, left);
    if (!try eq(&c.table, out, left)) return c.fault(e, .mismatched_types, left, out);
}

fn behind(c: anytype, t: T) T {
    const k = c.ts.get(c.table.shallow(t));
    return if (k == .ref) c.table.shallow(k.ref.ty) else c.table.shallow(t);
}

fn number(ts: ty.Types, t: T) ?enum { int, float } {
    const c = operandClass(ts, t);
    return if (integer(c)) .int else if (c == .float) .float else null;
}

/// Whether the built-in operator takes a left side of this class.
fn takes(op: h.Op, k: Class) bool {
    return switch (op) {
        .and_, .or_ => k == .bool,
        .eq, .ne, .lt, .le, .gt, .ge => true,
        .bit_and, .bit_or, .bit_xor => integer(k) or k == .bool,
        .add, .sub, .mul, .div, .rem => numeric(k),
        .shl, .shr => integer(k),
    };
}

/// The class of a number that has no type yet too.
fn operandClass(ts: ty.Types, t: T) Class {
    const k = ts.get(t);
    return if (k == .infer) switch (k.infer.kind) {
        .int => .signed,
        .float => .float,
        else => .other,
    } else class(ts, t);
}

fn comparison(op: h.Op) bool {
    return switch (op) {
        .eq, .ne, .lt, .le, .gt, .ge => true,
        else => false,
    };
}

fn isPlace(c: anytype, e: E) bool {
    return switch (c.b.exprs[@backingInt(e)]) {
        .local, .field, .member, .index, .path => true,
        .unary => |x| x.op == .deref,
        else => false,
    };
}

/// Whether `e` still has an address after its expression: the place of a name, or one that a pointer leads to. A field
/// or an element is a part of what holds it, also where a method such as `Vec`'s `index` finds it.
fn hasAddress(c: anytype, start: E) bool {
    var e = start;
    while (true) {
        const i = @backingInt(e);
        switch (c.b.exprs[i]) {
            .local => return true,
            .path => return switch (c.resolution[i]) {
                .local => true,
                .item => |item| c.q.kind(item.def) == .static,
                else => false,
            },
            .unary => |x| return x.op == .deref,
            .field, .member, .index => {},
            else => return false,
        }
        const base = operator.beneath(c, e).?;
        for (c.changes.items[c.spans[@backingInt(base)].to..c.spans[i].to]) |change| {
            if (change.expr == base and change.adjustment.kind == .deref) return true;
        }
        e = base;
    }
}

pub fn place(c: anytype, e: E) !void {
    if (!isPlace(c, e)) return c.fault(e, .invalid_place, .err, .err);
}

fn element(hint: ?ty.Kind) ?T {
    return switch (hint orelse return null) {
        inline .array, .slice => |r| r.elem,
        else => null,
    };
}

fn arrayLength(ts: ty.Types, n: u32) !T {
    return ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
}

fn array(ts: ty.Types, elem: T, n: u32) !T {
    return ts.make(.{ .array = .{ .elem = elem, .len = try arrayLength(ts, n) } });
}

pub fn borrowedValue(c: anytype, e: E, target: ?T) anyerror!T {
    // A look parameter can be &T with the Text bound on T.
    if (comptime @hasField(@TypeOf(c.*), "choices")) {
        if (c.choices) |choices| if (choices.pending.contains(e)) return c.hinted(e, target);
    }
    const want: ?T = if (target) |t| switch (c.b.exprs[@backingInt(e)]) {
        .array, .repeat => if (c.ts.tag(t) == .adt and c.b.editionAt(c.b.expr_origins[@backingInt(e)]) == .blaze2027)
            t
        else if (element(c.ts.get(t))) |elem|
            try c.ts.make(.{ .slice = .{ .elem = elem } })
        else
            null,
        .closure => t,
        .lit,
        .path,
        .local,
        .unary,
        .binary,
        .assign,
        .assign_op,
        .assign_pat,
        .borrow,
        .cast,
        .call,
        .method,
        .field,
        .index,
        .if_,
        .let_,
        .match,
        .loop,
        .block,
        .const_block,
        .break_,
        .continue_,
        .return_,
        .become_,
        .pin_mut,
        .task_context,
        .suspend_,
        .yield_,
        .tuple,
        .struct_,
        .offset_of,
        .format,
        .asm_,
        .use_temp,
        .inline_for,
        .member,
        .downcast,
        .zero_sized,
        .err,
        => if (c.ts.tag(t) == .infer) null else try c.demand(t),
    } else null;
    return c.hinted(e, want);
}

pub fn infer(checker: anytype, expression: E, expected: ?T) anyerror!T {
    const hint = if (expected) |v| checker.ts.get(checker.table.shallow(v)) else null;
    switch (checker.b.exprs[@backingInt(expression)]) {
        .lit => |lit| return switch (lit) {
            .bool => .bool,
            .char => .prim(.char),
            .byte => .prim(.u8),
            .int => |x| if (x.width) |w|
                try checker.ts.make(.{ .arbitrary_int = .{ .value = .{ .bits = w.bits, .signed = w.signed } } })
            else if (x.suffix) |p|
                .prim(p)
            else
                try literals.convert(checker, expression, expected, .number) orelse try checker.fresh(.int),
            .float => |x| if (x.suffix) |p| .prim(p) else try checker.fresh(.float),
            .str => try literals.convert(checker, expression, expected, .text) orelse
                try reference(checker.ts, .prim(.str), .not),
            .byte_str => |s| blk: {
                const n = std.math.cast(u32, checker.q.text(s).len) orelse return error.ByteStringLength;
                break :blk try reference(checker.ts, try array(checker.ts, .prim(.u8), n), .not);
            },
            .c_str => blk: {
                const definition = checker.q.lang(.CStr) orelse return error.CStringLanguageItem;
                const pointee = try checker.q.typeOf(definition);
                if (checker.ts.tag(pointee) != .adt or checker.ts.flags(pointee).has_param) {
                    return error.CStringLanguageType;
                }
                break :blk try reference(checker.ts, pointee, .not);
            },
        },
        .unary => |x| {
            const child = checker.b.exprs[@backingInt(x.value)];
            if (x.op == .neg and
                child == .lit and
                child.lit == .int and
                child.lit.int.suffix == null and
                child.lit.int.width == null)
                if (try literals.convert(checker, expression, expected, .number)) |v| return v;
            const v = try calls.known(checker, try checker.hinted(x.value, if (x.op == .deref) null else expected));
            if (v == T.err) return v;
            if (x.op == .deref and operator.mutating(checker, expression)) try operator.mutateValue(checker, x.value);
            if (x.op == .deref) return switch (checker.ts.get(v)) {
                .ptr => |r| r.ty,
                .ref => |r| r.ty,
                .prim => checker.fault(expression, .not_dereferencable, v, .err),
                else => operator.contents(checker, v) orelse operator.unary(checker, expression, x, v),
            };
            if (x.op == .neg and
                checker.ts.tag(v) == .arbitrary_int and
                checker.b.exprs[@backingInt(x.value)] == .lit)
            {
                return v;
            }
            if (!builtin(checker.ts, v)) return operator.unary(checker, expression, x, v);
            return v;
        },
        inline .binary, .assign_op => |x, tag| {
            const assign = tag == .assign_op;
            if (assign and !isPlace(checker, x.lhs)) return checker.fault(x.lhs, .invalid_changed_place, .err, .err);
            const logical = x.op == .and_ or x.op == .or_;
            const lhs = try checker.expr(x.lhs, if (logical) .bool else null);
            const scalar = comparison(x.op) and
                checker.b.editionAt(checker.b.expr_origins[@backingInt(expression)]) == .blaze2027;
            const l = try calls.known(checker, lhs);
            const left = if (scalar) try operator.compared(checker, x.lhs, l) else l;
            // A raw pointer compares only with its own type, to which the right side then coerces.
            const same = comparison(x.op) and (checker.ts.tag(left) == .ptr or omitted(checker.b, x.rhs));
            const want: ?T = if (logical)
                .bool
            else if (same)
                left
            else if (left == T.err or builtin(checker.ts, left))
                null
            else
                try operator.takes(checker, x.op, assign, left);
            const r = try calls.known(checker, try checker.expr(x.rhs, want));
            const right = if (scalar) try operator.compared(checker, x.rhs, r) else r;
            if (left == T.err or right == T.err) {
                return if (assign) .unit else if (logical or comparison(x.op)) .bool else .err;
            }
            // The library's impl for raw pointers compares them with this same operator.
            const raw = comparison(x.op) and checker.ts.tag(left) == .ptr and checker.ts.tag(right) == .ptr;
            // An operand that ends the function is a `bool` too.
            if (logical and (left == T.never or right == T.never)) {
                for ([_]T{ left, right }) |t| {
                    if (t != T.never and !try eq(&checker.table, t, .bool)) {
                        return checker.fault(expression, .mismatched_types, t, .bool);
                    }
                }
                return .bool;
            }
            if (!raw and (!builtin(checker.ts, left) or !builtin(checker.ts, right))) {
                const out = try operator.binary(checker, expression, x, left, right, assign);
                if (!assign and !comparison(x.op)) try throughReference(checker, expression, x.op, left, right, out);
                return out;
            }
            if (x.op != .shl and x.op != .shr and !try eq(&checker.table, left, right)) {
                const kinds = .{ number(checker.ts, left), number(checker.ts, right) };
                // On two integers or two floats the operator is the built-in one, whose sides agree.
                if (logical or comparison(x.op) or (kinds[0] != null and kinds[0] == kinds[1])) {
                    return checker.fault(expression, .mismatched_types, right, left);
                }
                if (!takes(x.op, operandClass(checker.ts, left))) {
                    return checker.fault(expression, if (assign) .assigned_operand else .invalid_operand, left, right);
                }
                // Core has the operator for this type and for references to it, so rustc names the missing impl.
                const tr = operator.traitOf(checker.q, operator.of(x.op, assign).trait) orelse
                    return checker.fault(expression, .mismatched_types, right, left);
                return checker.fault(
                    expression,
                    .unsatisfied_bound,
                    try operator.between(checker, tr, left, right),
                    .err,
                );
            }
            return if (assign) .unit else if (comparison(x.op)) .bool else left;
        },
        .assign => |x| {
            try place(checker, x.lhs);
            // `*m.lock().unwrap() = Some(Box::new(f))`: only a goal says what the guard points at.
            _ = try checker.expr(x.rhs, try calls.known(checker, try checker.expr(x.lhs, null)));
            return .unit;
        },
        .borrow => |x| {
            // Borrowing is no coercion site, but what is expected behind the reference is a hint: `&(k, v)` for a `&(&str,
            // u8)` coerces `k`. No value has an unsized type; an array takes the elements of one, a closure its call.
            const known = if (expected) |v| checker.ts.get(try calls.known(checker, v)) else null;
            const target: ?T = if (known) |k| switch (k) {
                // `map.get(&(k, v))`: only the bound on the map's key says what the tuple holds.
                inline .ref, .ptr => |r| try calls.known(checker, r.ty),
                else => null,
            } else null;
            const v = try borrowedValue(checker, x.value, target);
            if (x.raw) {
                if (!hasAddress(checker, x.value)) return checker.fault(x.value, .invalid_raw_place, .err, .err);
                return pointer(checker.ts, v, x.mutability);
            }
            return reference(checker.ts, v, x.mutability);
        },
        .tuple => |r| {
            const xs = checker.b.list(r);
            const args = try checker.a.alloc(ty.Arg, xs.len);
            const known = if (expected != null and hint.? != .tuple)
                checker.ts.get(try calls.known(checker, expected.?))
            else
                hint;
            const hints: []const ty.Arg = if (known != null and known.? == .tuple and known.?.tuple.names == r.labels)
                checker.ts.items(known.?.tuple.elems)
            else
                &.{};
            for (xs, args, 0..) |child, *arg, i| {
                arg.* = .of(.ty, try checker.expr(child, if (hints.len == xs.len) hints[i].term() else null));
            }
            const actual = try checker.ts.make(.{ .tuple = .{
                .elems = try checker.ts.list(args),
                .names = r.labels,
            } });
            if (r.labels != .empty and
                known != null and
                known.? == .tuple and
                known.?.tuple.names != .empty and
                known.?.tuple.names != r.labels)
                return checker.fault(expression, .mismatched_types, actual, try calls.known(checker, expected.?));
            return actual;
        },
        .array => |r| {
            const children = checker.b.list(r);
            const resolved = if (expected) |v| try calls.known(checker, v) else null;
            const known = if (resolved) |v| checker.ts.get(v) else null;
            if (known != null and (known.? == .adt or known.? == .ref)) {
                const len = try arrayLength(checker.ts, r.len);
                if (try literals.convert(checker, expression, resolved, .{ .list = len })) |v| return v;
            }
            if (element(known)) |expected_elem| {
                // An unbound element variable is the destination of the whole join, as for `if` and `match`.
                const elem = try calls.known(checker, expected_elem);
                const k = checker.ts.get(elem);
                if (k != .infer or k.infer.kind != .general) {
                    for (children) |child| _ = try checker.expr(child, elem);
                    return array(checker.ts, elem, r.len);
                }
            }
            var elem: Join = .{ .ty = if (r.len == 0) try checker.fresh(.general) else .never };
            // The first element's type is the hint for the others: `[(1, x as &dyn D), (2, &y)]`.
            var first: ?T = null;
            for (children) |child| {
                const t = try checker.hinted(child, first);
                if (first == null and t != T.never) first = t;
                try elem.add(checker, child, t);
            }
            if (elem.ty == T.never) elem.ty = try checker.fresh(.general);
            const target = try checker.table.resolve(elem.ty);
            for (children) |child| {
                const actual = checker.expr_ty[@backingInt(child)];
                if (try checker.table.resolve(actual) != target) _ = try coerce(checker, child, actual, elem.ty);
            }
            return array(checker.ts, elem.ty, r.len);
        },
        .member => |x| return @import("comptime.zig").member(checker, expression, x),
        .field => |x| {
            const base = try checker.expr(x.value, null);
            return if (base == T.err) base else operator.field(checker, expression, x, base);
        },
        .index => |x| {
            const base = try checker.expr(x.value, null);
            const at = try checker.expr(x.index, null);
            return if (base == T.err or at == T.err) .err else operator.index(checker, expression, x, base, at);
        },
        .use_temp => |child| {
            if (checker.b.passed(child)) |mark| switch (mark) {
                .iterated, .changed => return @import("passing.zig").iteration(checker, child, mark == .changed),
                .argument => {},
            };
            return checker.part(child, expected, try checker.demand(expected));
        },
        .assign_pat => return error.DestructuringAssignment,
        .const_block => |definition| return checker.anonymous(definition, try checker.demand(expected)),
        .become_ => |x| {
            if (!checker.inFunction()) return checker.fault(expression, .return_outside_function, .err, .err);
            // A closure's frame is not its own to give away.
            if (checker.lambda.scope != null) return error.TailCall;
            switch (checker.b.exprs[@backingInt(x)]) {
                .call, .method => {},
                else => {
                    _ = try checker.expr(x, null);
                    return checker.fault(expression, .tail_call_operand, .err, .err);
                },
            }
            // The callee gives what the function gives. Code compares the two signatures, which must be the same.
            _ = try checker.expr(x, checker.output);
            return .never;
        },
        .pin_mut => |child| {
            const definition = checker.q.lang(.pin) orelse return error.MissingPin;
            if ((try checker.q.generics(definition)).count() != 1) return error.PinParameters;
            const borrow = try reference(checker.ts, try checker.expr(child, null), .mut);
            const args = try checker.ts.list(&.{.of(.ty, borrow)});
            try calls.bounds(checker, expression, definition, args);
            return checker.ts.make(.{ .adt = .{ .def = definition, .args = args } });
        },
        .task_context => {
            const state = checker.suspension orelse return error.AwaitOutsideAsync;
            if (state.kind != .future and state.kind != .async_gen) return error.AwaitOutsideAsync;
            const definition = checker.q.lang(.Context) orelse return error.MissingTaskContext;
            for ((try checker.q.generics(definition)).own) |p| {
                if (p.sort != .region) return error.TaskContextParameters;
            }
            const args = try calls.freshArgs(checker, definition);
            return reference(checker.ts, try checker.ts.make(.{ .adt = .{ .def = definition, .args = args } }), .mut);
        },
        .yield_, .suspend_, .inline_for, .downcast, .zero_sized => return error.BodyExpressionDispatch,
        .closure => return error.BodyExpressionDispatch,
        .repeat => |x| {
            const place_ = checker.q.column(x.len, .place);
            const inferred = checker.q.node(x.len) == .expr_infer;
            if (!inferred) _ = try checker.anonymous(x.len, .usize);
            const raw = if (inferred) try checker.table.fresh(.const_, .general) else blk: {
                const saved = checker.q.expansion;
                defer checker.q.expansion = saved;
                checker.q.expansion = .{
                    .owner = checker.b.owner,
                    .depth = checker.q.stack.items.len,
                    .buffer = place_.buffer,
                };
                var context: @import("../../items/context.zig").Context = .{};
                break :blk try @import("../../items/lower.zig").constant(
                    checker.q,
                    checker.b.owner,
                    &context,
                    place_.node,
                    .usize,
                );
            };
            const len = try @import("opaque.zig").declared(checker, raw);
            if (try literals.convert(checker, expression, expected, .{ .list = len })) |v| return v;
            const elem = try checker.expr(x.value, element(hint));
            return checker.ts.make(.{ .array = .{ .elem = elem, .len = len } });
        },
        .struct_ => return error.RecordConstruction,
        .offset_of => |x| return @import("builtin.zig").offset(checker, expression, x),
        .format => |x| return @import("builtin.zig").format(checker, x),
        .asm_ => |x| return @import("builtin.zig").assembly(checker, x),
        .err => return error.LoweringFault,
        .local,
        .path,
        .call,
        .method,
        .cast,
        .block,
        .if_,
        .let_,
        .match,
        .loop,
        .break_,
        .continue_,
        .return_,
        => return error.BodyExpressionDispatch,
    }
}

const Class = enum { signed, unsigned, float, bool, char, other };

pub fn class(ts: ty.Types, v: T) Class {
    const k = ts.get(v);
    if (k != .prim) return .other;
    return switch (k.prim) {
        .i8, .i16, .i32, .i64, .i128, .isize => .signed,
        .u8, .u16, .u32, .u64, .u128, .usize => .unsigned,
        .f16, .f32, .f64, .f128 => .float,
        .bool => .bool,
        .char => .char,
        .str, .never => .other,
    };
}

// `as` treats every width alike. An operator on an arbitrary width is core's impl, so `class` leaves those out.
/// A number written in a cast has the type of the target, so `0xffff_ffff_ff as u64` keeps its bits and `0x1b as char`
/// is a `u8`.
pub fn castLiteral(c: anytype, value: E, from: T, target: T) !void {
    const own = c.ts.get(c.table.shallow(from));
    if (own != .infer or own.infer.kind == .general) return;
    var e = value;
    while (true) switch (c.b.exprs[@backingInt(e)]) {
        .lit => break,
        .unary => |x| if (x.op == .deref) return else {
            e = x.value;
        },
        .block => |x| e = x.tail.unwrap() orelse return,
        else => return,
    };
    const to = c.table.shallow(target);
    const k = castClass(c.ts, to);
    const pointer_like = switch (c.ts.get(to)) {
        .ptr, .fn_ptr, .fn_def => true,
        else => false,
    };
    const written: T = if (own.infer.kind == .float)
        (if (k == .float) to else return)
    else if (integer(k))
        to
    else if (k == .char)
        .prim(.u8)
    else if (pointer_like)
        .usize
    else
        return;
    _ = try eq(&c.table, from, written);
}

fn castClass(ts: ty.Types, v: T) Class {
    const k = ts.get(v);
    return if (k != .arbitrary_int) class(ts, v) else if (k.arbitrary_int.value.signed) .signed else .unsigned;
}

pub fn integer(k: Class) bool {
    return k == .signed or k == .unsigned;
}

fn numeric(k: Class) bool {
    return integer(k) or k == .float;
}

pub fn thin(ts: ty.Types, pointee: T) bool {
    return switch (ts.get(pointee)) {
        .prim => |p| p != .str,
        .ref, .ptr, .array, .fn_ptr, .fn_def => true,
        .tuple => |v| ts.items(v.elems).len == 0,
        else => false,
    };
}

fn lengthMetadata(ts: ty.Types, v: T) bool {
    return ts.tag(v) == .slice or v == T.prim(.str);
}

fn enumCast(c: anytype, d: @import("../../ids.zig").Def) !bool {
    if (c.castable.contains(d)) return true;
    const adt = try c.q.adt(d);
    if (adt.kind != .enum_) return false;
    for (adt.variants) |v| {
        if (v.fields.len != 0 or (v.shape != .unit and v.discriminant == .explicit)) return false;
    }
    if (c.q.lang(.drop)) |tr| {
        if (comptime @hasField(@TypeOf(c.q.*), "db")) if (!c.q.db.indexed) return error.MissingImplIndex;
        var it = c.q.implsOf(c.table.home, tr, .{ .def = d });
        while (it.next()) |imp| {
            const rule = try c.q.impl(imp);
            const self = c.ts.get(rule.self);
            if (self != .adt) return error.UnresolvedDestructor;
            if (self.adt.def == d) return error.CastEnumWithDestructor;
        }
    }
    try c.castable.put(c.a, d, {});
    return true;
}

pub fn knownThin(c: anytype, t: T) !bool {
    if (thin(c.ts, t)) return true;
    if (lengthMetadata(c.ts, t) or c.ts.tag(t) == .dynamic) return false;
    // Not `Sized`, and yet nothing stands beside its address.
    if (c.ts.tag(try metadataTail(c, t)) == .foreign) return true;
    const tr = c.q.lang(.sized) orelse return error.MissingSized;
    const solver = @import("../../types/solve/root.zig");
    var s = solver.Solver(@TypeOf(c.q)).init(c.q, &c.table, c.cache, try calls.environment(c));
    return switch ((try s.require(tr, t)).status) {
        .yes => true,
        .no => false,
        .ambiguous => error.UnknownPointerMetadata,
        .overflow => c.endless(.endless_goal, t),
    };
}

// A raw pointer to a dynamically sized struct carries the metadata of
// its final field, even through layers of transparent newtypes.
fn metadataTail(c: anytype, start: T) !T {
    var t = start;
    for (0..@import("../../recursion.zig").of(c.q)) |_| {
        switch (c.ts.get(t)) {
            .adt => |a| {
                const info = try c.q.adt(a.def);
                if (info.kind != .struct_) return t;
                const fields = info.variants[0].fields;
                if (fields.len == 0) return t;
                t = try calls.normalized(c, try fold.substErase(c.ts, try c.q.typeOf(fields[fields.len - 1]), a.args));
            },
            .tuple => |tup| {
                const fields = c.ts.items(tup.elems);
                if (fields.len == 0) return .unit;
                t = fields[fields.len - 1].term();
            },
            else => return t,
        }
    }
    return error.MetadataDepth;
}

// Nobody knows the metadata of a type that no value replaces, so it is only its own.
fn rigidMetadata(ts: ty.Types, t: T) bool {
    const tag = ts.tag(t);
    return tag == .param or tag == .alias;
}

fn pointerCast(c: anytype, a: T, b: T) !bool {
    const ts = c.ts;
    const x = ts.get(a);
    const y = ts.get(b);
    if (y == .ptr) {
        if (x == .ref) {
            if (x.ref.mutability != .mut and y.ptr.mutability == .mut) return false;
            if (x.ref.ty == y.ptr.ty) return true;
            const a_ref = ts.get(x.ref.ty);
            return a_ref == .array and a_ref.array.elem == y.ptr.ty;
        }
        if (x == .ptr) {
            if (x.ptr.ty == y.ptr.ty) return true;
            const dst = try metadataTail(c, y.ptr.ty);
            if (lengthMetadata(ts, dst)) return lengthMetadata(ts, try metadataTail(c, x.ptr.ty));
            switch (ts.tag(dst)) {
                .dynamic => {
                    const src = try metadataTail(c, x.ptr.ty);
                    if (src == dst) return true;
                    if (ts.tag(src) != .dynamic) return false;
                    const table = @import("../../types/solve/bounds.zig").table;
                    return try table(c.a, ts, ts.get(src).dynamic) == try table(c.a, ts, ts.get(dst).dynamic);
                },
                .param, .alias => if (try metadataTail(c, x.ptr.ty) == dst) return true,
                else => {},
            }
        }
        return (x == .ptr or integer(castClass(ts, a)) or x == .fn_ptr) and try knownThin(c, y.ptr.ty);
    }
    if (!integer(castClass(ts, b))) return false;
    return x == .fn_ptr or (x == .ptr and try knownThin(c, x.ptr.ty));
}

// A raw object pointer can also be a plain cast, which pointerCast judges.
fn pointerCoercion(c: anytype, left: ty.Kind, target: T) !bool {
    const from = if (left == .ptr) left.ptr.ty else left.ref.ty;
    if (from == target) return left == .ref;
    const src = c.ts.get(from);
    const dst = c.ts.get(target);
    if (dst == .slice) return src == .array and src.array.elem == dst.slice.elem;
    if (dst == .dynamic) {
        if (src != .dynamic or left == .ref) return true;
    } else if (src != .param or dst != .param) return false;
    return join.proves(c, .unsize, from, target);
}

fn validateCast(c: anytype, e: E, value: E) !void {
    const a = c.expr_ty[@backingInt(value)];
    const b = c.expr_ty[@backingInt(e)];
    if (a == b or @TypeOf(c.*).coerces(c.ts.get(b))) return;
    const from = castClass(c.ts, a);
    const to = castClass(c.ts, b);
    if (from != .other) switch (to) {
        .signed, .unsigned => return,
        .float => if (numeric(from)) return else return c.fault(e, .invalid_cast, a, b),
        .char => if (a == T.prim(.u8)) return else return c.fault(e, .cast_to_char, a, b),
        .bool => return c.fault(e, .cast_to_bool, a, b),
        .other => {},
    };

    const left = c.ts.get(a);
    const right = c.ts.get(b);
    if (left == .fn_def and (integer(to) or right == .ptr)) {
        if (!calls.addressed(c.q, left.fn_def.def)) return c.fault(e, .invalid_cast, a, b);
        if (right == .ptr and !try knownThin(c, right.ptr.ty)) return c.fault(e, .invalid_cast, a, b);
        try c.adjust(value, .reify_fn, try calls.pointer(c, left.fn_def.def, left.fn_def.args));
        return;
    }
    if ((left == .ptr or left == .ref) and right == .ptr) {
        const mut = if (left == .ptr) left.ptr.mutability else left.ref.mutability;
        if (try pointerCoercion(c, left, right.ptr.ty) and (mut == .mut or right.ptr.mutability == .not)) {
            // Both types are written back. A cast to an inferred
            // pointer can now select the same coercion as a let.
            _ = try coerce(c, value, a, b);
            try calls.solve(c, true);
            return;
        }
    }
    if (try pointerCast(c, a, b)) {
        if (left == .ptr and right == .ptr) {
            const start = try metadataTail(c, left.ptr.ty);
            const end = try metadataTail(c, right.ptr.ty);
            if (start != end and c.ts.tag(end) == .dynamic) {
                // A method of the trait can ask for the auto trait, and the table can hold it.
                const plain = try @import("../../types/solve/bounds.zig").table(
                    c.a,
                    c.ts,
                    c.ts.get(end).dynamic,
                ) == T.no_args;
                if (!plain and !try join.proves(c, .unsize, start, end)) return c.fault(e, .added_auto_trait, a, b);
            }
        }
        // `&mut [T; 2] as *mut T` lends the array as a pointer first.
        if (left == .ref and right == .ptr and left.ref.ty != right.ptr.ty) {
            try c.adjust(value, .{ .deref = null }, left.ref.ty);
            try c.adjust(
                value,
                .{ .borrow_raw = right.ptr.mutability },
                try pointer(c.ts, left.ref.ty, right.ptr.mutability),
            );
        }
        return;
    }
    if (left == .ref and (integer(to) or right == .ptr)) return c.fault(e, .invalid_cast, a, b);
    if (left == .adt and integer(to)) {
        if (try enumCast(c, left.adt.def)) return;
        return c.fault(e, .non_primitive_cast, a, b);
    }
    if ((left == .ptr and lengthMetadata(c.ts, left.ptr.ty) and integer(to)) or
        (right == .ptr and lengthMetadata(c.ts, right.ptr.ty) and integer(from)))
        return c.fault(e, .invalid_cast, a, b);
    if (left == .ptr and right == .ptr) {
        const end = try metadataTail(c, right.ptr.ty);
        const rigid = rigidMetadata(c.ts, end);
        if ((lengthMetadata(c.ts, end) or rigid) and try knownThin(c, left.ptr.ty))
            return c.fault(e, .thin_to_wide, a, b);
        const start = try metadataTail(c, left.ptr.ty);
        if (!start.isLocal() and !end.isLocal()) {
            const invalid = if (c.ts.tag(start) == .dynamic)
                c.ts.tag(end) == .dynamic
            else
                rigid or rigidMetadata(c.ts, start);
            if (invalid) return c.fault(e, .invalid_cast, a, b);
        }
    }
    return error.NonScalarCast;
}

pub fn validate(c: anytype) !void {
    for (c.b.exprs, 0..) |node, i| {
        const e: E = @fromBackingInt(@as(u32, @intCast(i)));
        switch (node) {
            .asm_ => |x| try @import("builtin.zig").validate(c, x),
            .repeat => |x| {
                const res = c.resolution[i];
                const input = if (res == .item)
                    c.ts.items(c.ts.get(try calls.signature(c, res.item.def, res.item.args)).sig.tys)[0].term()
                else
                    c.expr_ty[i];
                const arr = c.ts.get(input).array;
                const len = c.ts.get(arr.len);
                if (len == .ct_int and len.ct_int.w0 <= 1 and len.ct_int.w1 | len.ct_int.w2 | len.ct_int.w3 == 0) {
                    continue;
                }
                const j = @backingInt(x.value);
                if (c.b.exprs[j] == .const_block) continue;
                const r = c.resolution[j];
                if (r == .item and (c.q.kind(r.item.def) == .const_ or c.q.kind(r.item.def) == .assoc_const)) continue;
                if (!try @import("closure.zig").copied(c, arr.elem)) {
                    return c.fault(e, .unsatisfied_bound, .err, arr.elem);
                }
            },
            .cast => |x| try validateCast(c, e, x.value),
            .unary => |x| {
                if (c.resolution[i] == .item) continue;
                if (x.op == .deref) continue;
                const a = c.expr_ty[@backingInt(x.value)];
                const k = class(c.ts, a);
                if (k == .other and c.ts.tag(a) == .arbitrary_int) {
                    const operand = c.b.exprs[@backingInt(x.value)];
                    // Its range was checked with the sign, which core's `Neg` could not do.
                    if (x.op == .neg and operand == .lit) continue;
                    return error.GapLateIntegerOperator;
                }
                if (k == .other) return error.OverloadedUnary;
                if (x.op == .neg and (k == .signed or k == .float)) continue;
                if (x.op == .not and (integer(k) or k == .bool)) continue;
                return c.fault(e, .unary_operand, a, .err);
            },
            inline .binary, .assign_op => |x, tag| {
                if (c.resolution[i] == .item) continue;
                const a = c.expr_ty[@backingInt(x.lhs)];
                const b = c.expr_ty[@backingInt(x.rhs)];
                const k = class(c.ts, a);
                const rhs = class(c.ts, b);
                // The right side coerced to the pointer when it was checked: `b` is what it was before.
                if (comparison(x.op) and c.ts.tag(a) == .ptr) continue;
                // A reference that no impl compares was looked through (`operator.compared`), and its number was
                // checked there.
                if (comparison(x.op) and (c.ts.tag(a) == .ref or c.ts.tag(b) == .ref)) continue;
                if (x.op == .and_ or x.op == .or_) if (a == T.never or b == T.never) continue;
                if (k == .other or rhs == .other) return error.OverloadedBinary;
                if ((x.op == .shl or x.op == .shr) and takes(x.op, k) and !integer(rhs)) {
                    if (operator.traitOf(c.q, operator.of(x.op, tag == .assign_op).trait)) |tr|
                        return c.fault(e, .unsatisfied_bound, try operator.between(c, tr, a, b), .err);
                }
                if (!takes(x.op, k)) {
                    return c.fault(e, if (tag == .assign_op) .assigned_operand else .invalid_operand, a, b);
                }
            },
            else => {},
        }
    }
}

test "rust.body object unsizing requires both size and trait evidence" {
    const world = @import("../../types/solve/world.zig");
    const solve = @import("../../types/solve/root.zig");
    const infer_types = @import("../../types/infer.zig");
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    var q = world.World.init(a, ts);
    try q.setup();
    var cache: solve.Cache = .{};
    var ctx = struct {
        a: std.mem.Allocator,
        ts: ty.Types,
        q: *world.World,
        table: infer_types.Table,
        cache: *solve.Cache,
        env: ?T = .no_args,
        b: *const h.Body = undefined,
        pending: std.ArrayList(calls.Goal) = .empty,
    }{ .a = a, .ts = ts, .q = &q, .table = .init(a, ts, null), .cache = &cache };
    var solver = solve.Solver(*world.World).init(&q, &ctx.table, &cache, .no_args);
    const target = try q.parse("dI");
    for ([_][]const u8{ "i", "b" }, 0..) |src, i| {
        try t.expect(try unsizes(&ctx, @fromBackingInt(0), try q.parse(src), target));
        const result = try solver.prove(ctx.pending.items[i].pred);
        if (i == 0) try t.expect(result.status == .yes) else try t.expect(result.status == .no);
    }
}

/// Whether a pointer to a function serves as another whose binder, safety or purity differs.
/// `for<'a> fn(&'a u8)` serves as `fn(&'static u8)`. Flow asks whether the binders allow it.
fn rebinds(c: anytype, from: @FieldType(ty.Kind, "fn_ptr"), to: @FieldType(ty.Kind, "fn_ptr"), reifying: bool) !bool {
    var sig = c.ts.get(try fold.erase(c.ts, from.sig)).sig;
    const wanted = c.ts.field(to.sig, .sig, .flags);
    if (wanted.pure and !sig.flags.pure and !reifying) return false;
    const widens = !sig.flags.is_unsafe and wanted.is_unsafe;
    if (!widens and sig.flags.pure == wanted.pure and from.regions == to.regions) return false;
    sig.flags.pure = wanted.pure;
    sig.flags.is_unsafe = sig.flags.is_unsafe or widens;
    return eq(&c.table, try c.ts.make(.{ .sig = sig }), try fold.erase(c.ts, to.sig));
}
