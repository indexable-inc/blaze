const std = @import("std");
const nesting = @import("../../nesting.zig");
const h = @import("../hir.zig");
const t = @import("../../syntax/tree.zig");
const ids = @import("../../ids.zig");
const defs = @import("../../names/defs.zig");
const Symbols = @import("../../symbols.zig").Symbols;
const I = t.Index;
const A = std.mem.Allocator;
const Place = defs.Place;
const E = h.Expr;
const P = h.Pat;

const mod = @import("mod.zig");
const reserve = mod.reserve;
const Error = mod.Error;
const lower = mod.lower;
const Lang = @import("../../types/query.zig").LangItem;
const math = std.math;

fn lang(b: anytype, item: Lang) Error!*const h.Path {
    return b.pathStore(.{ .base = .{ .lang = item }, .args = &.{}, .rest = &.{} });
}

fn call(b: anytype, i: I, item: Lang, v: E) Error!E {
    const start = try reserve(u32, b.a, &b.words, 1);
    b.words.items[start] = @backingInt(v);
    return b.push(i, .{ .call = .{
        .callee = try b.push(i, .{ .path = try lang(b, item) }),
        .args = .{ .start = start, .len = 1 },
    } });
}

fn variant(b: anytype, i: I, item: Lang, v: P) Error!P {
    const start = try reserve(u32, b.a, &b.words, 1);
    b.words.items[start] = @backingInt(v);
    return b.pushPat(i, .{ .tuple_struct = .{ .path = try lang(b, item), .elems = .{ .start = start, .len = 1 } } });
}

fn twoArms(b: anytype, yes: P, a: E, no: P, c: E) Error!h.Range(h.Arm) {
    const start = try reserve(h.Arm, b.a, &b.arms, 2);
    b.arms.items[start] = .{ .pat = yes, .guard = .none, .body = a };
    b.arms.items[start + 1] = .{ .pat = no, .guard = .none, .body = c };
    return .{ .start = start, .len = 2 };
}

const Temp = struct { pat_id: P, value: E };

fn temp(b: anytype, i: I, mutable: bool) Error!Temp {
    const l = try b.addLocal(i, .empty, .temp);
    return .{
        .pat_id = try b.pushPat(i, .{ .bind = .{ .local = l, .mode = .{ .is_mut = mutable }, .sub = .none } }),
        .value = try b.push(i, .{ .local = l }),
    };
}

pub fn isPattern(b: anytype, i: I, value: E, pat: P, look: h.Look) Error!h.Node {
    const yes = try b.push(i, .{ .lit = .{ .bool = true } });
    const no = try b.push(i, .{ .lit = .{ .bool = false } });
    return .{ .match = .{
        .value = value,
        .look = look,
        .arms = try twoArms(b, pat, yes, try b.pushPat(i, .wild), no),
        .source = .match,
    } };
}

pub fn question(b: anytype, i: I, value: I, other: I) Error!h.Node {
    return branch(b, i, try b.expr(value), other);
}

/// What an exit of a function that returns `T ! E` gives: the value `v`, or `()` where nothing is written.
///
/// It is the variant itself and not `Try::from_output`: the type is that enum by its definition, and a variant also
/// works in a `const fn` and for a type parameter.
pub fn succeed(b: anytype, i: I, v: ?E) Error!E {
    return call(b, i, .Ok, v orelse try b.push(i, .{ .tuple = .{} }));
}

/// `fail e`. The set of the function takes the error as it takes that of `return Err(e)`.
pub fn fail(b: anytype, i: I, value: I) Error!h.Node {
    return .{ .return_ = .of(try call(b, i, .Err, try b.expr(value))) };
}

/// `value else { Missing => 0 }?` is `match value { Ok(v) => v, Err(e) => match e { Missing => 0, rest => Err(rest)? }
/// }`. Without the `?` there is no last arm, so the others have to take every error.
pub fn handle(b: anytype, i: I, x: @FieldType(t.Node, "expr_handle")) Error!h.Node {
    const value = try b.expr(x.value);
    const success = try temp(b, i, false);
    const failure = try temp(b, i, false);
    const enabled = try b.active(x.arms);
    const count: u32 = @intCast(enabled.len + @backingInt(x.rest));
    const start = try reserve(h.Arm, b.a, &b.arms, count);
    for (enabled, start..) |n, j| {
        const arm = b.tree().as(.arm, n);
        const v: h.Arm = .{
            .pat = try b.pat(arm.pat, .{ .look = .moves }),
            .guard = if (arm.guard == .none) .none else .of(try b.expression(arm.guard, true)),
            .body = try b.expr(arm.body),
        };
        b.arms.items[j] = v;
    }
    if (x.rest == .yes) {
        const rest = try temp(b, i, false);
        const body = try b.push(i, try branch(b, i, try call(b, i, .Err, rest.value), .none));
        b.arms.items[start + count - 1] = .{ .pat = rest.pat_id, .guard = .none, .body = body };
    }
    const failed = try b.push(i, .{ .match = .{
        .value = failure.value,
        .arms = .{ .start = start, .len = count },
        .source = .match,
    } });
    const arms = try twoArms(
        b,
        try variant(b, i, .Ok, success.pat_id),
        success.value,
        try variant(b, i, .Err, failure.pat_id),
        failed,
    );
    return .{ .match = .{ .value = value, .arms = arms, .source = .match } };
}

/// `before(e)`: `e` runs when the function starts, in its own scope, and the condition reads what it gave.
pub fn before(b: anytype, i: I, value: I) Error!h.Node {
    const saved = b.enter(b.root);
    defer b.scope = saved;
    const v = try b.expr(value);
    const local = try b.addLocal(i, .empty, .temp);
    try b.befores.append(b.a, .{ .value = v, .local = local, .clause = b.clause });
    return .{ .local = local };
}

/// `start <= x && x < end`. An open end asks nothing.
pub fn within(b: anytype, i: I, binding: I, pat: I) Error!h.Node {
    const x = b.tree().as(.pat_range, pat);
    const local = if (binding == .none)
        b.answer.?
    else
        b.bindings.get(b.placeOf(binding)) orelse return error.PatternSyntax;
    const low = try b.endpoint(x.start);
    const high = try b.endpoint(x.end);
    const above: ?h.Node = if (low.unwrap()) |start|
        .{ .binary = .{ .op = .ge, .lhs = try b.push(i, try b.localUse(i, local)), .rhs = start } }
    else
        null;
    const below: ?h.Node = if (high.unwrap()) |end|
        .{ .binary = .{
            .op = if (x.kind == .half_open) .lt else .le,
            .lhs = try b.push(i, try b.localUse(i, local)),
            .rhs = end,
        } }
    else
        null;
    const first = above orelse return below orelse .{ .lit = .{ .bool = true } };
    const second = below orelse return first;
    return .{ .binary = .{ .op = .and_, .lhs = try b.push(i, first), .rhs = try b.push(i, second) } };
}

/// The condition of an `ensures` where the function returns `T ! E`: `match *out { Ok(result) => condition, _ => true
/// }`.
fn aboutValue(b: anytype, i: I, out: h.Local, result: h.Local, condition: I) Error!E {
    const place = try b.push(i, .{ .unary = .{ .op = .deref, .value = try b.push(i, .{ .local = out }) } });
    const name = try b.pushPat(i, .{ .bind = .{ .local = result, .mode = .{ .by_ref = true }, .sub = .none } });
    const yes = try b.push(i, .{ .lit = .{ .bool = true } });
    const arms = try twoArms(b, try variant(b, i, .Ok, name), try b.expr(condition), try b.pushPat(i, .wild), yes);
    return b.push(i, .{ .match = .{ .value = place, .arms = arms, .source = .match } });
}

/// Try::from_output(value?). Even inside a try block the residual leaves the function.
pub fn widenReturn(b: anytype, i: I, value: E) Error!E {
    const outer = b.scope.residual;
    defer b.scope.residual = outer;
    b.scope.residual = null;
    const output = try b.push(i, try branch(b, i, value, .none));
    return call(b, i, .from_output, output);
}

fn branch(b: anytype, i: I, value: E, other: I) Error!h.Node {
    const input = try call(b, i, .branch, value);
    const success = try temp(b, i, false);
    const failure: struct { pat: P, body: E } = if (other != .none)
        .{ .pat = try b.pushPat(i, .wild), .body = try b.expr(other) }
    else blk: {
        const residual = try temp(b, i, false);
        const converted = try traced(b, i, try call(b, i, .from_residual, residual.value));
        const ret = try b.push(
            i,
            if (b.scope.residual) |target|
                .{ .break_ = .{ .label = target, .value = .of(converted) } }
            else
                .{ .return_ = .of(converted) },
        );
        break :blk .{ .pat = residual.pat_id, .body = ret };
    };
    const arms = try twoArms(
        b,
        try variant(b, i, .Continue, success.pat_id),
        success.value,
        try variant(b, i, .Break, failure.pat),
        failure.body,
    );
    return .{ .match = .{ .value = input, .arms = arms, .source = .question } };
}

/// A crate can attach a frame to its result after conversion. A tracked
/// hook receives the question mark's location through the ordinary call ABI.
/// The destination can carry a trace even when the source cannot.
fn traced(b: anytype, i: I, value: E) Error!E {
    if (comptime @TypeOf(b.names.*) != @import("../../names/crate.zig").Crate) return value;
    if (b.trace_residual == null) {
        b.trace_residual = ids.Def.none;
        for (b.names.diagnosticItems()) |item| {
            if (std.mem.eql(u8, b.names.text(item.name), "blaze_trace_residual")) {
                b.trace_residual = item.def;
                break;
            }
        }
    }
    const hook = b.trace_residual.?;
    if (hook == ids.Def.none) return value;
    const path = try b.pathStore(.{ .base = .{ .res = .{ .def = hook } }, .args = &.{}, .rest = &.{} });
    const callee = try b.push(i, .{ .path = path });
    const name = try b.push(i, .{ .lit = .{ .str = b.function_name } });
    const start = try reserve(u32, b.a, &b.words, 2);
    b.words.items[start] = @backingInt(value);
    b.words.items[start + 1] = @backingInt(name);
    return b.push(i, .{ .call = .{ .callee = callee, .args = .{ .start = start, .len = 2 } } });
}

pub fn tryBlock(b: anytype, i: I, x: @FieldType(t.Node, "block")) Error!E {
    const outer = b.scope.residual;
    defer b.scope.residual = outer;
    const target = try b.push(i, .err);
    b.scope.residual = target;
    const inner = try b.statements(i, x);
    const value = try call(b, i, .from_output, inner);
    b.exprs.items[@backingInt(target)] = .{ .block = .{
        .stmts = .{},
        .tail = .of(value),
        .is_unsafe = false,
        .labelled = true,
    } };
    return target;
}

pub fn forLoop(b: anytype, i: I, x: @FieldType(t.Node, "expr_for")) Error!h.Node {
    if (x.kind == .await) return b.unsupported(i, error.ForAwait);
    const input = try call(b, i, .into_iter, try b.push(i, .{ .use_temp = try b.iterable(i, x.iter) }));
    const iter = try temp(b, i, true);
    const id = try b.push(i, .err);
    if (x.label != .none) try b.labels.put(b.a, b.placeOf(i), id);
    const old = b.scope.target;
    b.scope.target = id;
    defer b.scope.target = old;
    const next = try call(
        b,
        i,
        .next,
        try b.push(i, .{ .borrow = .{ .value = iter.value, .raw = false, .mutability = .mut } }),
    );
    const yes = try variant(b, i, .Some, try b.pat(x.pat, .{}));
    const no = try b.pushPat(i, .{ .path = .{ .path = try lang(b, .None), .value = .none } });
    const exit = try b.push(i, .{ .break_ = .{ .label = id, .value = .none } });
    const arms = try twoArms(b, yes, try b.expr(x.body), no, exit);
    const body = try b.push(i, .{ .match = .{ .value = next, .arms = arms, .source = .for_ } });
    b.exprs.items[@backingInt(id)] = .{ .loop = .{ .body = body, .source = .for_ } };
    const start = try reserve(h.Arm, b.a, &b.arms, 1);
    b.arms.items[start] = .{ .pat = iter.pat_id, .guard = .none, .body = id };
    return .{ .match = .{ .value = input, .arms = .{ .start = start, .len = 1 }, .source = .for_ } };
}

pub fn rangeExpr(b: anytype, x: @FieldType(t.Node, "expr_range")) Error!h.Node {
    const left = x.start != .none;
    const right = x.end != .none;
    if (!right and x.kind == .closed) return error.RangeExpression;
    if (left and right and x.kind == .closed) {
        const args = try reserve(u32, b.a, &b.words, 2);
        const lo = try b.expr(x.start);
        const hi = try b.expr(x.end);
        b.words.items[args] = @backingInt(lo);
        b.words.items[args + 1] = @backingInt(hi);
        return .{ .call = .{
            .callee = try b.push(x.start, .{ .path = try lang(b, .range_inclusive_new) }),
            .args = .{ .start = args, .len = 2 },
        } };
    }
    const which: Lang = if (left)
        (if (right) .Range else .RangeFrom)
    else if (!right)
        .RangeFull
    else if (x.kind == .closed)
        .RangeToInclusive
    else
        .RangeTo;
    const len = @as(u32, @intFromBool(left)) + @intFromBool(right);
    const start = try reserve(h.FieldInit, b.a, &b.fields, len);
    if (left) {
        const v = try b.expr(x.start);
        const first = try b.symbols.intern("start");
        b.fields.items[start] = .{ .name = first, .value = v };
    }
    if (right) {
        const v = try b.expr(x.end);
        const last = try b.symbols.intern("end");
        b.fields.items[start + len - 1] = .{ .name = last, .value = v };
    }
    return .{ .struct_ = .{ .path = try lang(b, which), .fields = .{ .start = start, .len = len }, .base = .none } };
}

pub fn closure(b: anytype, i: I, x: @FieldType(t.Node, "expr_closure")) Error!h.Node {
    if (x.binder.len != 0) return b.unsupported(i, error.ClosureBinder);
    if (x.flags.is_static or x.flags.is_gen) return b.unsupported(i, error.ClosureFlags);
    const def = try b.child(i);
    const saved = b.enter(def);
    defer b.scope = saved;
    const moved = if (x.flags.is_async) try b.child(i) else null;
    if (moved == def) return error.MissingDefinition;
    if (x.flags.row) {
        const row = try b.addLocal(i, .empty, .param);
        b.scope.row = row;
        const params = try b.a.alloc(h.Param, 1);
        params[0] = .{
            .pat = try b.pushPat(i, .{ .bind = .{ .local = row, .mode = .{}, .sub = .none } }),
            .ty = .none,
        };
        return store(b, .{
            .def = def,
            .params = params,
            .ret = .none,
            .body = try b.expr(x.body),
            .by_move = false,
            .kind = .closure,
        });
    }
    if (x.flags.result) return ensured(b, i, def, x.body);
    const nodes = try b.active(x.params);
    const params = try b.a.alloc(std.meta.Child(@FieldType(h.Closure, "params")), nodes.len);
    const pats = try b.a.alloc(P, nodes.len);
    for (nodes, params, pats) |n, *out, *pat| {
        const p = b.tree().as(.param, n);
        pat.* = try b.pat(p.pat, .{ .param = true });
        out.ty = try b.optType(p.ty);
    }
    const deferred: h.Range(h.Stmt) = if (x.flags.is_async) try deferredParameters(b, pats, null, true) else .{};
    for (params, pats) |*out, pat| out.pat = pat;
    const ret = try b.optType(x.ret);
    b.scope.fails = b.tree().fails(x.ret) != null;
    const whole = try parameterBody(b, x.body, deferred);
    const body = if (b.scope.fails) try succeed(b, x.body, whole) else whole;
    return store(b, .{
        .def = def,
        .moved = moved,
        .params = params,
        .ret = ret,
        .body = body,
        .by_move = x.flags.is_move,
        .is_const = x.flags.is_const,
        .kind = if (x.flags.is_async) .async_closure else .closure,
    });
}

/// The closure of `ensures e`: `|result| e`, where the name stands for the value that the reference leads to.
fn ensured(b: anytype, i: I, def: ids.Def, condition: I) Error!h.Node {
    const name = @import("../../symbols.zig").known("result");
    const result = try b.addLocal(i, name, .param);
    b.locals.items[@backingInt(result)].through = true;
    try b.bindings.put(b.a, b.placeOf(i), result);
    b.answer = result;
    const out = if (b.success) try b.addLocal(i, .empty, .param) else result;
    const params = try b.a.alloc(h.Param, 1);
    params[0] = .{ .pat = try b.pushPat(i, .{ .bind = .{ .local = out, .mode = .{}, .sub = .none } }), .ty = .none };
    const body = if (b.success) try aboutValue(b, i, out, result, condition) else try b.expr(condition);
    return store(b, .{ .def = def, .params = params, .ret = .none, .body = body, .by_move = false, .kind = .closure });
}

pub fn store(b: anytype, data: h.Closure) Error!h.Node {
    if (b.closures.len == 0) b.closures = try b.a.alloc(h.Closure, 8);
    const c = &b.closures[0];
    b.closures = b.closures[1..];
    c.* = data;
    return .{ .closure = c };
}

// Even ignored arguments move into the future. Destructure only after
// entering its body, where the original bindings and drop scopes belong.
pub fn deferredParameters(b: anytype, params: []P, looks: ?[]const h.Look, is_async: bool) Error!h.Range(h.Stmt) {
    const start: u32 = @intCast(b.stmts.items.len);
    for (params, 0..) |*p, j| {
        const look = if (looks) |modes| modes[j] else h.Look.moves;
        if (look != .moves or (is_async and !b.simple(p.*))) try deferPattern(b, p, look);
    }
    return .{ .start = start, .len = @intCast(b.stmts.items.len - start) };
}

/// A function and a closure end the temporaries of their body before their
/// parameters. Keep that boundary when a pattern needs a binding statement.
pub fn parameterBody(b: anytype, body: I, deferred: h.Range(h.Stmt)) Error!E {
    const inner = try b.expr(body);
    if (deferred.len == 0) return inner;
    std.debug.assert(deferred.start < b.stmts.items.len);
    std.debug.assert(deferred.len <= b.stmts.items.len - deferred.start);
    return b.push(body, .{ .block = .{
        .stmts = deferred,
        .tail = .of(inner),
        .is_unsafe = false,
        .labelled = false,
        .parameter_scope = true,
    } });
}

fn deferPattern(b: anytype, p: *P, look: h.Look) Error!void {
    const origin = b.pat_origins.items[@backingInt(p.*)].place;
    const saved = b.buffer;
    defer b.buffer = saved;
    b.buffer = origin.buffer;
    const i = origin.node;
    const input = try b.addLocal(i, .empty, .param);
    b.locals.items[@backingInt(input)].through = look != .moves;
    const init = try b.push(i, try b.localUse(i, input));
    try b.stmts.append(b.a, .{ .let = .{ .pat = p.*, .look = look, .init = .of(init), .ty = .none, .else_ = .none } });
    p.* = try b.pushPat(i, .{ .bind = .{ .local = input, .mode = .{}, .sub = .none } });
}

pub fn coroutine(b: anytype, i: I, x: @FieldType(t.Node, "block")) Error!E {
    const kind: @FieldType(h.Closure, "kind") = switch (x.kind) {
        .async_, .async_move => .async_block,
        .gen, .gen_move => .gen_block,
        .async_gen, .async_gen_move => .async_gen_block,
        .const_, .unsafe_, .plain, .try_ => return error.ExpressionSyntax,
    };
    const def = b.child(i) catch |err| switch (err) {
        error.MissingDefinition => return error.CoroutineBlock,
        else => return err,
    };
    if (b.names.column(def, .kind) != .closure) return error.CoroutineBlock;
    const saved = b.enter(def);
    defer b.scope = saved;
    const body = try b.statements(i, x);
    return b.push(
        i,
        try store(b, .{
            .def = def,
            .params = &.{},
            .ret = .none,
            .body = body,
            .by_move = x.kind == .async_move or x.kind == .gen_move or x.kind == .async_gen_move,
            .kind = kind,
        }),
    );
}

pub fn literal(a: A, symbols: *Symbols, src: *const defs.Source, tok: t.Token) Error!h.Lit {
    const lexer = @import("../../syntax/lexer.zig");
    const tag = src.tokens.tags[@backingInt(tok)];
    const sym = src.tokens.text.at(@backingInt(tok));
    const raw = symbols.get(sym);
    switch (tag) {
        .kw_true, .kw_false => return .{ .bool = tag == .kw_true },
        .byte_lit => return .{ .byte = math.cast(u8, lexer.charValue(raw) orelse return error.InvalidLiteral) orelse
            return error.InvalidLiteral },
        .char_lit => return .{ .char = math.cast(u21, lexer.charValue(raw) orelse return error.InvalidLiteral) orelse
            return error.InvalidLiteral },
        .int_lit, .float_lit => {
            if (try @import("../../syntax/scale.zig").parse(raw)) |value|
                return .{ .int = .{ .value = value, .suffix = null } };
            const number = defs.number(raw, tag);
            const base = number.base;
            const end = number.end;
            const suffix = number.primitive;
            if (tag == .float_lit or (suffix != null and @tagName(suffix.?)[0] == 'f')) {
                // The text keeps no `_`, so equal numbers share one symbol and a number parser can read it.
                if (end == raw.len and std.mem.findScalar(u8, raw, '_') == null) {
                    return .{ .float = .{ .text = sym, .suffix = suffix } };
                }
                const text = try a.alloc(u8, end);
                defer a.free(text);
                var n: usize = 0;
                for (raw[0..end]) |ch| {
                    if (ch != '_') {
                        text[n] = ch;
                        n += 1;
                    }
                }
                return .{ .float = .{ .text = try symbols.intern(text[0..n]), .suffix = suffix } };
            }
            const width = number.width;
            var value: u128 = 0;
            var any = false;
            for (raw[if (base == 10) @as(usize, 0) else 2..end]) |ch| {
                if (ch == '_') continue;
                const d = std.fmt.charToDigit(ch, base) catch return error.InvalidLiteral;
                value = math.mul(u128, value, base) catch return error.InvalidLiteral;
                value = math.add(u128, value, d) catch return error.InvalidLiteral;
                any = true;
            }
            if (!any) return error.InvalidLiteral;
            return .{ .int = .{ .value = value, .suffix = suffix, .width = width } };
        },
        .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit, .c_str_lit, .raw_c_str_lit => {
            const bytes = try lexer.unescapeStringLit(a, raw, @fromBackingInt(@backingInt(tag)));
            const s = try symbols.intern(bytes);
            return switch (tag) {
                .str_lit, .raw_str_lit => .{ .str = s },
                .byte_str_lit, .raw_byte_str_lit => .{ .byte_str = s },
                else => .{ .c_str = s },
            };
        },
        else => return error.InvalidLiteral,
    }
}

pub const Fixture = struct {
    src: defs.Source,
    root: I,
    nested: []const I = &.{},
    const all = [_]ids.Def{ ids.Def.fromRaw(1), ids.Def.fromRaw(2) };

    pub fn sources(self: *const @This()) []const defs.Source {
        return @as(*const [1]defs.Source, @ptrCast(&self.src));
    }

    pub fn row(self: *const @This(), d: ids.Def) defs.Row {
        const index = d.raw();
        return .{
            .name = .empty,
            .kind = switch (index) {
                0 => .fn_,
                1 => .closure,
                else => .anon_const,
            },
            .place = .{ .node = if (index == 0) self.root else self.nested[index - 1], .buffer = @fromBackingInt(0) },
            .parent = if (index == 0) .none else ids.Def.fromRaw(index - 1),
            .vis = .public,
        };
    }

    pub fn column(
        self: *const @This(),
        d: ids.Def,
        comptime field: std.meta.FieldEnum(defs.Row),
    ) @FieldType(defs.Row, @tagName(field)) {
        return @field(self.row(d), @tagName(field));
    }

    pub fn children(self: *const @This(), d: ids.Def) []const ids.Def {
        return if (d.raw() >= self.nested.len) &.{} else all[d.raw()..][0..1];
    }

    pub fn path(_: *const @This(), _: Place) ?defs.Partial {
        return null;
    }

    pub fn expansion(_: *const @This(), _: Place) ?ids.Buffer {
        return null;
    }
};

test "rust.body loop and question sugar preserve origins and nested ranges" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const tokens = try @import("../../syntax/source.zig").lex(
        a,
        symbols,
        "fn f() { for _ in 0..3 { while true { break; } } (1?, 0xff_u8, true.g::<_, (bool, u8)>()) }",
        .rust2024,
    );
    const parsed = try @import("../../syntax/parse.zig").parseFull(a, &tokens);
    const tr = &parsed.tree;
    try testing.expectEqual(0, tr.faults().len);
    const names = Fixture{
        .src = .{ .tokens = tokens, .tree = tr.*, .from = .{ .file = "lower.rs" } },
        .root = tr.list(tr.as(.root, .none).items)[0],
    };
    const body = try lower(a, &names, ids.Def.fromRaw(0), symbols);
    try testing.expectEqual(body.exprs.len, body.expr_origins.len);
    try testing.expectEqual(body.pats.len, body.pat_origins.len);
    const block = body.exprs[@backingInt(body.value)].block;
    try testing.expectEqual(1, block.stmts.len);
    const outer = body.exprs[@backingInt(body.list(block.stmts)[0].expr.value)].match;
    try testing.expectEqual(h.MatchSource.for_, outer.source);
    try testing.expectEqual(h.LoopSource.for_, body.exprs[@backingInt(body.list(outer.arms)[0].body)].loop.source);
    const pair = body.list(body.exprs[@backingInt(block.tail.unwrap().?)].tuple);
    try testing.expectEqual(h.MatchSource.question, body.exprs[@backingInt(pair[0])].match.source);
    try testing.expectEqual(255, body.exprs[@backingInt(pair[1])].lit.int.value);
    const method = body.exprs[@backingInt(pair[2])].method;
    const generics = method.args_generic.?;
    try testing.expectEqual(0, generics.segment);
    try testing.expectEqual(2, generics.explicit.len);
    try testing.expect(generics.inferred_lifetimes);
    try testing.expect(generics.explicit[0] == .infer);
    const ty_node = generics.explicit[1].ty;
    const ty_origin = body.ty_nodes[@backingInt(ty_node)];
    try testing.expect(tr.tag(ty_origin.place.node) == .ty_tuple);
}

fn tail(tr: *const t.Tree, block: I) I {
    const stmts = tr.list(tr.as(.block, block).stmts);
    return tr.as(.stmt_expr, stmts[stmts.len - 1]).value;
}

test "rust.body coroutine frames own nested const definitions" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const Case = struct {
        source: []const u8,
        kind: @FieldType(h.Closure, "kind"),
        by_move: bool,
    };
    for ([_]Case{
        .{ .source = "fn f() { async move { const { 9 } } }", .kind = .async_block, .by_move = true },
        .{ .source = "fn f() { gen { const { 9 } } }", .kind = .gen_block, .by_move = false },
        .{ .source = "fn f() { (async gen move { const { 9 } }) }", .kind = .async_gen_block, .by_move = true },
    }) |case| {
        const tokens = try @import("../../syntax/source.zig").lex(a, symbols, case.source, .rust2024);
        const parsed = try @import("../../syntax/parse.zig").parseFull(a, &tokens);
        const tr = &parsed.tree;
        try testing.expectEqual(0, tr.faults().len);
        const root = tr.list(tr.as(.root, .none).items)[0];
        const outer_expr = tail(tr, tr.as(.item_fn, root).body);
        const frame = if (tr.tag(outer_expr) == .expr_paren) tr.as(.expr_paren, outer_expr).value else outer_expr;
        const nested = [_]I{ frame, tail(tr, frame) };
        var names = Fixture{
            .src = .{ .tokens = tokens, .tree = tr.*, .from = .{ .file = "lower.rs" } },
            .root = root,
        };
        const owner = ids.Def.fromRaw(0);
        try testing.expectError(error.CoroutineBlock, lower(a, &names, owner, symbols));
        names.nested = &nested;
        const body = try lower(a, &names, owner, symbols);
        const outside = body.exprs[@backingInt(body.value)].block.tail.unwrap().?;
        const c = body.exprs[@backingInt(outside)].closure;
        try testing.expectEqual(case.kind, c.kind);
        try testing.expectEqual(case.by_move, c.by_move);
        const inside = body.exprs[@backingInt(c.body)].block.tail.unwrap().?;
        const d = body.exprs[@backingInt(inside)].const_block;
        try testing.expectEqual(2, d.raw());
        const ct = try lower(a, &names, d, symbols);
        const value = ct.exprs[@backingInt(ct.value)].block.tail.unwrap().?;
        try testing.expectEqual(9, ct.exprs[@backingInt(value)].lit.int.value);
    }
}

pub fn awaitExpr(b: anytype, i: I, operand: I) Error!h.Node {
    const future = try call(b, i, .into_future, try b.expr(operand));
    const slot = try temp(b, i, true);
    const loop = try b.push(i, .err);
    const pin = try b.push(i, .{ .pin_mut = slot.value });
    const context = try b.push(i, .task_context);
    const args = try reserve(u32, b.a, &b.words, 2);
    b.words.items[args] = @backingInt(pin);
    b.words.items[args + 1] = @backingInt(context);
    const poll = try b.push(i, .{ .call = .{
        .callee = try b.push(i, .{ .path = try lang(b, .poll) }),
        .args = .{ .start = args, .len = 2 },
    } });
    const output = try temp(b, i, false);
    const ready = try variant(b, i, .Ready, output.pat_id);
    const pending = try b.pushPat(i, .{ .path = .{ .path = try lang(b, .Pending), .value = .none } });
    const exit = try b.push(i, .{ .break_ = .{ .label = loop, .value = .of(output.value) } });
    const arms = try twoArms(b, ready, exit, pending, try b.push(i, .{ .tuple = .{} }));
    const match = try b.push(i, .{ .match = .{ .value = poll, .arms = arms, .source = .await_ } });
    // What `poll` returned is gone before the coroutine suspends.
    const stmt = try reserve(h.Stmt, b.a, &b.stmts, 1);
    b.stmts.items[stmt] = .{ .expr = .{ .value = match, .semi = true } };
    const body = try b.push(i, .{ .block = .{
        .stmts = .{ .start = stmt, .len = 1 },
        .tail = .of(try b.push(i, .suspend_)),
        .is_unsafe = false,
        .labelled = false,
    } });
    b.exprs.items[@backingInt(loop)] = .{ .loop = .{ .body = body, .source = .loop } };
    const start = try reserve(h.Arm, b.a, &b.arms, 1);
    b.arms.items[start] = .{ .pat = slot.pat_id, .guard = .none, .body = loop };
    return .{ .match = .{ .value = future, .arms = .{ .start = start, .len = 1 }, .source = .await_ } };
}

// Evaluate the entire right side before touching any assignee. Each synthetic
// binding is consumed once, in source order, even when the places overlap.
pub fn assignment(b: anytype, x: @FieldType(t.Node, "expr_assign")) Error!h.Node {
    var lhs = x.lhs;
    // Each is inside of the one before.
    while (true) lhs = switch (b.tree().get(lhs)) {
        .expr_paren => |p| p.value,
        .expr_attrs => try b.attributed(lhs),
        else => break,
    };
    switch (b.tree().tag(lhs)) {
        .expr_tuple, .expr_array, .expr_infer, .expr_struct, .expr_call => {},
        .expr_path => if (!try constructor(b, b.tree().as(.expr_path, lhs).path))
            return .{ .assign = .{ .lhs = try b.expr(lhs), .rhs = try b.expr(x.rhs) } },
        else => return .{ .assign = .{ .lhs = try b.expr(lhs), .rhs = try b.expr(x.rhs) } },
    }
    const rhs = try b.expr(x.rhs);
    const mark = b.pending_stmts.items.len;
    defer b.pending_stmts.shrinkRetainingCapacity(mark);
    _ = try b.pending_stmts.addOne(b.a);
    const p = try assignee(b, lhs);
    b.pending_stmts.items[mark] = .{ .let = .{
        .pat = p,
        .ty = .none,
        .init = .of(rhs),
        .else_ = .none,
        .assigned = true,
    } };
    const list = b.pending_stmts.items[mark..];
    const start = try reserve(h.Stmt, b.a, &b.stmts, @intCast(list.len));
    @memcpy(b.stmts.items[start..], list);
    return .{ .block = .{
        .stmts = .{ .start = start, .len = @intCast(list.len) },
        .tail = .none,
        .is_unsafe = false,
        .labelled = false,
    } };
}

/// `None = x` asks whether `x` is `None`, as a pattern does. So does a member of a type such as `Self::None`, which
/// is found only when the type is known. No place is a member of a type.
fn constructor(b: anytype, path: I) Error!bool {
    if (b.omitted(path)) return false;
    const p = try b.lookup(path);
    return p.unresolved != 0 or switch (p.res) {
        .def => |d| b.names.column(d, .kind) == .constructor,
        .self_constructor => true,
        else => false,
    };
}

fn assignee(b: anytype, i: I) Error!P {
    if (b.depth >= nesting.limit) return error.BodyDepth;
    b.depth += 1;
    defer b.depth -= 1;
    const tr = b.tree();
    switch (tr.get(i)) {
        .expr_infer => return b.pushPat(i, .wild),
        .expr_paren => |x| return assignee(b, x.value),
        .expr_attrs => return assignee(b, try b.attributed(i)),
        .expr_path => |x| if (try constructor(b, x.path)) return b.pushPat(i, try b.unit(i, try b.named(x.path))),
        .expr_range => |x| if (x.start == .none and x.end == .none and x.kind != .closed) return b.pushPat(i, .rest),
        .expr_struct => |x| {
            if (x.base != .none) return error.AssignmentPattern;
            const fields = try b.active(x.fields);
            const start = try reserve(h.FieldPat, b.a, &b.pattern_fields, @intCast(fields.len));
            for (fields, start..) |n, j| {
                const f = tr.as(.expr_struct_field, n);
                const child = try assignee(b, f.value);
                b.pattern_fields.items[j] = .{ .name = b.text(f.name), .pat = child };
            }
            return b.pushPat(i, .{ .struct_ = .{
                .path = try b.path(x.path, try b.lookup(x.path)),
                .fields = .{ .start = start, .len = @intCast(fields.len) },
                .rest = x.rest == .yes,
            } });
        },
        inline .expr_tuple, .expr_array, .expr_call => |x, tag| {
            const nodes = try b.active(if (tag == .expr_call) x.args else x.elems);
            const start = try reserve(u32, b.a, &b.words, @intCast(nodes.len));
            for (nodes, start..) |n, j| {
                const child = try assignee(b, n);
                b.words.items[j] = @backingInt(child);
            }
            const elems: h.Range(P) = .{ .start = start, .len = @intCast(nodes.len) };
            if (tag == .expr_call) {
                if (tr.tag(x.callee) != .expr_path) return error.AssignmentPattern;
                const path = tr.as(.expr_path, x.callee).path;
                return b.pushPat(i, .{ .tuple_struct = .{
                    .path = try b.path(path, try b.lookup(path)),
                    .elems = elems,
                } });
            }
            return b.pushPat(i, if (tag == .expr_tuple) .{ .tuple = elems } else .{ .slice = elems });
        },
        else => {},
    }
    const v = try temp(b, i, false);
    const store_value = try b.push(i, .{ .assign = .{ .lhs = try b.expr(i), .rhs = v.value } });
    try b.pending_stmts.append(b.a, .{ .expr = .{ .value = store_value, .semi = true } });
    return v.pat_id;
}
