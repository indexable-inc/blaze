//! Version 2 of blaze_code_of. Read expressions before flow loses their boundaries.
const std = @import("std");
const Writer = std.Io.Writer;
const Queue = @import("mod.zig").Queue;
const names = @import("type_name.zig");
const Def = @import("../ids.zig").Def;
const T = @import("../types/ty.zig").Term;
const h = @import("../body/hir.zig");
const E = h.Expr;
const typed = @import("../body/typed.zig");
const stored = @import("../body/stored.zig");

const effect = @import("../effect.zig");
const effects = @import("effects/reach.zig");
const Filter = @import("../flow/effects.zig").Filter;

pub const Call = struct { def: Def, args: T, resolution: typed.Resolution, path: []const u8 };
const Quote = struct { text: []const u8, entries: []const Call = &.{} };

pub const Form = enum { typed, source, template, function_digest };

/// Hash the item tokens, independent of file names, offsets and target code.
pub fn functionDigest(queue: *Queue, def: Def) ![64]u8 {
    const place = queue.q.column(def, .place);
    const crate = queue.q.bodySource(def);
    if (crate.texts.getPtr(place.buffer)) |file| file.askPlaces();
    const view = crate.view(place.buffer);
    const span = try @import("../names/extent.zig").of(queue.scratch, crate.ast(place.buffer), view, place.node);
    const text = try @import("../names/builtin.zig").stringify(queue.scratch, view, span.first, span.end);
    var digest: [32]u8 = undefined;
    std.crypto.hash.Blake3.hash(text, &digest, .{});
    return std.fmt.bytesToHex(digest, .lower);
}

pub fn of(queue: *Queue, t: T, form: Form) anyerror![]const u8 {
    if (form == .typed) return (try encode(queue, t)).text;

    // The tokens survive a crate image even when the file bytes do not.
    if (queue.q.reads) |r| r.touch(.faulty);
    const kind = queue.ts.get(t);
    if (form == .function_digest) {
        if (kind != .fn_def or queue.q.kind(kind.fn_def.def) != .fn_ or queue.ts.items(kind.fn_def.args).len != 0) {
            return "";
        }
        return queue.scratch.dupe(u8, &try functionDigest(queue, kind.fn_def.def));
    }
    if (kind != .closure) return error.InvalidIntrinsic;
    const def = kind.closure.def;
    const place = queue.q.column(def, .place);
    const crate = queue.q.bodySource(def);
    const tree = crate.ast(place.buffer);
    const view = crate.view(place.buffer);
    // An implicit code closure points straight to the expression in the call.
    const body = if (tree.tag(place.node) == .expr_closure) tree.as(.expr_closure, place.node).body else place.node;
    const builtin = @import("../names/builtin.zig");
    if (form == .template) {
        if (tree.tag(body) != .lit) return error.InvalidIntrinsic;
        return builtin.decode(queue.scratch, view, @backingInt(tree.token(body)));
    }
    if (crate.texts.getPtr(place.buffer)) |file| file.askPlaces();
    return @import("../names/extent.zig").expressionText(queue.scratch, tree, view, body);
}

pub fn calls(queue: *Queue, t: T) anyerror![]const Call {
    return (try encode(queue, t)).entries;
}

fn row(w: *Writer, bits: effect.Row) !void {
    try w.writeAll(" (");
    var sep: []const u8 = "";
    for (std.enums.values(effect.Effect)) |e| {
        if (bits & effect.bit(e) == 0) continue;
        try w.writeAll(sep);
        try w.writeAll(effect.word(e));
        sep = " ";
    }
    try w.writeByte(')');
}

fn unknown(queue: *Queue, params: usize, why: []const u8) !Quote {
    var text: Writer.Allocating = .init(queue.scratch);
    const w = &text.writer;
    try w.print("(code 2 {d} (opaque \"{s}\"", .{ params, why });
    try row(w, effect.all);
    try w.writeAll("))");
    return .{ .text = text.written() };
}

fn encode(queue: *Queue, t: T) anyerror!Quote {
    return writeQuote(queue, t) catch |err| return if (err == error.WriteFailed) error.OutOfMemory else err;
}

fn writeQuote(queue: *Queue, t: T) anyerror!Quote {
    // Instance reuse records neither names nor the exact expression tree.
    if (queue.q.reads) |r| r.touch(.faulty);
    const kind = queue.ts.get(t);
    if (kind != .closure and kind != .coroutine_closure) return unknown(queue, 0, "not a closure");
    const def = if (kind == .closure) kind.closure.def else kind.coroutine_closure.def;
    var owner = def;
    while (queue.q.kind(owner) == .closure) owner = queue.q.parent(owner) orelse return error.GapClosureOwner;
    _ = queue.q.bodySource(owner);
    const kept = try stored.sound(queue.q, owner);
    const body = try kept.open(queue.scratch, .instances);
    const cl = for (body.h.exprs) |n| {
        if (n == .closure and n.closure.def == def) break n.closure;
    } else return unknown(queue, 0, "closure body");
    if (kind == .coroutine_closure or cl.kind != .closure)
        return unknown(queue, cl.params.len, "coroutine");
    const captures = for (body.t.closures) |record| {
        if (record.def == def) break record.captures;
    } else return unknown(queue, 0, "closure captures");
    var text: Writer.Allocating = .init(queue.scratch);
    var p: Encoder = .{
        .queue = queue,
        .w = &text.writer,
        .body = &body.h,
        .info = &body.t,
        .args = kind.closure.args,
        .def = def,
        .current = cl.body,
        .root = cl.body,
        .params = cl.params,
        .captures = captures,
        .types = try queue.layout.captures(t),
        .offsets = (try queue.layout.get(t)).offsets,
    };
    try p.write(cl);
    return .{ .text = text.written(), .entries = p.entries.items };
}

const Encoder = struct {
    queue: *Queue,
    w: *Writer,
    body: *const h.Body,
    info: *const typed.Typed,
    args: T,
    def: Def,
    current: E,
    root: E,
    entries: std.ArrayList(Call) = .empty,
    params: []const h.Param,
    captures: []const typed.Capture,
    types: []const T,
    offsets: []const u64,

    fn write(p: *Encoder, cl: *const h.Closure) anyerror!void {
        try p.w.print("(code 2 {d} ", .{p.params.len});
        try p.expr(cl.body, 0);
        try p.w.writeByte(')');
    }

    fn quoted(p: *Encoder, text: []const u8) !void {
        try p.w.writeByte('"');
        for (text) |c| switch (c) {
            '\\', '"' => try p.w.print("\\{c}", .{c}),
            '\n' => try p.w.writeAll("\\n"),
            0...9, 11...31, 127 => try p.w.print("\\u{{{x}}}", .{c}),
            else => try p.w.writeByte(c),
        };
        try p.w.writeByte('"');
    }

    fn opaqueRow(p: *Encoder) anyerror!effect.Row {
        if (p.current == p.root) return effects.instanceRow(p.queue, p.def, p.args);
        const a = p.queue.scratch;
        const b = p.body;
        var origins: Filter = .empty;
        var patterns: std.ArrayList(h.Pat) = .empty;
        var pending: std.ArrayList(E) = .empty;
        try pending.append(a, p.current);
        while (patterns.items.len != 0 or pending.items.len != 0) {
            if (patterns.pop()) |pat| {
                const i = @backingInt(pat);
                try origins.put(a, b.pat_origins[i], {});
                switch (b.pats[i]) {
                    .wild, .rest, .never => {},
                    .bind => |v| if (v.sub.unwrap()) |sub| try patterns.append(a, sub),
                    .path => |v| if (v.value.unwrap()) |x| try pending.append(a, x),
                    .value => |x| try pending.append(a, x),
                    .range => |v| {
                        if (v.start.unwrap()) |x| try pending.append(a, x);
                        if (v.end.unwrap()) |x| try pending.append(a, x);
                    },
                    .ref => |v| try patterns.append(a, v.pat),
                    .box, .deref => |v| try patterns.append(a, v),
                    .tuple, .slice, .or_ => |r| try patterns.appendSlice(a, b.list(r)),
                    .tuple_struct => |v| try patterns.appendSlice(a, b.list(v.elems)),
                    .struct_ => |v| for (b.list(v.fields)) |f| try patterns.append(a, f.pat),
                    .guard => |v| {
                        try patterns.append(a, v.pat);
                        try pending.append(a, v.cond);
                    },
                    .err => return effect.all,
                }
                continue;
            }
            const e = pending.pop().?;
            const i = @backingInt(e);
            try origins.put(a, b.expr_origins[i], {});
            switch (b.exprs[i]) {
                .lit,
                .path,
                .local,
                .continue_,
                .const_block,
                .offset_of,
                .zero_sized,
                .closure,
                .task_context,
                .suspend_,
                => {},
                .block => |x| {
                    for (b.list(x.stmts)) |s| switch (s) {
                        .item => {},
                        .expr => |v| try pending.append(a, v.value),
                        .let => |v| {
                            try patterns.append(a, v.pat);
                            if (v.init.unwrap()) |init| try pending.append(a, init);
                            if (v.else_.unwrap()) |other| try pending.append(a, other);
                        },
                    };
                    if (x.tail.unwrap()) |tail| try pending.append(a, tail);
                },
                inline .binary, .assign, .assign_op => |x| try pending.appendSlice(a, &.{ x.lhs, x.rhs }),
                inline .unary, .borrow, .cast, .field, .downcast, .repeat => |x| try pending.append(a, x.value),
                .index => |x| try pending.appendSlice(a, &.{ x.value, x.index }),
                .call => |x| {
                    try pending.append(a, x.callee);
                    try pending.appendSlice(a, b.list(x.args));
                },
                .method => |x| {
                    try pending.append(a, x.receiver);
                    try pending.appendSlice(a, b.list(x.args));
                },
                .if_ => |x| {
                    try pending.appendSlice(a, &.{ x.cond, x.then });
                    if (x.else_.unwrap()) |other| try pending.append(a, other);
                },
                .loop => |x| try pending.append(a, x.body),
                .break_ => |x| if (x.value.unwrap()) |v| try pending.append(a, v),
                .return_, .yield_ => |x| if (x.unwrap()) |v| try pending.append(a, v),
                .pin_mut, .become_, .use_temp => |x| try pending.append(a, x),
                .tuple, .array => |r| try pending.appendSlice(a, b.list(r)),
                .struct_ => |x| {
                    if (x.base == .value) try pending.append(a, x.base.value);
                    for (b.list(x.fields)) |f| try pending.append(a, f.value);
                },
                .format => |x| try pending.appendSlice(a, x.args),
                .match => |x| {
                    try pending.append(a, x.value);
                    for (b.list(x.arms)) |arm| {
                        try patterns.append(a, arm.pat);
                        if (arm.guard.unwrap()) |guard| try pending.append(a, guard);
                        try pending.append(a, arm.body);
                    }
                },
                .let_ => |x| {
                    try patterns.append(a, x.pat);
                    try pending.append(a, x.value);
                },
                .assign_pat => |x| {
                    try patterns.append(a, x.pat);
                    try pending.append(a, x.rhs);
                },
                .asm_, .inline_for, .member, .err => return effect.all,
            }
        }
        return effects.closureRow(p.queue, p.def, p.args, origins);
    }

    fn refuse(p: *Encoder, why: []const u8) !void {
        try p.w.writeAll("(opaque ");
        try p.quoted(why);
        try row(p.w, try p.opaqueRow());
        try p.w.writeByte(')');
    }

    fn path(p: *Encoder, d: Def) anyerror![]const u8 {
        var text: Writer.Allocating = .init(p.queue.scratch);
        var printer: names.Printer(*Queue) = .{
            .queue = p.queue,
            .ts = p.queue.ts,
            .w = &text.writer,
            .omit_arguments = true,
        };
        try printer.path(d, &.{});
        return text.written();
    }

    fn call(p: *Encoder, res: typed.Resolution, first: ?E, rest: []const E, depth: usize) anyerror!void {
        if (!try p.beginCall(res)) return;
        if (first) |e| try p.child(e, depth);
        for (rest) |e| try p.child(e, depth);
        try p.w.writeByte(')');
    }

    fn beginCall(p: *Encoder, res: typed.Resolution) anyerror!bool {
        if (res != .item) return p.refusedCall("indirect call");
        const q = p.queue.q;
        var d = res.item.def;
        if (q.kind(d) != .fn_ and q.kind(d) != .assoc_fn) return p.refusedCall("callable");
        if (q.parent(d)) |parent| {
            if (q.kind(parent) == .impl) {
                const implementation = try q.impl(parent);
                if (implementation.trait) |tr| {
                    d = for ((try q.trait(tr.def)).items) |decl| {
                        if (implementation.provides(q, decl) == d) break decl;
                    } else return p.refusedCall("trait method");
                }
            }
        }
        const name = try p.path(d);
        const args = try p.queue.normalized(res.item.args, p.args);
        const def = res.item.def;
        const bits = try effects.instanceRow(p.queue, def, args);
        try p.w.print("(call {d} ", .{p.entries.items.len});
        try p.quoted(name);
        try row(p.w, bits);
        try p.entries.append(p.queue.scratch, .{
            .def = def,
            .args = args,
            .path = name,
            .resolution = .{ .item = .{ .def = def, .args = args } },
        });
        return true;
    }

    fn refusedCall(p: *Encoder, why: []const u8) !bool {
        try p.refuse(why);
        return false;
    }

    fn child(p: *Encoder, e: E, depth: usize) anyerror!void {
        try p.w.writeByte(' ');
        try p.expr(e, depth);
    }

    fn expr(p: *Encoder, e: E, depth: usize) anyerror!void {
        const parent = p.current;
        p.current = e;
        defer p.current = parent;
        const count = p.entries.items.len;
        const start = p.w.end;
        p.adjusted(e, depth) catch |err| switch (err) {
            error.GapTypeNameConstant, error.GapTypeNamePattern, error.GapOpenInstance => {
                // The allocating writer keeps the whole prefix, even after growing.
                p.w.end = start;
                p.entries.shrinkRetainingCapacity(count);
                try p.refuse(@errorName(err));
            },
            else => return err,
        };
    }

    fn adjusted(p: *Encoder, e: E, depth: usize) anyerror!void {
        if (depth > 200) return p.refuse("too deep");
        const i = @backingInt(e);
        const adjustments = p.info.adjusts[p.info.adjust_at[i]..p.info.adjust_at[i + 1]];
        var n: usize = 0;
        for (adjustments) |a| switch (a.kind) {
            .borrow, .borrow_raw, .unsafe_fn, .mut_to_const_ptr, .never_to_any => {},
            .deref => |via| n += @intFromBool(via != null),
            .unsize, .reify_fn, .closure_fn, .convert => return p.refuse(@tagName(a.kind)),
        };
        if (depth + n > 200) return p.refuse("too deep");
        // The last adjustment is the outermost call and receives the first number.
        var j = adjustments.len;
        while (j != 0) {
            j -= 1;
            if (adjustments[j].kind != .deref) continue;
            const mut = adjustments[j].kind.deref orelse continue;
            const receiver = if (j == 0) p.info.expr_ty[i] else adjustments[j - 1].target;
            const def = try @import("../types/deref.zig").method(p.queue.ts, p.queue.q, mut);
            const args = try p.queue.ts.list(&.{.of(.ty, receiver)});
            if (!try p.beginCall(.{ .item = .{ .def = def, .args = args } })) return;
            try p.w.writeByte(' ');
        }
        try p.node(e, depth + n + 1);
        for (0..n) |_| try p.w.writeByte(')');
    }

    fn node(p: *Encoder, e: E, depth: usize) anyerror!void {
        const i = @backingInt(e);
        const res = p.info.resolution[i];
        const value = p.body.exprs[i];
        const w = p.w;
        switch (value) {
            .lit => |x| return p.literal(x, try p.queue.normalized(p.info.expr_ty[i], p.args)),
            .path, .local => {
                if (res == .item) return p.constant(res.item);
                if (res == .const_param) {
                    return p.scalar(try p.queue.normalized(res.const_param, p.args), "const parameter");
                }
                const local = if (value == .local)
                    value.local
                else if (res == .local)
                    res.local
                else
                    return p.refuse("path");
                for (p.params, 0..) |param, index| {
                    const pat = p.body.pats[@backingInt(param.pat)];
                    if (pat == .bind and
                        pat.bind.local == local and
                        pat.bind.sub.unwrap() == null and
                        !pat.bind.mode.by_ref)
                        return w.print("(arg {d})", .{index});
                }
                if (!try p.capture(e)) return p.refuse("parameter pattern");
                return;
            },
            .field => |x| {
                if (res != .field) return p.refuse("field");
                if (try p.capture(e)) return;
                try w.writeAll("(field ");
                try p.expr(x.value, depth);
                try w.writeByte(' ');
                try p.quoted(p.queue.q.text(x.name));
                try w.print(" {d}", .{res.field});
            },
            .borrow => |x| return p.expr(x.value, depth),
            .use_temp => |x| return p.expr(x, depth),
            .unary => |x| {
                if (x.op == .deref and res == .builtin) return p.expr(x.value, depth);
                if (res != .builtin) return p.call(res, x.value, &.{}, depth);
                if (x.op == .neg) {
                    const operand = p.body.exprs[@backingInt(x.value)];
                    if (operand == .lit and operand.lit == .int and operand.lit.int.negated) {
                        const t = try p.queue.normalized(p.info.expr_ty[i], p.args);
                        return w.print("(int {d} {s})", .{
                            try written(p, t, operand.lit.int.value, true),
                            try names.of(p.queue, t),
                        });
                    }
                }
                try w.print("({s}", .{@tagName(x.op)});
                try p.child(x.value, depth);
            },
            .binary => |x| {
                if (res != .builtin) return p.call(res, x.lhs, &.{x.rhs}, depth);
                const op: []const u8 = switch (x.op) {
                    .bit_and => "bitand",
                    .bit_or => "bitor",
                    .bit_xor => "bitxor",
                    .and_ => "and",
                    .or_ => "or",
                    .add, .sub, .mul, .div, .rem, .shl, .shr, .eq, .ne, .lt, .le, .gt, .ge => @tagName(x.op),
                };
                try w.print("({s}", .{op});
                try p.child(x.lhs, depth);
                try p.child(x.rhs, depth);
            },
            .if_ => |x| {
                const other = x.else_.unwrap() orelse return p.refuse("if without else");
                try w.writeAll("(if");
                try p.child(x.cond, depth);
                try p.child(x.then, depth);
                try p.child(other, depth);
            },
            .block => |x| {
                if (x.stmts.len != 0) return p.refuse("statements");
                return p.expr(x.tail.unwrap() orelse return p.refuse("empty block"), depth);
            },
            .call => |x| {
                // A computed callee can have effects of its own. A Fn bound
                // also needs the receiver and a tuple absent from the arguments.
                const callee = p.body.exprs[@backingInt(x.callee)];
                if (callee != .path and callee != .local) return p.refuse("computed callee");
                if (res == .item and p.queue.q.kind(res.item.def) == .assoc_fn) {
                    const ty = p.queue.ts.get(p.info.expr_ty[@backingInt(x.callee)]);
                    if (ty != .fn_def or ty.fn_def.def != res.item.def) return p.refuse("callable");
                }
                return p.call(res, null, p.body.list(x.args), depth);
            },
            .method => |x| return p.call(res, x.receiver, p.body.list(x.args), depth),
            .index => |x| return if (res == .item) p.call(res, x.value, &.{x.index}, depth) else p.refuse("index"),
            .assign,
            .assign_op,
            .assign_pat,
            .cast,
            .let_,
            .match,
            .loop,
            .const_block,
            .break_,
            .continue_,
            .return_,
            .become_,
            .pin_mut,
            .task_context,
            .suspend_,
            .yield_,
            .closure,
            .tuple,
            .array,
            .repeat,
            .struct_,
            .offset_of,
            .format,
            .asm_,
            .inline_for,
            .member,
            .downcast,
            .zero_sized,
            .err,
            => return p.refuse(@tagName(value)),
        }
        try w.writeByte(')');
    }

    // Match exactly the captured prefix. Recursive field printing retains every later field.
    // Built-in dereferences disappear from both paths.
    fn matches(p: *Encoder, e: E, cap: typed.Capture) bool {
        var at = e;
        var left = cap.path.len;
        for (0..201) |_| {
            while (left != 0 and cap.path[left - 1] == .deref) left -= 1;
            const i = @backingInt(at);
            const res = p.info.resolution[i];
            const n = p.body.exprs[i];
            if (n == .unary and n.unary.op == .deref and res == .builtin) {
                at = n.unary.value;
                continue;
            }
            if (left == 0) {
                return if (n == .local)
                    n.local == cap.local
                else
                    n == .path and res == .local and res.local == cap.local;
            }
            if (n != .field or res != .field or res.field != cap.path[left - 1].field.index) return false;
            left -= 1;
            at = n.field.value;
        }
        return false;
    }

    fn capture(p: *Encoder, e: E) anyerror!bool {
        for (p.captures, 0..) |cap, i| {
            if (!p.matches(e, cap)) continue;
            if (i >= p.types.len or i >= p.offsets.len) return error.InvalidCaptureType;
            const by_ref = cap.mode == .by_ref;
            const held = p.types[i];
            if (by_ref and p.queue.ts.tag(held) != .ref) return error.InvalidCaptureType;
            const name = try names.of(p.queue, if (by_ref) p.queue.ts.get(held).ref.ty else held);
            try p.w.print("(capture {d} {d} {s} ", .{ i, p.offsets[i], if (by_ref) "ref" else "val" });
            try p.quoted(name);
            try p.w.writeByte(')');
            return true;
        }
        return false;
    }

    /// The number that a written one stands for.
    fn written(p: *Encoder, t: T, magnitude: u128, negated: bool) !i130 {
        return (@import("../types/numbers.zig").integer(p.queue.ts, t) orelse return error.InvalidLiteralType).wrapped(
            magnitude,
            negated,
        );
    }

    fn literal(p: *Encoder, lit: h.Lit, t: T) anyerror!void {
        const w = p.w;
        switch (lit) {
            .int => |x| try w.print("(int {d} {s})", .{ try written(p, t, x.value, false), try names.of(p.queue, t) }),
            .byte => |x| try w.print("(int {d} u8)", .{x}),
            .bool => |x| try w.print("(bool {})", .{x}),
            .char => |x| try w.print("(char {d})", .{x}),
            .str => |x| {
                try w.writeAll("(str ");
                try p.quoted(p.queue.q.text(x));
                try w.writeByte(')');
            },
            .float => |x| {
                try w.writeAll("(float ");
                try p.quoted(p.queue.q.text(x.text));
                try w.print(" {s})", .{try names.of(p.queue, t)});
            },
            .byte_str, .c_str => try p.refuse(@tagName(lit)),
        }
    }

    fn constant(p: *Encoder, item: @FieldType(typed.Resolution, "item")) anyerror!void {
        const kind = p.queue.q.kind(item.def);
        const why = try p.path(item.def);
        if (kind != .const_ and kind != .assoc_const) return p.refuse(why);
        const args = try p.queue.normalized(item.args, p.args);
        switch (try p.queue.constant(item.def, args, null)) {
            .value => |v| try p.scalar(v, why),
            .cycle, .open, .fault => try p.refuse(why),
        }
    }

    fn floatValue(p: *Encoder, comptime F: type, bits: u128) !void {
        const raw: @Int(.unsigned, @bitSizeOf(F)) = @truncate(bits);
        try p.w.print("(float \"{d}\" {s})", .{ @as(F, @bitCast(raw)), @typeName(F) });
    }

    fn scalar(p: *Encoder, v: T, why: []const u8) anyerror!void {
        const ts = p.queue.ts;
        const k = ts.get(v);
        if (k == .ct_str) return p.literal(.{ .str = k.ct_str.text }, T.prim(.str));
        if (k != .ct_int) return p.refuse(why);
        const x = k.ct_int;
        const bits = @as(u128, x.w3) << 96 | @as(u128, x.w2) << 64 | @as(u128, x.w1) << 32 | x.w0;
        const t = x.ty;
        if (ts.tag(t) == .prim) switch (ts.get(t).prim) {
            .bool => return p.literal(.{ .bool = bits != 0 }, t),
            .char => return p.literal(.{ .char = @intCast(bits) }, t),
            .f16 => return p.floatValue(f16, bits),
            .f32 => return p.floatValue(f32, bits),
            .f64 => return p.floatValue(f64, bits),
            .f128 => return p.floatValue(f128, bits),
            .str, .never => return p.refuse(why),
            .i8, .i16, .i32, .i64, .i128, .isize, .u8, .u16, .u32, .u64, .u128, .usize => {},
        } else if (ts.tag(t) != .arbitrary_int) return p.refuse(why);
        const int = try @import("bits.zig").int(ts, t);
        if (int.signed) {
            const shift: u7 = @intCast(128 - int.bits);
            const number = @as(i128, @bitCast(bits << shift)) >> shift;
            return p.w.print("(int {d} {s})", .{ number, try names.of(p.queue, t) });
        }
        return p.w.print("(int {d} {s})", .{ bits, try names.of(p.queue, t) });
    }
};
