//! Build an ordinary closed function of (&F, A) from Program::TEXT.
const std = @import("std");
const Queue = @import("mod.zig").Queue;
const reach = @import("effects/reach.zig");
const quote = @import("quote.zig");
const effect = @import("../effect.zig");
const h = @import("../body/hir.zig");
const typed = @import("../body/typed.zig");
const ty = @import("../types/ty.zig");
const types = @import("../types/mod.zig");
const ids = @import("../ids.zig");
const flows = @import("../flow/mod.zig");
const T = ty.Term;
const E = h.Expr;
const List = std.ArrayList;
const Str = []const u8;
const fmt = std.fmt;

fn eq(a: Str, b: Str) bool {
    return std.mem.eql(u8, a, b);
}

const Reader = struct {
    text: Str,
    pos: usize = 0,
    a: std.mem.Allocator,
    why: Str = "",

    fn fail(r: *Reader, why: Str) anyerror {
        r.why = why;
        return error.BadCode;
    }

    fn take(r: *Reader, s: Str) bool {
        if (!std.mem.startsWith(u8, r.text[r.pos..], s)) return false;
        r.pos += s.len;
        return true;
    }

    fn expect(r: *Reader, s: Str) !void {
        if (!r.take(s)) return r.fail(try fmt.allocPrint(r.a, "expected '{s}'", .{s}));
    }

    fn atom(r: *Reader) !Str {
        const start = r.pos;
        while (r.pos < r.text.len) : (r.pos += 1) {
            const c = r.text[r.pos];
            if (c <= ' ' or c >= 127 or c == '(' or c == ')' or c == '"') break;
        }
        if (r.pos == start) return r.fail("expected word");
        return r.text[start..r.pos];
    }

    fn number(r: *Reader) !u128 {
        const start = r.pos;
        while (r.pos < r.text.len and std.ascii.isDigit(r.text[r.pos])) r.pos += 1;
        if (start == r.pos) return r.fail("expected decimal digits");
        return fmt.parseInt(u128, r.text[start..r.pos], 10) catch {
            r.pos = start;
            return r.fail("number too large");
        };
    }

    fn quoted(r: *Reader) !Str {
        try r.expect("\"");
        var out: List(u8) = .empty;
        var start = r.pos;
        while (r.pos < r.text.len) {
            const c = r.text[r.pos];
            if (c < ' ' or c == 127) return r.fail("unescaped control byte");
            r.pos += 1;
            if (c != '"' and c != '\\') continue;
            const part = r.text[start .. r.pos - 1];
            if (c == '"' and out.items.len == 0) return part;
            try out.appendSlice(r.a, part);
            if (c == '"') return out.items;
            if (r.pos == r.text.len) return r.fail("missing escape");
            const escape = r.text[r.pos];
            if (escape == 'u') {
                try r.expect("u{");
                const at = r.pos;
                while (r.pos < r.text.len and std.ascii.isHex(r.text[r.pos])) r.pos += 1;
                const cp = fmt.parseInt(u21, r.text[at..r.pos], 16) catch {
                    r.pos = at;
                    return r.fail("invalid Unicode escape");
                };
                var buf: [4]u8 = undefined;
                const n = std.unicode.utf8Encode(cp, &buf) catch {
                    r.pos = at;
                    return r.fail("invalid Unicode scalar");
                };
                try r.expect("}");
                try out.appendSlice(r.a, buf[0..n]);
            } else {
                if (escape != '\\' and escape != '"' and escape != 'n') return r.fail("unknown escape");
                try out.append(r.a, if (escape == 'n') '\n' else escape);
                r.pos += 1;
            }
            start = r.pos;
        }
        return r.fail("unterminated string");
    }

    // Validate the spelling only. Actual effects come from the selected instance.
    fn row(r: *Reader) !void {
        try r.expect("(");
        if (r.take(")")) return;
        var last: effect.Row = 0;
        while (true) {
            const at = r.pos;
            const e = std.meta.stringToEnum(effect.Effect, try r.atom()) orelse {
                r.pos = at;
                return r.fail("unknown effect");
            };
            if (effect.bit(e) <= last) {
                r.pos = at;
                return r.fail("duplicate or out-of-order effect");
            }
            last = effect.bit(e);
            if (r.take(")")) return;
            try r.expect(" ");
        }
    }
};
const Value = struct { e: E, t: T, pos: usize, place: bool = false };
const Builder = struct {
    queue: *Queue,
    ts: ty.Types,
    r: Reader,
    f: T,
    args: T,
    words: []const ty.Arg = &.{},
    calls: ?[]const quote.Call = null,
    captures: ?[]const typed.Capture = null,
    held: []const T = &.{},
    offsets: []const u64 = &.{},
    nodes: List(h.Node) = .empty,
    terms: List(T) = .empty,
    resolutions: List(typed.Resolution) = .empty,
    extra: List(u32) = .empty,

    fn bad(b: *Builder, pos: usize, why: Str) anyerror {
        b.r.pos = pos;
        return b.r.fail(why);
    }

    fn node(b: *Builder, pos: usize, n: h.Node, t: T, res: typed.Resolution) !Value {
        const a = b.r.a;
        const i = std.math.cast(u32, b.nodes.items.len) orelse return b.bad(pos, "too many expressions");
        try b.nodes.append(a, n);
        try b.terms.append(a, t);
        try b.resolutions.append(a, res);
        return .{ .e = @fromBackingInt(i), .t = t, .pos = pos };
    }

    fn capture(b: *Builder, pos: usize) !Value {
        if (b.captures == null) {
            if (b.ts.tag(b.f) != .closure) return b.bad(pos, "capture needs a closure");
            const def = b.ts.get(b.f).closure.def;
            var owner = def;
            while (b.queue.q.kind(owner) == .closure)
                owner = b.queue.q.parent(owner) orelse return b.bad(pos, "missing closure owner");
            const kept = try @import("../body/stored.zig").sound(b.queue.q, owner);
            const body = try kept.open(b.queue.scratch, .instances);
            b.captures = for (body.t.closures) |record| {
                if (record.def == def) break record.captures;
            } else return b.bad(pos, "missing closure captures");
            b.held = try b.queue.layout.captures(b.f);
            b.offsets = (try b.queue.layout.get(b.f)).offsets;
        }
        const captures = b.captures.?;
        const i = try b.index(pos, captures.len);
        if (i >= b.held.len or i >= b.offsets.len) return b.bad(pos, "missing capture layout");
        try b.r.expect(" ");
        if (try b.r.number() != b.offsets[i]) return b.bad(pos, "wrong capture offset");
        try b.r.expect(" ");
        const by_ref = captures[i].mode == .by_ref;
        if (!eq(try b.r.atom(), if (by_ref) "ref" else "val")) return b.bad(pos, "wrong capture mode");
        try b.r.expect(" ");
        const held = b.held[i];
        if (by_ref and b.ts.tag(held) != .ref) return b.bad(pos, "missing capture reference");
        const value_type = if (by_ref) b.ts.get(held).ref.ty else held;
        if (!eq(try b.r.quoted(), try @import("type_name.zig").of(b.queue, value_type))) {
            return b.bad(pos, "wrong capture type");
        }

        const closure = try b.deref(try b.local(pos, 0, try b.reference(b.f)));
        const slot = try b.field(closure, .empty, i, held, pos);
        return if (by_ref) try b.deref(slot) else slot;
    }

    fn literal(b: *Builder, pos: usize, op: Str) !Value {
        if (eq(op, "bool")) {
            const truth = try b.r.atom();
            if (!eq(truth, "true") and !eq(truth, "false")) return b.bad(pos, "invalid boolean");
            return b.node(pos, .{ .lit = .{ .bool = eq(truth, "true") } }, T.bool, .builtin);
        }
        if (eq(op, "char")) {
            const cp = try b.r.number();
            if (cp > 0x10ffff or (cp >= 0xd800 and cp <= 0xdfff)) return b.bad(pos, "invalid Unicode scalar");
            return b.node(pos, .{ .lit = .{ .char = @intCast(cp) } }, T.prim(.char), .builtin);
        }
        if (eq(op, "str")) {
            const sym = try b.queue.q.symbol(try b.r.quoted());
            const t = try b.ts.make(.{ .ref = .{ .ty = T.prim(.str), .region = .re_erased, .mutability = .not } });
            return b.node(pos, .{ .lit = .{ .str = sym } }, t, .builtin);
        }
        if (eq(op, "float")) {
            const text = try b.r.quoted();
            try b.r.expect(" ");
            const p = std.meta.stringToEnum(ty.Prim, try b.r.atom()) orelse return b.bad(pos, "unknown float type");
            if (p != .f16 and p != .f32 and p != .f64 and p != .f128) return b.bad(pos, "expected float type");
            _ = fmt.parseFloat(f64, text) catch return b.bad(pos, "invalid float");
            const sym = try b.queue.q.symbol(text);
            return b.node(pos, .{ .lit = .{ .float = .{ .text = sym, .suffix = p } } }, T.prim(p), .builtin);
        }
        if (!eq(op, "int")) return b.bad(pos, "unknown literal");
        const negative = b.r.take("-");
        const magnitude = try b.r.number();
        try b.r.expect(" ");
        const spelling = try b.r.atom();
        const suffix = std.meta.stringToEnum(ty.Prim, spelling);
        var lit: h.Lit = .{ .int = .{ .value = magnitude, .suffix = suffix, .negated = negative } };
        const t = if (suffix) |p| T.prim(p) else blk: {
            const res = @import("../names/defs.zig").integerName(spelling) orelse
                return b.bad(pos, "unknown integer type");
            const w = res.arbitrary_int;
            lit.int.width = w;
            break :blk try b.ts.make(.{ .arbitrary_int = .{ .value = .{ .bits = w.bits, .signed = w.signed } } });
        };
        const info = @import("bits.zig").int(b.ts, t) catch |err| {
            if (err == error.GapNonInteger) return b.bad(pos, "expected integer type");
            return err;
        };
        const high: u128 = @as(u128, 1) << @intCast(info.bits - 1);
        const largest = if (info.signed) high - @as(u128, @intFromBool(!negative)) else high | (high - 1);
        if ((negative and !info.signed) or magnitude > largest) return b.bad(pos, "integer out of range");
        const v = try b.node(pos, .{ .lit = lit }, t, .builtin);
        if (!negative) return v;
        return b.node(pos, .{ .unary = .{ .op = .neg, .value = v.e } }, t, .builtin);
    }

    fn of(queue: *Queue, g: []const ty.Arg) Builder {
        return .{
            .queue = queue,
            .ts = queue.ts,
            .f = g[0].term(),
            .args = g[2].term(),
            .r = .{ .text = "", .a = queue.scratch },
        };
    }

    fn local(b: *Builder, pos: usize, i: u32, t: T) !Value {
        const l: h.Local = @fromBackingInt(i);
        var v = try b.node(pos, .{ .local = l }, t, .{ .local = l });
        v.place = true;
        return v;
    }

    fn field(b: *Builder, v: Value, name: ids.Symbol, i: u32, t: T, pos: usize) !Value {
        var out = try b.node(pos, .{ .field = .{ .value = v.e, .name = name } }, t, .{ .field = i });
        out.place = true;
        return out;
    }

    fn deref(b: *Builder, v: Value) !Value {
        var out = try b.node(v.pos, .{ .unary = .{ .op = .deref, .value = v.e } }, b.ts.get(v.t).ref.ty, .builtin);
        out.place = true;
        return out;
    }

    fn base(b: *Builder, x: Value) !Value {
        var v = x;
        while (b.ts.tag(v.t) == .ref) v = try b.deref(v);
        return v;
    }

    fn read(b: *Builder, v: Value) !Value {
        if (!v.place) return v;
        var table = types.infer.Table.codegen(b.r.a, b.ts);
        defer table.deinit();
        var solver = types.solve.Solver(@TypeOf(b.queue.q)).init(b.queue.q, &table, &b.queue.solve_cache, T.no_args);
        const copy = b.queue.q.lang(.copy) orelse return error.GapCopyTrait;
        if ((try solver.prove(try solver.traitGoal(copy, try b.ts.list(&.{.of(.ty, v.t)})))).status != .yes) {
            return b.bad(v.pos, "place is not Copy");
        }
        return v;
    }

    fn fit(b: *Builder, x: Value, want: T) !Value {
        var v = x;
        while (v.t != want) {
            if (b.ts.tag(want) == .ref and b.ts.get(want).ref.mutability == .not and b.ts.get(want).ref.ty == v.t)
                return b.node(
                    v.pos,
                    .{ .borrow = .{ .raw = false, .mutability = .not, .value = v.e } },
                    want,
                    .builtin,
                );
            if (b.ts.tag(v.t) != .ref) return b.bad(x.pos, "type mismatch");
            v = try b.deref(v);
        }
        return b.read(v);
    }

    fn tuple(b: *Builder, t: T, pos: usize) ![]const ty.Arg {
        if (b.ts.tag(t) != .tuple) return b.bad(pos, "expected tuple");
        return b.ts.items(b.ts.get(t).tuple.elems);
    }

    fn index(b: *Builder, pos: usize, len: usize) !u32 {
        const n = try b.r.number();
        if (n >= len) return b.bad(pos, "index out of range");
        return @intCast(n);
    }

    fn reference(b: *Builder, t: T) !T {
        return b.ts.make(.{ .ref = .{ .region = .re_erased, .mutability = .not, .ty = t } });
    }

    fn project(b: *Builder, pos: usize, depth: usize) !Value {
        const v = try b.base(try b.expr(depth));
        try b.r.expect(" ");
        const name = try b.r.quoted();
        try b.r.expect(" ");
        const q = b.queue.q;
        if (b.ts.tag(v.t) == .tuple) {
            const fields = try b.tuple(v.t, pos);
            const i = try b.index(pos, fields.len);
            var buf: [10]u8 = undefined;
            if (!eq(name, try fmt.bufPrint(&buf, "{d}", .{i}))) return b.bad(pos, "tuple field mismatch");
            return b.field(v, try q.symbol(name), i, fields[i].term(), pos);
        }
        if (b.ts.tag(v.t) != .adt) return b.bad(pos, "expected struct");
        const adt = b.ts.get(v.t).adt;
        const info = try q.adt(adt.def);
        if (info.kind != .struct_) return b.bad(pos, "expected struct");
        const fields = info.variants[0].fields;
        const i = try b.index(pos, fields.len);
        const d = fields[i];
        if (!eq(q.text(q.name(d)), name)) return b.bad(pos, "field name mismatch");
        return b.field(v, q.name(d), i, try b.queue.normalized(try q.typeOf(d), adt.args), pos);
    }

    fn call(b: *Builder, pos: usize, depth: usize, word: bool) anyerror!Value {
        const q = b.queue.q;
        var res: typed.Resolution = undefined;
        var target: T = undefined;
        var receiver: ?Value = null;
        var sig: T = undefined;
        if (word) {
            const t = b.words[try b.index(pos, b.words.len)].term();
            if (b.ts.tag(t) == .closure) {
                if ((try b.queue.layout.captures(t)).len != 0) return b.bad(pos, "word needs captures");
                const c = b.ts.get(t).closure;
                const cl = try q.callable(c.def);
                sig = try b.queue.normalized(cl.signature.sig, c.args);
                target = try b.ts.make(.{ .fn_def = .{ .def = c.def, .args = c.args } });
                const value = try b.node(pos, .zero_sized, t, .builtin);
                receiver = if (cl.kind == .fn_once) value else blk: {
                    const mutability: ty.Mutability = if (cl.kind == .fn_mut) .mut else .not;
                    const ref = try b.ts.make(.{ .ref = .{ .ty = t, .mutability = mutability, .region = .re_erased } });
                    break :blk try b.node(
                        pos,
                        .{ .borrow = .{ .raw = false, .mutability = mutability, .value = value.e } },
                        ref,
                        .builtin,
                    );
                };
            } else if (b.ts.tag(t) == .fn_def) {
                target = t;
                const f = b.ts.get(t).fn_def;
                sig = try b.queue.normalized((try q.signature(f.def)).sig, f.args);
            } else return b.bad(pos, "word is not callable");
            const f = b.ts.get(target).fn_def;
            res = .{ .item = .{ .def = f.def, .args = f.args } };
        } else {
            if (b.calls == null) b.calls = try quote.calls(b.queue, b.f);
            const c = b.calls.?[try b.index(pos, b.calls.?.len)];
            try b.r.expect(" ");
            if (!eq(c.path, try b.r.quoted())) return b.bad(pos, "call path mismatch");
            try b.r.expect(" ");
            try b.r.row();
            target = try b.ts.make(.{ .fn_def = .{ .def = c.def, .args = c.args } });
            sig = try b.queue.normalized((try q.signature(c.def)).sig, c.args);
            res = c.resolution;
        }
        const shape = b.ts.get(sig).sig;
        if (shape.flags.is_unsafe or shape.flags.variadic) return b.bad(pos, "unsafe or variadic call");
        const params = b.ts.items(shape.tys);
        const n = params.len - 1;
        const start = b.extra.items.len;
        if (n > std.math.maxInt(u32) - start) return b.bad(pos, "too many arguments");
        try b.extra.resize(b.r.a, start + n);
        for (params[0..n], 0..) |param, i| {
            if (!b.r.take(" ")) return b.bad(pos, "missing argument");
            const v = try b.fit(try b.expr(depth), param.term());
            b.extra.items[start + i] = @backingInt(v.e);
        }
        if (b.r.take(" ")) return b.bad(pos, "extra argument");
        const callee = receiver orelse
            try b.node(pos, .{ .path = &.{ .base = .expected, .args = &.{}, .rest = &.{} } }, target, res);
        return b.node(
            pos,
            .{ .call = .{ .callee = callee.e, .args = .{ .start = @intCast(start), .len = @intCast(n) } } },
            params[n].term(),
            res,
        );
    }

    fn integer(t: T) bool {
        const p = ty.primOf(t) orelse return false;
        return @backingInt(p) >= @backingInt(ty.Prim.i8) and @backingInt(p) <= @backingInt(ty.Prim.usize);
    }

    fn floating(t: T) bool {
        return t == T.prim(.f16) or t == T.prim(.f32) or t == T.prim(.f64) or t == T.prim(.f128);
    }

    fn binary(b: *Builder, pos: usize, depth: usize, op: h.Op) anyerror!Value {
        const x = try b.read(try b.base(try b.expr(depth)));
        try b.r.expect(" ");
        const y = try b.read(try b.base(try b.expr(depth)));
        const int = integer(x.t) or b.ts.tag(x.t) == .arbitrary_int;
        const num = int or floating(x.t);
        const shift = op == .shl or op == .shr;
        if (!shift and x.t != y.t) return b.bad(pos, "operand type mismatch");
        const valid = switch (op) {
            .and_, .or_ => x.t == T.bool,
            .eq, .ne, .lt, .le, .gt, .ge => num or x.t == T.bool or x.t == T.prim(.char),
            .bit_and, .bit_or, .bit_xor => int or x.t == T.bool,
            .shl, .shr => int and (integer(y.t) or b.ts.tag(y.t) == .arbitrary_int),
            .add, .sub, .mul, .div, .rem => num,
        };
        if (!valid) return b.bad(pos, "invalid primitive operands");
        const result = switch (op) {
            .eq, .ne, .lt, .le, .gt, .ge, .and_, .or_ => T.bool,
            .add, .sub, .mul, .div, .rem, .bit_and, .bit_or, .bit_xor, .shl, .shr => x.t,
        };
        return b.node(pos, .{ .binary = .{ .op = op, .lhs = x.e, .rhs = y.e } }, result, .builtin);
    }

    fn expr(b: *Builder, depth: usize) anyerror!Value {
        const pos = b.r.pos;
        if (depth > 200) return b.r.fail("nesting exceeds 200");
        try b.r.expect("(");
        const op = try b.r.atom();
        try b.r.expect(" ");
        const v = try b.parse(pos, depth + 1, op);
        try b.r.expect(")");
        return v;
    }

    fn parse(b: *Builder, pos: usize, depth: usize, op: Str) anyerror!Value {
        if (eq(op, "arg")) {
            const fields = try b.tuple(b.args, pos);
            const i = try b.index(pos, fields.len);
            return b.field(try b.local(pos, 1, b.args), .empty, i, fields[i].term(), pos);
        }
        if (eq(op, "field")) return b.project(pos, depth);
        if (eq(op, "capture")) return b.capture(pos);
        if (eq(op, "call") or eq(op, "word")) return b.call(pos, depth, eq(op, "word"));
        if (eq(op, "opaque")) return b.bad(pos, "opaque expression");
        if (eq(op, "deref")) return b.bad(pos, "overloaded dereference needs numbered call");
        if (eq(op, "if")) {
            const cond = try b.fit(try b.expr(depth), T.bool);
            try b.r.expect(" ");
            const yes = try b.read(try b.expr(depth));
            try b.r.expect(" ");
            const no = try b.fit(try b.expr(depth), yes.t);
            return b.node(pos, .{ .if_ = .{ .cond = cond.e, .then = yes.e, .else_ = .of(no.e) } }, yes.t, .builtin);
        }
        if (eq(op, "not") or eq(op, "neg")) {
            const x = try b.read(try b.base(try b.expr(depth)));
            const int = integer(x.t) or b.ts.tag(x.t) == .arbitrary_int;
            if (eq(op, "not")) {
                if (!int and x.t != T.bool) return b.bad(pos, "invalid not");
                return b.node(pos, .{ .unary = .{ .op = .not, .value = x.e } }, x.t, .builtin);
            }
            if (!floating(x.t) and (!int or !(try @import("bits.zig").int(b.ts, x.t)).signed)) {
                return b.bad(pos, "invalid negation");
            }
            return b.node(pos, .{ .unary = .{ .op = .neg, .value = x.e } }, x.t, .builtin);
        }
        inline for (comptime std.enums.values(h.Op)) |kind| {
            const name = switch (kind) {
                .and_ => "and",
                .or_ => "or",
                .bit_and => "bitand",
                .bit_or => "bitor",
                .bit_xor => "bitxor",
                .add, .sub, .mul, .div, .rem, .shl, .shr, .eq, .ne, .lt, .le, .gt, .ge => @tagName(kind),
            };
            if (eq(op, name)) return b.binary(pos, depth, kind);
        }
        return b.literal(pos, op);
    }

    fn programText(b: *Builder, def: ids.Def, p: T) anyerror!Str {
        const q = b.queue.q;
        const d = try reach.programItem(q, b.ts, def, .assoc_const, "TEXT") orelse
            return b.r.fail("missing Program::TEXT");
        const item_key: @FieldType(
            @FieldType(@import("../flow/graph.zig").Constant, "value"),
            "item",
        ) = .{ .def = d, .args = try b.ts.list(&.{.of(.ty, p)}) };
        try b.queue.evaluate(item_key);
        const value = b.queue.pool.items.get(item_key).?;
        if (value.t != try b.reference(T.prim(.str))) return b.r.fail("TEXT must be &str");
        const image = b.queue.pool.image(value.image);
        const len = try image.word(image.unit);
        if (len == 0) return "";
        const data = b.queue.pool.image(image.link(0) orelse return b.r.fail("missing TEXT data"));
        const start = try image.word(0);
        if (start > data.bytes.len or len > data.bytes.len - start or !data.whole(start, len)) {
            return b.r.fail("invalid TEXT slice");
        }
        return data.bytes[start..][0..len];
    }

    fn generate(b: *Builder, key: T, result: T, signature: ty.FnShape) anyerror!void {
        const a = b.r.a;
        const q = b.queue.q;
        const d = b.ts.get(key).fn_def.def;
        try b.r.expect("(code ");
        try b.r.expect("2 ");
        const count = b.r.pos;
        if (try b.r.number() != (try b.tuple(b.args, count)).len) return b.bad(count, "parameter count mismatch");
        try b.r.expect(" ");
        const root = try b.fit(try b.expr(0), result);
        try b.r.expect(")");
        if (b.r.pos != b.r.text.len) return b.r.fail("trailing text");
        const place = q.row(d).place;
        const home = q.fact(d, .shell);
        const origin: h.Origin = .{ .place = place, .token = home.ast(place.buffer).token(place.node) };
        const inputs = [_]T{ try b.reference(b.f), b.args };
        var locals: [2]h.LocalInfo = undefined;
        var pats: [2]h.PatNode = undefined;
        var params: [2]h.Pat = undefined;
        for (0..2) |i| {
            locals[i] = .{ .name = .empty, .kind = .param, .origin = origin };
            params[i] = @fromBackingInt(@intCast(i));
            pats[i] = .{ .bind = .{ .local = @fromBackingInt(@intCast(i)), .mode = .{}, .sub = .none } };
        }
        const origins = try a.alloc(h.Origin, b.nodes.items.len);
        @memset(origins, origin);
        const body: h.Body = .{
            .owner = d,
            .params = &params,
            .value = root.e,
            .locals = &locals,
            .pats = &pats,
            .pat_origins = &.{ origin, origin },
            .exprs = b.nodes.items,
            .expr_origins = origins,
            .extra = b.extra.items,
            .ty_nodes = &.{},
            .arms = &.{},
            .stmts = &.{},
            .field_inits = &.{},
            .field_pats = &.{},
            .edition = home.options.edition,
        };
        const at = try a.alloc(u32, origins.len + 1);
        @memset(at, 0);
        const t: typed.Typed = .{
            .args = b.ts.get(key).fn_def.args,
            .expr_ty = b.terms.items,
            .resolution = b.resolutions.items,
            .adjust_at = at,
            .adjusts = &.{},
            .local_ty = &inputs,
            .pat_ty = &inputs,
            .pat_derefs = &.{ &.{}, &.{} },
            .pat_resolution = &.{ .builtin, .builtin },
            .pat_mode = &.{ .move, .move },
            .ty_nodes = &.{},
            .closures = &.{},
            .annotations = &.{},
            .faults = &.{},
        };
        const flow = try flows.runWithItems(
            a,
            b.ts,
            q,
            &b.queue.proof_cache,
            &body,
            &t,
            result,
            home.options.edition,
            false,
        );
        if (flow == .fault) return b.bad(root.pos, @tagName(flow.fault.code));
        const family = try flows.stored.keep(b.queue.a, .stays, a, b.ts, q, flow.body, &.{});
        const stored = try b.queue.a.create(flows.stored.Stored);
        stored.* = family.body;
        try b.queue.made.put(b.queue.a, key, .{ .body = stored, .signature = signature });
        b.queue.origins.made.made(q.reads, key);
    }

    fn instance(b: *Builder, d: ids.Def, g: []const ty.Arg) anyerror!T {
        const p = g[1].term();
        const result = g[3].term();
        b.r.text = try b.programText(d, p);
        const q = b.queue.q;
        const text = try b.ts.make(.{ .ct_str = .{ .text = try q.symbol(b.r.text) } });
        const args = try b.ts.list(&.{ g[0], g[1], g[2], g[3], .of(.const_, text) });
        const key = try b.ts.make(.{ .fn_def = .{ .def = d, .args = args } });
        if (b.queue.madeOf(key) != null) return key;
        const sig = try b.queue.fnShape((try q.signature(d)).sig, try b.ts.list(g));
        const params = sig.items(b.ts);
        if (params.len != 3 or
            params[0].term() != try b.reference(b.f) or
            params[1].term() != b.args or
            params[2].term() != result)
        {
            return b.r.fail("invalid blaze_code_run signature");
        }
        const words = try reach.programItem(q, b.ts, d, .assoc_type, "Words") orelse
            return b.r.fail("missing Program::Words");
        const projection = try b.ts.make(.{ .alias = .{
            .kind = .projection,
            .def = words,
            .args = try b.ts.list(&.{g[1]}),
        } });
        b.words = try b.tuple(try b.queue.normalized(projection, T.no_args), 0);
        try b.generate(key, result, sig);
        return key;
    }
};

/// Makes the body of `key` again, where a record names it and nothing in this run has made it.
pub fn again(queue: *Queue, key: T) anyerror!bool {
    const f = queue.ts.get(key).fn_def;
    const g = queue.ts.items(f.args);
    if (g.len != 5) return false;
    const rule = try @import("intrinsics.zig").find(queue.q, f.def) orelse return false;
    if (rule != .code_run) return false;
    var b: Builder = .of(queue, g[0..4]);
    if (try b.instance(f.def, g[0..4]) != key) return error.InvalidIntrinsic;
    return true;
}

pub fn run(queue: *Queue, owner: ids.Def, origin: h.Origin, callee: *T, depth: u32) anyerror!void {
    if (queue.q.reads) |r| r.touch(.faulty);
    const f = queue.ts.get(callee.*).fn_def;
    const g = queue.ts.items(f.args);
    if (g.len != 4) return error.InvalidIntrinsic;
    for (g) |arg| if (arg.sort != .ty) return error.InvalidIntrinsic;
    var b: Builder = .of(queue, g);
    const key = b.instance(f.def, g) catch |err| {
        if (err == error.BadCode) return typed.badCode(queue, owner, origin, b.r.pos, b.r.why);
        return err;
    };
    try queue.demand(key, depth + 1);
    callee.* = key;
}
