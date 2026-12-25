//! Independent checker for straight-line word functions. Only reads the
//! literal table as text. Unsupported programs fail closed.
const std = @import("std");
const A = std.mem.Allocator;
const V = std.json.Value;
const S = []const u8;
const json = std.json;
const math = std.math;
const mem = std.mem;

const const_u64 = "const_u64";
const instructions = "instructions";
const terminator = "terminator";
const jump = "jump";
const before = "before";
const after = "after";
const stages_key = "stages";
const roots_key = "roots";
const Id = i64;
const Error = error{ InvalidProof, Unsupported };

fn require(ok: bool) Error!void {
    if (!ok) return error.InvalidProof;
}

fn eq(a: S, b: S) bool {
    return mem.eql(u8, a, b);
}

fn field(v: V, key: S) V {
    return v.object.get(key).?;
}

fn items(v: V) []V {
    return v.array.items;
}

fn id(v: V) Id {
    return items(v)[0].integer;
}

fn op(v: V) S {
    return items(v)[1].string;
}

fn args(v: V) []V {
    return items(items(v)[3]);
}

fn raw(v: V) []V {
    return items(items(v)[4]);
}

fn literal(v: V) u64 {
    return @as(u64, @intCast(raw(v)[0].integer)) | (@as(u64, @intCast(raw(v)[1].integer)) << 32);
}

fn number(v: V) Error!u64 {
    return switch (v) {
        .integer => |i| math.cast(u64, i) orelse error.InvalidProof,
        .number_string => |s| std.fmt.parseUnsigned(u64, s, 10) catch error.InvalidProof,
        else => error.InvalidProof,
    };
}

fn calc(name: S, a: u64, b: u64) Error!u64 {
    const left: i64 = @bitCast(a);
    const right: i64 = @bitCast(b);
    const shift: u6 = @truncate(b);
    if (eq(name, "add")) return a +% b;
    if (eq(name, "sub")) return a -% b;
    if (eq(name, "mul")) return a *% b;
    if (eq(name, "umulh")) return @truncate((@as(u128, a) * b) >> 64);
    if (eq(name, "adds_c")) return @intFromBool(a +% b < a);
    if (eq(name, "subs_b") or eq(name, "cmp_ult")) return @intFromBool(a < b);
    if (eq(name, "udiv") and b != 0) return a / b;
    if (eq(name, "urem") and b != 0) return a % b;
    if (eq(name, "sdiv") and b != 0 and !(left == math.minInt(i64) and right == -1)) {
        return @bitCast(@divTrunc(left, right));
    }
    if (eq(name, "bit_and")) return a & b;
    if (eq(name, "bit_or")) return a | b;
    if (eq(name, "bit_xor")) return a ^ b;
    if (eq(name, "shl")) return a << shift;
    if (eq(name, "lsr")) return a >> shift;
    if (eq(name, "asr")) return @bitCast(left >> shift);
    if (eq(name, "cmp_eq")) return @intFromBool(a == b);
    if (eq(name, "cmp_ne")) return @intFromBool(a != b);
    if (eq(name, "cmp_le")) return @intFromBool(left <= right);
    if (eq(name, "cmp_lt")) return @intFromBool(left < right);
    if (eq(name, "cmp_ule")) return @intFromBool(a <= b);
    return error.Unsupported;
}

const Node = struct { v: V, parent: Id, bits: ?u64 = null };
const Checker = struct {
    a: A,
    nodes: std.AutoHashMapUnmanaged(Id, Node) = .empty,
    row: V,

    fn add(c: *Checker, v: V) !void {
        const entry = try c.nodes.getOrPut(c.a, id(v));
        try require(!entry.found_existing);
        entry.value_ptr.* = .{ .v = v, .parent = id(v), .bits = if (eq(op(v), const_u64)) literal(v) else null };
    }

    fn graph(c: *Checker, g: V) !void {
        for (items(g)) |b| {
            for (items(field(b, "phis"))) |v| try c.add(v);
            for (items(field(b, instructions))) |v| try c.add(v);
            try c.add(field(b, terminator));
        }
    }

    fn get(c: *Checker, i: Id) Error!*Node {
        return c.nodes.getPtr(i) orelse error.InvalidProof;
    }

    fn root(c: *Checker, i: Id) Error!*Node {
        var p = try c.get(i);
        while (p.parent != id(p.v)) p = try c.get(p.parent);
        return p;
    }

    fn same(c: *Checker, x: Id, y: Id) Error!bool {
        return try c.root(x) == try c.root(y);
    }

    fn constant(c: *Checker, x: Id) Error!u64 {
        return (try c.root(x)).bits orelse error.InvalidProof;
    }

    fn congruent(c: *Checker, x: V, y: V) Error!bool {
        if (eq(op(x), "copy") and try c.same(args(x)[0].integer, id(y))) return true;
        if (!eq(op(x), op(y)) or !eq(items(x)[2].string, items(y)[2].string) or args(x).len != args(y).len) {
            return false;
        }
        if (eq(op(x), const_u64)) return literal(x) == literal(y);
        if (raw(x)[2].integer != raw(y)[2].integer) return false;
        for (args(x), args(y)) |l, r| {
            if (!try c.same(l.integer, r.integer)) {
                for ([_]S{ "add", "mul", "bit_and", "bit_or", "bit_xor", "cmp_eq", "cmp_ne" }) |name| {
                    if (eq(op(x), name)) {
                        return try c.same(args(x)[0].integer, args(y)[1].integer) and
                            try c.same(args(x)[1].integer, args(y)[0].integer);
                    }
                }
                return false;
            }
        }
        return true;
    }

    fn reason(c: *Checker, row: V) Error!void {
        const e = items(row);
        const r = items(e[2]);
        const kind = r[0].string;
        if (eq(kind, "unknown")) return error.InvalidProof;
        const x = (try c.get(e[0].integer)).v;
        const y = (try c.get(e[1].integer)).v;
        if (eq(kind, "same")) {
            try require(try c.congruent(x, y));
        } else if (eq(kind, "fold")) {
            try require(args(x).len == 2 and eq(op(y), const_u64));
            const a = try c.constant(args(x)[0].integer);
            const b = try c.constant(args(x)[1].integer);
            try require(try calc(op(x), a, b) == literal(y));
        } else if (eq(kind, "phi")) {
            var seen = false;
            for (args(x)) |edge| {
                const v = items(edge)[1].integer;
                if (v == id(x)) continue;
                seen = true;
                try require(try c.same(v, id(y)));
            }
            try require(seen and eq(op(x), "phi"));
        } else if (eq(kind, "cfg")) {
            // The interpreter admits only chains. Check both destinations
            // when an adjacent join changes the block number.
            const stage = try number(r[1]);
            try require(stage > 0 and stage <= items(field(c.row, stages_key)).len);
            const map = items(field(field(c.row, roots_key), "maps"))[stage - 1];
            const blocks = items(field(map, "blocks"));
            if (eq(op(x), jump)) {
                const target = try number(raw(x)[2]);
                try require(eq(op(y), jump) and target < blocks.len and raw(y)[2].integer == blocks[target].integer);
            } else try require(eq(op(x), "ret") and try c.congruent(x, y));
        } else if (eq(kind, "inline")) {
            const sites = items(field(c.row, "inlines"));
            const k = try number(r[1]);
            try require(k < sites.len and eq(op(x), "call"));
            const site = sites[k];
            try require(raw(x)[2].integer == field(site, "callee").integer);
            const range = items(field(site, "range"));
            try require(range[0].integer == field(site, "result").integer and range[1].integer == range[0].integer + 1);
            for ([_]S{ before, "body" }) |key| {
                const g = items(field(site, key));
                try require(g.len == 1 and items(field(g[0], "phis")).len == 0);
                const body = items(field(g[0], instructions));
                try require(body.len == args(x).len + 1);
                const result = body[body.len - 1];
                const term = field(g[0], terminator);
                try require(eq(op(term), "ret") and args(term)[0].integer == id(result));
                try require(eq(op(result), op(y)) and args(result).len == args(y).len);
                for (args(result), args(y)) |param, actual| {
                    const p = try number(param);
                    try require(p != 0 and p < body.len and eq(op(body[p - 1]), "param"));
                    const index = try number(raw(body[p - 1])[2]);
                    try require(index < args(x).len and try c.same(args(x)[index].integer, actual.integer));
                }
            }
        } else if (eq(kind, "rule")) {
            try require(r.len == 3);
            try c.rule(x, y, r[1].string, r[2]);
        } else return error.Unsupported;
        const left = try c.root(id(x));
        const right = try c.root(id(y));
        if (left.bits != null and right.bits != null) try require(left.bits == right.bits);
        if (right.bits == null) right.bits = left.bits;
        left.parent = id(right.v);
    }

    fn rule(c: *Checker, x: V, y: V, text: S, b: V) Error!void {
        var lines = mem.splitScalar(u8, @embedFile("../learned/words.rules"), '\n');
        while (lines.next()) |line| {
            if (mem.startsWith(u8, line, "rule ") and eq(line["rule ".len..], text)) break;
        } else return error.InvalidProof;
        const lhs, const right = mem.cut(u8, text, " => ") orelse return error.InvalidProof;
        const rhs, const when = mem.cut(u8, right, " if ") orelse .{ right, "ones" };
        const a = if (field(b, "A") == .null) 0 else try number(field(b, "A"));
        const d = if (field(b, "B") == .null) 0 else try number(field(b, "B"));
        var condition = when;
        try require(try literalTerm(&condition, b, a, d) != 0 and condition.len == 0);
        for ([_]V{ x, y }, [_]S{ lhs, rhs }) |v, expr| {
            var rest = expr;
            try c.match(v, &rest, b, a, d);
            try require(rest.len == 0);
        }
    }

    fn match(c: *Checker, v: V, rest: *S, b: V, a: u64, d: u64) Error!void {
        const tree = rest.*[0] == '(' and !isConstantTree(rest.*);
        if (tree) rest.* = rest.*[1..];
        const n = mem.findAny(u8, rest.*, " )") orelse rest.len;
        const name = rest.*[0..n];
        const variable = eq(name, "x") or eq(name, "y") or eq(name, "f");
        if (tree or variable) rest.* = rest.*[n..];
        if (tree) {
            try require(eq(name, op(v)));
            for (args(v)) |arg| {
                try require(rest.len != 0 and rest.*[0] == ' ');
                rest.* = rest.*[1..];
                try c.match((try c.get(arg.integer)).v, rest, b, a, d);
            }
            try require(rest.len != 0 and rest.*[0] == ')');
            rest.* = rest.*[1..];
        } else if (variable) {
            const binding = field(b, name);
            try require(binding == .integer and try c.same(id(v), binding.integer));
            if (eq(name, "f")) {
                try require(mem.startsWith(u8, op(v), "cmp_") or ((try c.root(id(v))).bits orelse 2) <= 1);
            }
        } else {
            try require(try c.constant(id(v)) == try literalTerm(rest, b, a, d));
        }
    }
};

/// The tree at the start of the text has no value of the program in it.
fn isConstantTree(text: S) bool {
    var depth: usize = 0;
    for (text, 0..) |byte, i| switch (byte) {
        '(' => depth += 1,
        ')' => {
            depth -= 1;
            if (depth == 0) return true;
        },
        'x', 'y', 'z', 'f' => if (text[i - 1] == ' ' and (text[i + 1] == ' ' or text[i + 1] == ')')) return false,
        else => {},
    };
    return false;
}

/// A constant of a rule, which goes from the front of `rest`.
fn literalTerm(rest: *S, b: V, a: u64, d: u64) Error!u64 {
    const tree = rest.*[0] == '(';
    if (tree) rest.* = rest.*[1..];
    const n = mem.findAny(u8, rest.*, " )") orelse rest.len;
    const name = rest.*[0..n];
    rest.* = rest.*[n..];
    if (tree) {
        var of: [2]u64 = undefined;
        for (&of) |*to| {
            try require(rest.len != 0 and rest.*[0] == ' ');
            rest.* = rest.*[1..];
            to.* = try literalTerm(rest, b, a, d);
        }
        try require(rest.len != 0 and rest.*[0] == ')');
        rest.* = rest.*[1..];
        const x, const y = of;
        if (eq(name, "add")) return x +% y;
        if (eq(name, "sub")) return x -% y;
        if (eq(name, "bit_and")) return x & y;
        if (eq(name, "bit_xor")) return x ^ y;
        if (eq(name, "cmp_eq")) return @intFromBool(x == y);
        if (eq(name, "cmp_ne")) return @intFromBool(x != y);
        if (eq(name, "cmp_ult")) return @intFromBool(x < y);
        if (eq(name, "cmp_ule")) return @intFromBool(x <= y);
        return error.Unsupported;
    }
    if (eq(name, "A") or eq(name, "B")) return number(field(b, name));
    if (eq(name, "W")) return 64;
    if (eq(name, "ones")) return math.maxInt(u64);
    if (eq(name, "sign")) return 1 << 63;
    if (eq(name, "log2A")) return @ctz(a);
    return std.fmt.parseInt(u64, name, 10) catch error.Unsupported;
}

fn returned(g: V, roots: V) Error!Id {
    try require(items(g).len == items(roots).len);
    for (items(g), items(roots), 0..) |b, block, k| {
        const events = items(items(block)[1]);
        try require(items(block)[0].integer == k and events.len > 0);
        var j: usize = 0;
        for (items(field(b, instructions))) |v| {
            if (eq(op(v), "call")) {
                try require(j < events.len and items(events[j])[0].integer == id(v));
                j += 1;
            }
        }
        try require(events.len == j + 1);
        const term = field(b, terminator);
        const event = items(events[j]);
        try require(event[0].integer == id(term) and items(event[1]).len == args(term).len);
        if (k + 1 < items(g).len) {
            try require(eq(op(term), jump) and raw(term)[2].integer == k + 1);
        } else {
            try require(eq(op(term), "ret") and
                args(term).len == 1 and
                items(event[1])[0].integer == args(term)[0].integer);
            return args(term)[0].integer;
        }
    }
    return error.InvalidProof;
}

fn valueIndex(i: Id) Error!usize {
    const n = @abs(i);
    if (n >= 256) return error.Unsupported;
    return @intCast(n);
}

fn run(g: V, input: u64, sites: []const V) Error!u64 {
    var values: [256]?u64 = @splat(null);
    for (items(g)) |b| {
        if (items(field(b, "phis")).len != 0) return error.Unsupported;
        for (items(field(b, instructions))) |v| {
            const name = op(v);
            const operands = args(v);
            const a = if (operands.len == 0)
                0
            else
                values[try valueIndex(operands[0].integer)] orelse return error.InvalidProof;
            const dst = &values[try valueIndex(id(v))];
            if (eq(name, const_u64)) {
                dst.* = literal(v);
            } else if (eq(name, "param")) {
                dst.* = input;
            } else if (eq(name, "copy")) {
                dst.* = a;
            } else if (eq(name, "call")) {
                try require(sites.len == 1 and
                    operands.len == 1 and
                    raw(v)[2].integer == field(sites[0], "callee").integer);
                dst.* = try run(field(sites[0], before), a, &.{});
            } else if (operands.len == 2) {
                dst.* = try calc(name, a, values[try valueIndex(operands[1].integer)] orelse return error.InvalidProof);
            } else return error.Unsupported;
        }
        const term = field(b, terminator);
        if (eq(op(term), "ret")) return values[try valueIndex(args(term)[0].integer)] orelse error.InvalidProof;
        if (!eq(op(term), jump)) return error.Unsupported;
    }
    return error.InvalidProof;
}

// The single word argument arrives in x0. Follow register copies in the
// prologue and require its home to contain that argument on entry.
fn home(row: V) Error!void {
    const h = field(row, "homes");
    const units = items(field(h, "units"));
    var live: [32]bool = @splat(false);
    live[0] = true;
    const first = try number(items(field(h, "starts"))[0]);
    for (units[0..first]) |unit| {
        const word = try number(unit);
        if (word & 0xffe0ffe0 == 0xaa0003e0) live[word & 31] = live[(word >> 16) & 31];
    }
    for (items(field(items(field(row, after))[0], instructions))) |v| {
        if (!eq(op(v), "param")) continue;
        const loc = items(field(h, "locations"))[@abs(id(v)) - 1];
        const reg = try number(field(loc, "val"));
        try require(eq(field(loc, "tag").string, "reg") and reg < 31 and live[reg]);
        return;
    }
    return error.Unsupported;
}

fn verify(a: A, row: V) !void {
    var c = Checker{ .a = a, .row = row };
    try require(field(row, "version").integer == 2);
    const x = field(row, before);
    const y = field(row, after);
    try c.graph(x);
    try c.graph(y);
    for (items(field(row, stages_key))) |g| try c.graph(g);
    for (items(field(row, "terms"))) |v| try c.add(v);
    for (items(field(row, "equal"))) |step| try c.reason(step);
    const roots = field(row, roots_key);
    try require(try c.same(try returned(x, field(roots, before)), try returned(y, field(roots, after))));
    try home(row);
    for ([_]u64{ 0, 1, 2, 63, 64, 1 << 63, (1 << 63) - 1, math.maxInt(u64) }) |n| {
        try require(try run(x, n, items(field(row, "inlines"))) == try run(y, n, &.{}));
    }
    var prng = std.Random.DefaultPrng.init(0x4578);
    for (0..256) |_| {
        const n = prng.random().int(u64);
        try require(try run(x, n, items(field(row, "inlines"))) == try run(y, n, &.{}));
    }
}

fn plant(a: A, row: V, slot: *V, bad: V) !void {
    const saved = slot.*;
    defer slot.* = saved;
    slot.* = bad;
    try std.testing.expectError(error.InvalidProof, verify(a, row));
}

pub fn check(a: A, bytes: S, mutate: bool) !void {
    const row = try json.parseFromSliceLeaky(V, a, bytes, .{});
    try verify(a, row);
    if (!mutate) return;
    var rules: usize = 0;
    var folds: usize = 0;
    const equal = items(field(row, "equal"));
    for (equal) |step| {
        const r = items(items(step)[2]);
        if (eq(r[0].string, "rule")) {
            rules += 1;
            try plant(a, row, &r[1], .{ .string = "invented" });
            try plant(a, row, r[2].object.getPtr("x").?, .{ .integer = 100000 });
            try plant(a, row, r[2].object.getPtr("A").?, .{ .integer = 7 });
            // A genuine rule cannot justify an unrelated obligation.
            const slot = &items(equal[0])[2];
            const old = slot.*;
            defer slot.* = old;
            slot.* = try json.parseFromSliceLeaky(V, a, "[\"unknown\",\"memory\"]", .{});
            try plant(a, row, slot, items(step)[2]);
        } else if (eq(r[0].string, "fold")) {
            folds += 1;
            const target = items(step)[1].integer;
            for (items(field(row, stages_key))) |graph| {
                for (items(graph)) |b| {
                    for (items(field(b, instructions))) |v| {
                        if (id(v) == target) {
                            const low = &raw(v)[0];
                            try plant(a, row, low, .{ .integer = low.integer ^ 1 });
                        }
                    }
                }
            }
        }
    }
    try require(rules != 0 and folds != 0);
    const root = items(field(field(row, roots_key), after))[0];
    try plant(a, row, &items(root)[1], try json.parseFromSliceLeaky(V, a, "[]", .{}));
    const locations = items(field(field(row, "homes"), "locations"));
    for (items(field(items(field(row, after))[0], instructions))) |v| {
        if (eq(op(v), "param")) {
            const loc = &locations[@abs(id(v)) - 1];
            try plant(a, row, loc.object.getPtr("val").?, .{ .integer = 29 });
        }
    }
}

// Validate the eliminated exceptional edge independently of whether a
// later pass can justify pruning the now unreachable cleanup.
pub fn checkUnwind(row: V) !void {
    const evidence = items(field(row, "leaves"));
    try require(evidence.len == 1);
    const entry = items(evidence[0]);
    const callee = entry[0].integer;
    const body = items(entry[1]);
    try require(body.len > 0);
    for (body) |b| {
        for (items(field(b, instructions))) |inst| {
            try require(!eq(op(inst), "call") and !eq(op(inst), "call_indirect"));
        }
    }
    const stages = items(field(row, stages_key));
    const maps = items(field(field(row, roots_key), "maps"));
    var old = field(row, before);
    for (stages, maps) |new, map| {
        if (eq(field(map, "pass").string, "unwind")) {
            try require(items(old).len == items(new).len);
            for (items(old), items(new)) |x, y| {
                const src = field(x, terminator);
                const dst = field(y, terminator);
                if (!eq(op(src), "unwind") or !eq(op(dst), jump)) continue;
                const ins = items(field(x, instructions));
                try require(ins.len != 0);
                const call = ins[ins.len - 1];
                try require(eq(op(call), "call") and raw(call)[2].integer == callee);
                try require(raw(src)[2].integer == raw(dst)[2].integer);
                for (items(field(row, "equal"))) |step| {
                    const pair = items(step);
                    const r = items(pair[2]);
                    if (!eq(r[0].string, "no_unwind")) continue;
                    try require(r[1].integer == callee and pair[0].integer == id(src) and pair[1].integer == id(dst));
                    return;
                }
            }
        }
        old = new;
    }
    return error.InvalidProof;
}
