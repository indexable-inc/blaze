//! Translate one already borrow- and type-checked function before SSA
//! collapses unique references and raw pointers. Source and arena outlive Model.
const std = @import("std");
const lang = @import("../lang/mod.zig");
const A = std.mem.Allocator;
const S = []const u8;
fn eq(x: S, y: S) bool {
    return std.mem.eql(u8, x, y);
}
pub const Value = union(enum) { int: i64, list: []const u32, boolean: bool, nominal: struct { ty: S, variant: ?S = null, fields: []const Field = &.{} } };
pub const Field = struct { name: S, value: Value };
const Member = struct { name: S, value: Ref };
const Ref = *const Expr;
const Op = enum { construct, project, arg, num, item, map, ite, add, sub, mul, lt, le, gt, ge, equal, ne };
const Expr = struct {
    label: S = "",
    variant: ?S = null,
    members: []const Member = &.{},
    op: Op,
    text: S,
    n: i64 = 0,
    x: ?Ref = null,
    y: ?Ref = null,
    z: ?Ref = null,
    fn run(e: Ref, a: A, args: []const Value, item: ?u32) anyerror!Value {
        switch (e.op) {
            .construct => {
                const fields = try a.alloc(Field, e.members.len);
                for (e.members, fields) |m, *dst| dst.* = .{ .name = m.name, .value = try m.value.run(a, args, item) };
                return .{ .nominal = .{ .ty = e.label, .variant = e.variant, .fields = fields } };
            },
            .project => {
                const v = try e.x.?.run(a, args, item);
                if (v != .nominal) return error.TypeMismatch;
                for (v.nominal.fields) |field| if (eq(field.name, e.label)) return field.value;
                return error.MissingField;
            },
            .arg => return args[@intCast(e.n)],
            .num => return .{ .int = e.n },
            .item => return .{ .int = item orelse return error.BadScope },
            .map => {
                const v = try e.x.?.run(a, args, item);
                if (v != .list) return error.TypeMismatch;
                const out = try a.alloc(u32, v.list.len);
                for (v.list, out) |n, *d| {
                    const r = try e.y.?.run(a, args, n);
                    if (r != .int) return error.TypeMismatch;
                    d.* = std.math.cast(u32, r.int) orelse return error.Overflow;
                }
                return .{ .list = out };
            },
            .ite => {
                const c = try e.x.?.run(a, args, item);
                if (c != .boolean) return error.TypeMismatch;
                return (if (c.boolean) e.y.? else e.z.?).run(a, args, item);
            },
            .add, .sub, .mul, .lt, .le, .gt, .ge, .equal, .ne => {},
        }
        const l = try e.x.?.run(a, args, item);
        const r = try e.y.?.run(a, args, item);
        if (l != .int or r != .int) return error.TypeMismatch;
        const x = l.int;
        const y = r.int;
        const n = switch (e.op) {
            .add => try std.math.add(i64, x, y),
            .sub => try std.math.sub(i64, x, y),
            .mul => try std.math.mul(i64, x, y),
            .lt => return .{ .boolean = x < y },
            .le => return .{ .boolean = x <= y },
            .gt => return .{ .boolean = x > y },
            .ge => return .{ .boolean = x >= y },
            .equal => return .{ .boolean = x == y },
            .ne => return .{ .boolean = x != y },
            .construct, .project, .arg, .num, .item, .ite, .map => unreachable,
        };
        if (item != null and std.math.cast(u32, n) == null) return error.Overflow;
        return .{ .int = n };
    }
};
const Binding = struct { name: S, ty: S = "", unique: bool = false, value: Ref };
pub const Model = struct {
    text: S,
    params: []const Binding,
    lets: []const Ref,
    outputs: []const Ref,
    /// One canonical ownership root per mutable argument.
    pub fn checkUnique(m: Model, roots: []const usize) !void {
        var count: usize = 0;
        for (m.params) |b| if (b.unique) {
            count += 1;
        };
        if (count != roots.len) return error.Arity;
        for (roots, 0..) |id, i| if (std.mem.findScalar(usize, roots[0..i], id) != null) return error.AliasedMutBorrow;
    }
    pub fn eval(m: Model, a: A, args: []const Value) ![]const Value {
        if (args.len != m.params.len) return error.Arity;
        for (args, m.params) |v, p| {
            const ok = switch (v) {
                .int => |n| eq(p.ty, "i64") or (eq(p.ty, "u32") and std.math.cast(u32, n) != null),
                .list => eq(p.ty, "(List u32)"),
                .boolean => eq(p.ty, "bool"),
                .nominal => |n| eq(n.ty, p.ty) and !eq(p.ty, "i64") and !eq(p.ty, "u32") and !eq(p.ty, "bool") and p.ty[0] != '(',
            };
            if (!ok) return error.TypeMismatch;
        }
        const env = try a.alloc(Value, args.len + m.lets.len);
        @memcpy(env[0..args.len], args);
        for (m.lets, args.len..) |e, i| env[i] = try e.run(a, env[0..i], null);
        const out = try a.alloc(Value, m.outputs.len);
        for (out, m.outputs) |*d, e| d.* = try e.run(a, env, null);
        return out;
    }
};
const ops = std.StaticStringMap(Op).initComptime(.{
    .{ "+", .add }, .{ "-", .sub }, .{ "*", .mul }, .{ "<", .lt }, .{ "<=", .le }, .{ ">", .gt }, .{ ">=", .ge }, .{ "==", .equal }, .{ "!=", .ne },
});
const Parser = struct {
    a: A,
    ts: []const lang.Token,
    vars: std.ArrayList(Binding) = .empty,
    lets: std.ArrayList(Ref) = .empty,
    count: usize = 0,
    depth: usize = 0,
    fn peek(p: *Parser) S {
        return if (p.ts.len == 0) "" else p.ts[0].text;
    }
    fn eat(p: *Parser, t: S) bool {
        if (!eq(p.peek(), t)) return false;
        p.ts = p.ts[1..];
        return true;
    }
    fn need(p: *Parser, t: S) !void {
        if (!p.eat(t)) return error.UnsupportedSyntax;
    }
    fn ident(p: *Parser) !S {
        const t = p.peek();
        if (t.len == 0 or !lang.isIdentStart(t[0])) return error.UnsupportedSyntax;
        p.ts = p.ts[1..];
        return t;
    }
    fn node(p: *Parser, e: Expr) !Ref {
        const r = try p.a.create(Expr);
        r.* = e;
        return r;
    }
    fn lookup(p: *Parser, name: S) ?*Binding {
        for (p.vars.items) |*v| if (eq(name, v.name)) return v;
        return null;
    }
    fn bind(p: *Parser, b: Binding) !void {
        if (p.lookup(b.name) != null) return error.AliasedMutBorrow;
        try p.vars.append(p.a, b);
    }
    fn ty(p: *Parser) !S {
        if (p.eat("Vec")) {
            try p.need("<");
            try p.need("u32");
            try p.need(">");
            return "(List u32)";
        }
        return p.ident();
    }
    fn atom(p: *Parser) anyerror!Ref {
        if (p.eat("if")) {
            const c = try p.expr(0);
            try p.need("{");
            const x = try p.expr(0);
            try p.need("}");
            try p.need("else");
            const block = p.eat("{");
            if (!block and !eq(p.peek(), "if")) return error.UnsupportedSyntax;
            const y = try p.expr(0);
            if (block) try p.need("}");
            return p.node(.{ .op = .ite, .x = c, .y = x, .z = y, .text = try std.fmt.allocPrint(p.a, "(if {s} {s} {s})", .{ c.text, x.text, y.text }) });
        }
        if (p.eat("(")) {
            const r = try p.expr(0);
            try p.need(")");
            return r;
        }
        const t = p.peek();
        if (t.len != 0 and std.ascii.isDigit(t[0])) {
            p.ts = p.ts[1..];
            const n = try std.fmt.parseInt(i64, t, 10);
            return p.node(.{ .op = .num, .n = n, .text = try std.fmt.allocPrint(p.a, "{d}", .{n}) });
        }
        const deref = p.eat("*");
        if (p.eat("&")) return error.AliasedMutBorrow;
        const name = try p.ident();
        if (eq(p.peek(), "(")) return error.UnsafeRequiresDeepModel;
        if (!deref and p.lookup(name) == null) {
            const variant = if (p.eat("::")) try p.ident() else null;
            if (eq(p.peek(), "(")) return error.UnsafeRequiresDeepModel;
            var members: std.ArrayList(Member) = .empty;
            var buf = std.Io.Writer.Allocating.init(p.a);
            try buf.writer.print("({s}", .{name});
            if (variant) |tag| try buf.writer.print("::{s}", .{tag});
            if (p.eat("{")) {
                while (!p.eat("}")) {
                    const field = try p.ident();
                    try p.need(":");
                    const value = try p.expr(0);
                    try members.append(p.a, .{ .name = field, .value = value });
                    try buf.writer.print(" ({s} {s})", .{ field, value.text });
                    if (!p.eat(",")) {
                        try p.need("}");
                        break;
                    }
                }
            } else if (variant == null) return error.UnsupportedSyntax;
            try buf.writer.writeAll(")");
            return p.node(.{ .op = .construct, .label = name, .variant = variant, .members = members.items, .text = buf.written() });
        }
        const b = p.lookup(name) orelse return error.UnsupportedSyntax;
        if (!deref and p.eat(".")) {
            const field = try p.ident();
            if (eq(p.peek(), "(")) return error.UnsafeRequiresDeepModel;
            return p.node(.{ .op = .project, .label = field, .x = b.value, .text = try std.fmt.allocPrint(p.a, "(get {s} {s})", .{ b.value.text, field }) });
        }
        if (deref != b.unique) return error.UnsupportedSyntax;
        return b.value;
    }
    fn expr(p: *Parser, min: u8) anyerror!Ref {
        if (p.depth >= 64) return error.Limit;
        p.depth += 1;
        defer p.depth -= 1;
        var x = try p.atom();
        var chain: usize = 0;
        while (ops.get(p.peek())) |op| {
            chain += 1;
            if (chain > 64) return error.Limit;
            const prec: u8 = if (op == .mul) 3 else if (op == .add or op == .sub) 2 else 1;
            if (prec < min) break;
            p.ts = p.ts[1..];
            const y = try p.expr(prec + 1);
            x = try p.node(.{ .op = op, .x = x, .y = y, .text = try std.fmt.allocPrint(p.a, "({s} {s} {s})", .{ @tagName(op), x.text, y.text }) });
        }
        return x;
    }
    fn save(p: *Parser, e: Ref, w: *std.Io.Writer) !Ref {
        const i = p.count + p.lets.items.len;
        const name = try std.fmt.allocPrint(p.a, "${d}", .{i});
        try w.print(" ({s} {s})", .{ name, e.text });
        try p.lets.append(p.a, e);
        return p.node(.{ .op = .arg, .n = @intCast(i), .text = name });
    }
    fn statement(p: *Parser, w: *std.Io.Writer) !void {
        if (p.eat("let")) {
            const name = try p.ident();
            try p.need("=");
            const v = try p.save(try p.expr(0), w);
            try p.need(";");
            return p.bind(.{ .name = name, .value = v });
        }
        if (p.eat("for")) {
            const item = try p.ident();
            try p.need("in");
            const name = try p.ident();
            if (p.eat(".")) {
                try p.need("iter_mut");
                try p.need("(");
                try p.need(")");
            }
            const b = p.lookup(name) orelse return error.UnsupportedSyntax;
            if (!b.unique or !eq(b.ty, "(List u32)")) return error.UnsupportedSyntax;
            const old = b.value;
            try p.bind(.{ .name = item, .ty = "u32", .unique = true, .value = try p.node(.{ .op = .item, .text = item }) });
            try p.need("{");
            try p.need("*");
            try p.need(item);
            try p.need("=");
            const body = try p.expr(0);
            try p.need(";");
            try p.need("}");
            _ = p.vars.pop();
            const map = try p.node(.{ .op = .map, .x = old, .y = body, .text = try std.fmt.allocPrint(p.a, "(map (lambda ({s}) {s}) {s})", .{ item, body.text, old.text }) });
            p.lookup(name).?.value = try p.save(map, w);
            return;
        }
        if (!p.eat("*")) return error.UnsafeRequiresDeepModel;
        const b = p.lookup(try p.ident()) orelse return error.UnsupportedSyntax;
        if (!b.unique) return error.UnsupportedSyntax;
        try p.need("=");
        b.value = try p.save(try p.expr(0), w);
        try p.need(";");
    }
};
pub fn translate(a: A, source: S) !Model {
    const ts = try lang.tokenize(a, source);
    for (ts, 0..) |t, i| {
        if (t.is("*") and i + 1 < ts.len and (ts[i + 1].is("mut") or ts[i + 1].is("const"))) return error.RawPointerRequiresDeepModel;
        if (t.is("unsafe") or t.is("extern") or t.is("syscall")) return error.UnsafeRequiresDeepModel;
    }
    var p = Parser{ .a = a, .ts = ts };
    _ = p.eat("pub");
    try p.need("fn");
    const name = try p.ident();
    try p.need("(");
    var buf = std.Io.Writer.Allocating.init(a);
    const w = &buf.writer;
    try w.print("(def {s} (sig (", .{name});
    while (!p.eat(")")) {
        const id = try p.ident();
        try p.need(":");
        const unique = p.eat("&");
        if (unique) try p.need("mut");
        const ty = try p.ty();
        try w.print("({s} {s})", .{ id, ty });
        try p.bind(.{ .name = id, .ty = ty, .unique = unique, .value = try p.node(.{ .op = .arg, .n = @intCast(p.vars.items.len), .text = id }) });
        if (!p.eat(",")) {
            try p.need(")");
            break;
        }
    }
    p.count = p.vars.items.len;
    const params = try a.dupe(Binding, p.vars.items);
    try w.writeAll(") (tuple");
    var binder: S = "result";
    const returns = p.eat("->");
    if (returns) {
        const named = p.eat("(");
        if (named) {
            binder = try p.ident();
            try p.need(":");
        }
        try w.print(" ({s} {s})", .{ binder, try p.ty() });
        if (named) try p.need(")");
    }
    for (params) |b| if (b.unique) {
        try w.print(" ({s}' {s})", .{ b.name, b.ty });
    };
    try w.writeAll("))\n (spec");
    while (eq(p.peek(), "requires") or eq(p.peek(), "ensures")) {
        const kind = try p.ident();
        const post = eq(kind, "ensures");
        if (post) {
            for (p.vars.items) |*b| if (b.unique) {
                b.value = try p.node(.{ .op = .arg, .text = try std.fmt.allocPrint(a, "{s}'", .{b.name}) });
            };
            if (returns) try p.bind(.{ .name = binder, .value = try p.node(.{ .op = .arg, .text = binder }) });
        }
        try p.need("(");
        try w.print(" ({s} {s})", .{ kind, (try p.expr(0)).text });
        try p.need(")");
        p.vars.shrinkRetainingCapacity(p.count);
        @memcpy(p.vars.items, params);
    }
    try p.need("{");
    try w.writeAll(")\n (body (let* (");
    while (!eq(p.peek(), "}") and (!returns or eq(p.peek(), "let") or eq(p.peek(), "for") or (eq(p.peek(), "*") and p.ts.len > 2 and p.ts[2].is("=")))) try p.statement(w);
    var outputs: std.ArrayList(Ref) = .empty;
    if (returns) try outputs.append(a, try p.expr(0));
    try p.need("}");
    if (p.ts.len != 0) return error.UnsupportedSyntax;
    for (p.vars.items[0..p.count]) |b| if (b.unique) {
        try outputs.append(a, b.value);
    };
    try w.writeAll(") (tuple");
    for (outputs.items) |r| try w.print(" {s}", .{r.text});
    try w.print("))))\n(thm {s}.correct (satisfies {s} (spec {s})))", .{ name, name, name });
    return .{ .text = buf.written(), .params = params, .lets = p.lets.items, .outputs = outputs.items };
}
