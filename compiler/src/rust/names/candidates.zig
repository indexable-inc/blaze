//! Paths visible to an import, shared by diagnostics and name resolution.
const std = @import("std");
const check = @import("../check.zig");
const names = @import("crate.zig");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Def = ids.Def;

pub const Candidate = struct {
    def: Def,
    path: S,

    fn before(_: void, x: Candidate, y: Candidate) bool {
        return std.mem.order(u8, x.path, y.path) == .lt;
    }
};

/// Search settled bindings so re-exports from private modules count.
/// Visit a module once even in cycles of re-exports.
/// `from` is a module or block. Method queries return traits declaring the name,
/// leaving applicability to the type checker. The caller owns the arena.
pub fn find(a: A, c: *const names.Crate, from: Def, word: S, method: bool) ![]const Candidate {
    var queue: std.ArrayList(Candidate) = .empty;
    var seen: std.AutoHashMapUnmanaged(Def, void) = .empty;
    var out: std.ArrayList(Candidate) = .empty;
    try queue.append(a, .{ .path = "crate", .def = c.table.root });
    if (c.options.edition != .rust2015) {
        var it = c.table.externs.iterator();
        while (it.next()) |e| try queue.append(a, .{ .path = try std.mem.concat(a, u8, &.{ "::", c.text(e.key_ptr.*) }), .def = e.value_ptr.* });
    }
    const in_scope = c.traits.get(from) orelse &.{};
    var first: usize = 0;
    while (first < queue.items.len) {
        const end = queue.items.len;
        std.mem.sort(Candidate, queue.items[first..end], {}, Candidate.before);
        while (first < end) : (first += 1) {
            const parent = queue.items[first];
            if ((try seen.getOrPut(a, parent.def)).found_existing) continue;
            for (c.table.names(parent.def)) |key| {
                if (key.ns == .macros or key.name == .empty or key.name == c.table.underscore) continue;
                const d = c.table.importable(from, key) orelse continue;
                if (d == .none) continue;
                const kind = c.column(d, .kind);
                const descend = kind == .module or (!method and kind == .enum_);
                const name = c.text(key.name);
                // Anonymous trait imports have a synthetic alias.
                if (std.mem.startsWith(u8, name, "_#")) continue;
                const match = if (method)
                    kind == .trait and declares(c, d, word) and std.mem.indexOfScalar(Def, in_scope, d) == null
                else
                    std.mem.eql(u8, name, word);
                if (!match and !descend) continue;
                const path = try std.mem.concat(a, u8, &.{ parent.path, "::", name });
                if (descend) try queue.append(a, .{ .path = path, .def = d });
                if (match) try out.append(a, .{ .path = path, .def = if (kind == .constructor) c.column(d, .parent) else d });
            }
        }
    }
    std.mem.sort(Candidate, out.items, {}, Candidate.before);
    seen.clearRetainingCapacity();
    var n: usize = 0;
    for (out.items) |x| {
        if ((try seen.getOrPut(a, x.def)).found_existing) continue;
        if (n != 0 and std.mem.eql(u8, x.path, out.items[n - 1].path)) continue;
        out.items[n] = x;
        n += 1;
    }
    return out.items[0..n];
}

fn declares(c: *const names.Crate, d: Def, word: S) bool {
    for (c.children(d)) |child| {
        if (c.column(child, .kind) == .assoc_fn and std.mem.eql(u8, word, c.text(c.column(child, .name)))) return true;
    }
    return false;
}

const Target = struct { word: S, file: S, start: usize, end: usize, scope: Def };

/// Insert the trait in the smallest enclosing block so it cannot change method
/// resolution in another function. The anonymous import avoids a name conflict.
fn receiver(at: check.Site) !?Target {
    const c = at.crate;
    const p = at.place;
    const t = c.ast(p.buffer);
    if (t.tag(p.node) != .expr_method) return null;
    const name = t.as(.expr_method, p.node).name;
    const v = c.view(p.buffer);
    var open: ?u32 = null;
    var scope = c.scopeAt(p);
    var enclosing: ?u32 = null;
    for (0..t.len()) |i| {
        const node: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
        if (t.tag(node) == .item_fn and c.scopeAt(p) == null) {
            const body = t.as(.item_fn, node).body;
            if (body == .none or t.tag(body) != .block) continue;
            const k = @backingInt(t.token(body));
            if (k < @backingInt(name) and (enclosing == null or k > enclosing.?) and v.mate(k) > @backingInt(name)) {
                enclosing = k;
                scope = c.scopeAt(.{ .buffer = p.buffer, .node = node });
            }
        }
        if (t.tag(node) != .block) continue;
        const k = @backingInt(t.token(node));
        if (k >= @backingInt(name) or (open != null and k <= open.?) or v.tokens.tags[k] != .l_brace or v.mate(k) <= @backingInt(name)) continue;
        if (t.as(.block, node).attrs.len != 0) continue;
        open = k;
    }
    const brace = try c.find(p, open orelse return null) orelse return null;
    const pos = @as(usize, brace.offset) + brace.len;
    return .{ .word = c.text(c.symbol(p, name)), .file = brace.file, .start = pos, .end = pos, .scope = scope orelse c.table.root };
}

/// Qualify just the missing prefix. A use keeps its visibility and alias.
fn missing(at: check.Site, word: S, use: bool) !?Target {
    const c = at.crate;
    const p = at.place;
    const t = c.ast(p.buffer);
    var path = p.node;
    var scope = c.scopeAt(p);
    if (use) {
        if (t.tag(p.node) != .use_tree) return null;
        const u = t.as(.use_tree, p.node);
        if (u.kind != .simple or u.prefix == .none) return null;
        path = u.prefix;
        // A nested use shares its prefix with other leaves.
        for (0..t.len()) |i| {
            const node: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
            if (t.tag(node) == .item_use and t.as(.item_use, node).tree == p.node) {
                scope = c.scopeAt(.{ .buffer = p.buffer, .node = node });
                break;
            }
        } else return null;
    }
    if (t.tag(path) != .path) return null;
    const q = t.as(.path, path);
    if (q.qself != .none or q.global == .expected) return null;
    const start = try c.find(p, @backingInt(t.token(path))) orelse return null;
    for (t.list(q.segments)) |s| {
        const token = t.token(s);
        if (std.mem.eql(u8, c.text(c.symbol(p, token)), word)) {
            const last = try c.find(p, @backingInt(token)) orelse return null;
            return .{ .word = word, .file = start.file, .start = start.offset, .end = @as(usize, last.offset) + last.len, .scope = scope orelse c.table.root };
        }
        if (t.as(.segment, s).args != .none) return null;
    }
    return null;
}

pub fn propose(a: A, f: check.Fault) ![]const check.Fix {
    const method = f.cause == .typed and f.cause.typed == .no_method;
    if (!method and !(f.cause == .names and (f.cause.names == .unresolved_path or f.cause.names == .unresolved_import))) return &.{};
    const at = f.at orelse return &.{};
    if (at.place.node == .none or !at.crate.texts.contains(at.place.buffer)) return &.{};
    const target = (if (method) try receiver(at) else try missing(at, f.reason, f.cause.names == .unresolved_import)) orelse return &.{};
    const options = try find(a, at.crate, target.scope, target.word, method);
    const fixes = try a.alloc(check.Fix, options.len);
    for (options, fixes) |x, *fix| {
        const edit = try a.alloc(check.Edit, 1);
        edit[0] = .{ .file = target.file, .start = target.start, .end = target.end, .text = if (method) try std.mem.concat(a, u8, &.{ " use ", x.path, " as _;" }) else x.path };
        fix.* = .{ .name = x.path, .kind = if (options.len == 1) .sure else .choice, .edits = edit };
    }
    return fixes;
}

fn sample(a: A, src: S) !names.Crate {
    const symbols = try a.create(names.Symbols);
    try symbols.init(a);
    return names.build(a, .{ .id = @fromBackingInt(0), .name = "demo", .file = "lib.rs", .source = src, .edition = .rust2021, .symbols = symbols, .read = struct {
        fn read(_: A, _: S) anyerror!S {
            return error.FileNotFound;
        }
    }.read });
}

test "rust.names qualify missing types, values, path prefixes and imports" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const cases = [_][3]S{
        .{ "mod m { pub struct Job; } fn f(_: Job) {}", "Job", "crate::m::Job" },
        .{ "mod m { pub fn start() {} } fn f() { start(); }", "start", "crate::m::start" },
        .{ "mod m { pub mod api { pub fn start() {} } } fn f() { api::start(); }", "api", "crate::m::api" },
        .{ "mod m { pub struct Job; } use wrong::Job as Work;", "wrong::Job", "crate::m::Job" },
    };
    for (cases) |case| {
        const c = try sample(a, case[0]);
        try t.expectEqual(1, c.faults().len);
        const fault = c.faults()[0];
        const options = try propose(a, .{ .cause = .{ .names = fault.code }, .state = .wrong, .reason = fault.text, .at = .{ .crate = &c, .place = fault.place, .token = @backingInt(fault.token) } });
        try t.expectEqual(1, options.len);
        try t.expect(options[0].kind == .sure);
        const edit = options[0].edits[0];
        try t.expectEqualStrings(case[1], case[0][edit.start..edit.end]);
        try t.expectEqualStrings(case[2], edit.text);
        const fixed = try sample(a, try std.mem.concat(a, u8, &.{ case[0][0..edit.start], edit.text, case[0][edit.end..] }));
        try t.expectEqual(0, fixed.faults().len);
    }
}

test "rust.names only distinct visible candidates in path order" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const c = try sample(a, "mod z { pub struct Job; } mod a { pub struct Job; } mod b { struct Job; } mod alias { pub use crate::a::Job; }");
    const list = try find(a, &c, c.table.root, "Job", false);
    try t.expectEqual(2, list.len);
    try t.expectEqualStrings("crate::a::Job", list[0].path);
    try t.expectEqualStrings("crate::z::Job", list[1].path);
}

test "rust.names missing method imports a trait inside the caller" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = "mod m { pub trait Run { fn run(self); } impl Run for u8 { fn run(self) {} } } fn f(x:u8) { x.run(); }";
    const c = try sample(a, src);
    const ast = c.ast(@fromBackingInt(0));
    for (0..ast.len()) |i| {
        const node: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
        if (ast.tag(node) != .expr_method) continue;
        const options = try propose(a, .{ .cause = .{ .typed = .no_method }, .state = .wrong, .reason = "no_method", .at = .{ .crate = &c, .place = .{ .buffer = @fromBackingInt(0), .node = node } } });
        try t.expectEqual(1, options.len);
        const edit = options[0].edits[0];
        try t.expectEqualStrings(" use crate::m::Run as _;", edit.text);
        try t.expectEqualStrings(" x.run(); }", src[edit.start..]);
        return;
    }
    return error.TestUnexpectedResult;
}
