//! Turn visible paths into local source edits.
const std = @import("std");
const check = @import("../rust/check.zig");
const names = @import("../rust/names/crate.zig");
const ids = @import("../rust/ids.zig");
const tree = @import("../rust/syntax/tree.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Def = ids.Def;
const find = @import("../rust/names/candidates.zig").find;
const heap = std.heap;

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
        if (k >= @backingInt(name) or
            (open != null and k <= open.?) or
            v.tokens.tags[k] != .l_brace or
            v.mate(k) <= @backingInt(name))
        {
            continue;
        }
        if (t.as(.block, node).attrs.len != 0) continue;
        open = k;
    }
    const brace = try c.find(p, open orelse return null) orelse return null;
    const pos = @as(usize, brace.offset) + brace.len;
    return .{
        .word = c.text(c.symbol(p, name)),
        .file = brace.file,
        .start = pos,
        .end = pos,
        .scope = scope orelse c.table.root,
    };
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
            return .{
                .word = word,
                .file = start.file,
                .start = start.offset,
                .end = @as(usize, last.offset) + last.len,
                .scope = scope orelse c.table.root,
            };
        }
        if (t.as(.segment, s).args != .none) return null;
    }
    return null;
}

pub fn propose(a: A, f: check.Fault) ![]const check.Fix {
    const method = f.cause == .typed and f.cause.typed == .no_method;
    if (!method and
        !(f.cause == .names and (f.cause.names == .unresolved_path or f.cause.names == .unresolved_import)))
    {
        return &.{};
    }
    const at = f.at orelse return &.{};
    if (at.place.node == .none or !at.crate.texts.contains(at.place.buffer)) return &.{};
    const target = (if (method)
        try receiver(at)
    else
        try missing(at, f.reason, f.cause.names == .unresolved_import)) orelse return &.{};
    // Only the matching paths survive the diagnostic. Release the module walk before the next fault.
    var scratch = heap.ArenaAllocator.init(@import("../fast/general.zig").general);
    defer scratch.deinit();
    const options = try find(scratch.allocator(), at.crate, target.scope, target.word, method);
    const fixes = try a.alloc(check.Fix, options.len);
    for (options, fixes) |x, *fix| {
        const path = try a.dupe(u8, x.path);
        const edit = try a.alloc(check.Edit, 1);
        edit[0] = .{
            .file = target.file,
            .start = target.start,
            .end = target.end,
            .text = if (method) try std.mem.concat(a, u8, &.{ " use ", path, " as _;" }) else path,
        };
        fix.* = .{ .name = path, .kind = if (options.len == 1) .sure else .choice, .edits = edit };
    }
    return fixes;
}

fn sample(a: A, src: S) !names.Crate {
    const symbols = try a.create(names.Symbols);
    try symbols.init(a);
    return names.build(a, .{
        .id = @fromBackingInt(0),
        .name = "demo",
        .file = "lib.rs",
        .source = src,
        .edition = .rust2021,
        .symbols = symbols,
        .read = struct {
            fn read(_: A, _: S) anyerror!S {
                return error.FileNotFound;
            }
        }.read,
    });
}

test "rust.names qualify missing types, values, path prefixes and imports" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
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
        const options = try propose(a, .{
            .cause = .{ .names = fault.code },
            .state = .wrong,
            .reason = fault.text,
            .at = .{ .crate = &c, .place = fault.place, .token = @backingInt(fault.token) },
        });
        try t.expectEqual(1, options.len);
        try t.expect(options[0].kind == .sure);
        const edit = options[0].edits[0];
        try t.expectEqualStrings(case[1], case[0][edit.start..edit.end]);
        try t.expectEqualStrings(case[2], edit.text);
        const fixed = try sample(
            a,
            try std.mem.concat(a, u8, &.{ case[0][0..edit.start], edit.text, case[0][edit.end..] }),
        );
        try t.expectEqual(0, fixed.faults().len);
    }
}

test "rust.names only distinct visible candidates in path order" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const c = try sample(
        a,
        "mod z { pub struct Job; } mod a { pub struct Job; } mod b { struct Job; } mod alias { pub use crate::a::Job; }",
    );
    const list = try find(a, &c, c.table.root, "Job", false);
    try t.expectEqual(2, list.len);
    try t.expectEqualStrings("crate::a::Job", list[0].path);
    try t.expectEqualStrings("crate::z::Job", list[1].path);
}

test "rust.names missing method imports a trait inside the caller" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = "mod m { pub trait Run { fn run(self); } impl Run for u8 { fn run(self) {} } } fn f(x:u8) { x.run(); }";
    const c = try sample(a, src);
    const ast = c.ast(@fromBackingInt(0));
    for (0..ast.len()) |i| {
        const node: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
        if (ast.tag(node) != .expr_method) continue;
        const options = try propose(a, .{
            .cause = .{ .typed = .no_method },
            .state = .wrong,
            .reason = "no_method",
            .at = .{ .crate = &c, .place = .{ .buffer = @fromBackingInt(0), .node = node } },
        });
        try t.expectEqual(1, options.len);
        const edit = options[0].edits[0];
        try t.expectEqualStrings(" use crate::m::Run as _;", edit.text);
        try t.expectEqualStrings(" x.run(); }", src[edit.start..]);
        return;
    }
    return error.TestUnexpectedResult;
}
