//! Convert promises in source order, including cfg-disabled functions.
//! Parse the proposed source again before exposing any edit.
const std = @import("std");
const tt = @import("../rust/names/tt.zig");
const syntax = @import("../rust/syntax/tree.zig");
const Source = @import("../rust/syntax/source.zig").File;
const effects = @import("../rust/effect.zig");
const Edit = @import("../rust/check.zig").Edit;
const A = std.mem.Allocator;
const S = []const u8;
const Row = effects.Row;
const apply = @import("recheck.zig").apply;
const ArrayList = std.ArrayList;
const mem = std.mem;
const testing = std.testing;

const Promise = struct {
    checked: Row = 0,
    trusted: Row = 0,
    exceptions: Row = 0,

    fn effective(p: Promise, inherited: Row) Promise {
        const checked = p.checked | (inherited & ~p.exceptions);
        return .{ .checked = checked, .trusted = p.trusted & ~checked };
    }
};

const Function = struct { node: syntax.Index, name: S, promise: Promise, body: bool };
const File = struct {
    view: tt.View,
    tree: syntax.Tree,
    functions: []const Function,
    defaults: Row,
    closed: bool,

    fn parse(a: A, original: Source) !File {
        const syms = try a.create(tt.Symbols);
        try syms.init(a);
        // Migration starts in the source dialect. Older packages can still
        // have reference receivers and unnamed unsafe blocks.
        const parser = @import("../rust/syntax/parse.zig");
        var file = original;
        var view = try tt.lexInto(a, a, syms, file);
        var parsed = try parser.parseFull(a, &view.tokens);
        for ([_]@import("../rust/ids.zig").Edition{ .rust2024, .blaze }) |edition| {
            if (parsed.tree.faults().len == 0 and parsed.tree.tag(.none) == .root) break;
            file.edition = edition;
            view = try tt.lexInto(a, a, syms, file);
            parsed = try parser.parseFull(a, &view.tokens);
        }
        const t = &parsed.tree;
        if (t.faults().len != 0 or t.tag(.none) != .root) return error.InvalidSourceEdit;
        var f: File = .{ .view = view, .tree = t.*, .functions = &.{}, .defaults = 0, .closed = true };
        f.defaults = (try f.promise(t.as(.root, .none).attrs)).checked;
        var list: ArrayList(Function) = .empty;
        for (1..t.len()) |i| {
            const n: syntax.Index = @fromBackingInt(@intCast(i));
            const tag = t.tag(n);
            // An external module or expansion can contain functions we cannot exempt here.
            if ((tag == .item_mod and t.as(.item_mod, n).inline_ == .file) or
                tag == .item_macro_call or
                tag == .item_macro_rules or
                tag == .item_macro)
            {
                f.closed = false;
            }
            if (tag != .item_fn) continue;
            const fun = t.as(.item_fn, n);
            try list.append(a, .{
                .node = n,
                .name = view.word(@backingInt(fun.name)),
                .promise = try f.promise(fun.attrs),
                .body = fun.body != .none,
            });
        }
        f.functions = list.items;
        return f;
    }

    fn mark(f: File, n: syntax.Index) ?effects.Mark {
        if (f.tree.tag(n) != .attr) return null;
        const path = f.tree.as(.path, f.tree.as(.attr, n).path);
        const parts = f.tree.list(path.segments);
        if (parts.len != 2 or !mem.eql(u8, f.view.word(@backingInt(f.tree.token(parts[0]))), "blaze")) return null;
        return effects.mark(f.view.word(@backingInt(f.tree.token(parts[1]))));
    }

    fn promise(f: File, attrs: syntax.List) !Promise {
        var p: Promise = .{};
        for (f.tree.list(attrs)) |n| {
            const m = f.mark(n) orelse continue;
            const args = f.tree.as(.attr, n).args;
            var bits = ~effects.limit(m);
            var trusted = args.start != args.end;
            if (m == .limit or m == .may) {
                const list = try effects.arguments(f.view.symbols, f.view.tokens, args, m);
                bits = list.bits;
                trusted = list.trust != null;
            }
            if (m == .may) p.exceptions |= bits else if (trusted) p.trusted |= bits else p.checked |= bits;
        }
        return p;
    }

    fn majority(f: File) Row {
        if (!f.closed) return 0;
        var result: Row = 0;
        for (std.enums.values(effects.Effect)) |e| {
            const bit = effects.bit(e);
            // A parent file can already require io through sans_io. A new
            // may(io) here would erase that obligation.
            if (bit & f.defaults != 0 or e == .io) continue;
            var count: usize = 0;
            var total: usize = 0;
            for (f.functions) |fun| {
                if (!fun.body) continue;
                total += 1;
                if (fun.promise.checked & bit != 0) count += 1;
            }
            if (count * 2 > total) result |= bit;
        }
        return result;
    }

    fn verify(before: File, after: File) !void {
        if (before.functions.len != after.functions.len) return error.InvalidSourceEdit;
        for (before.functions, after.functions) |x, y| {
            if (!mem.eql(u8, x.name, y.name) or
                x.body != y.body or
                !std.meta.eql(
                    x.promise.effective(if (x.body) before.defaults else 0),
                    y.promise.effective(if (y.body) after.defaults else 0),
                ))
            {
                return error.InvalidSourceEdit;
            }
        }
    }
};

// Keep trust reasons, cfg_attr conditions and parameter attributes in place.
// Use tokens so examples in comments and strings are left alone.
fn remaining(a: A, file: Source) !S {
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    const view = try tt.lexInto(a, a, syms, file);
    const tags = view.tokens.tags;
    const starts = view.tokens.starts.?;
    var edits: ArrayList(Edit) = .empty;
    var i: u32 = 3;
    while (i + 1 < tags.len) : (i += 1) {
        if (tags[i - 1] != .colon_colon or !mem.eql(u8, view.word(i - 2), "blaze")) continue;
        if (tags[i - 3] != .l_bracket and tags[i - 3] != .comma) continue;
        const m = effects.mark(view.word(i)) orelse continue;
        const bits = ~effects.limit(m);
        if (bits == 0) continue;
        const label = try attribute(a, bits, "limit(");
        const trusted = tags[i + 1] == .l_paren;
        const text = if (trusted)
            try std.fmt.allocPrint(a, "{s},{s}", .{
                label[0 .. label.len - 2],
                if (starts.at(i + 2) == starts.at(i + 1) + 1) @as(S, " ") else "",
            })
        else
            label[0 .. label.len - 1];
        const end = if (trusted) starts.at(i + 1) + 1 else starts.at(i) + view.word(i).len;
        try change(a, &edits, file.bytes, starts.at(i), end, text);
    }
    return apply(a, file.bytes, edits.items);
}

fn attribute(a: A, bits: Row, prefix: S) !S {
    var out: ArrayList(u8) = .empty;
    try out.appendSlice(a, prefix);
    var sep: S = "";
    for (std.enums.values(effects.Effect)) |e| {
        if (bits & effects.bit(e) == 0) continue;
        try out.appendSlice(a, sep);
        try out.appendSlice(a, effects.word(e));
        sep = ", ";
    }
    try out.appendSlice(a, ")]");
    return out.items;
}

fn change(a: A, edits: *ArrayList(Edit), bytes: S, start: usize, end: usize, text: S) !void {
    try edits.append(a, .{ .file = "", .original = bytes, .start = start, .end = end, .text = text });
}

fn migrate(a: A, file: Source) !S {
    const f = try File.parse(a, file);
    const bytes = file.bytes;
    const scope = f.majority();
    const starts = f.view.tokens.starts.?;
    var edits: ArrayList(Edit) = .empty;
    for (f.functions) |fun| {
        const item = f.tree.as(.item_fn, fun.node);
        const inherited = if (fun.body) scope else 0;
        var local: Row = 0;
        for (f.tree.list(item.attrs)) |n| {
            const m = f.mark(n) orelse continue;
            const args = f.tree.as(.attr, n).args;
            if (effects.limit(m) == effects.all or args.start != args.end) continue;
            const at = starts.at(@backingInt(f.tree.token(n)));
            const start = if (mem.lastIndexOfScalar(u8, bytes[0..at], '\n')) |j| j + 1 else 0;
            const end = starts.at(@backingInt(args.end)) + 1;
            if (mem.trim(u8, bytes[start..at], " \t").len != 0 or end >= bytes.len or bytes[end] != '\n') continue;
            try change(a, &edits, bytes, start, end + 1, "");
            local |= ~effects.limit(m);
        }
        const deny = local & ~inherited & ~(if (fun.body) f.defaults else @as(Row, 0));
        const may = inherited & ~fun.promise.checked;
        if (deny == 0 and may == 0) continue;
        const at = starts.at(@backingInt(f.tree.token(fun.node)));
        const start = if (mem.lastIndexOfScalar(u8, bytes[0..at], '\n')) |j| j + 1 else 0;
        const indent = bytes[start..at];
        const pad = if (mem.trim(u8, indent, " \t").len == 0) indent else "";
        var text: ArrayList(u8) = .empty;
        if (deny != 0) try text.print(a, "{s}\n{s}", .{ try attribute(a, deny, "#[blaze::limit("), pad });
        if (may != 0) try text.print(a, "{s}\n{s}", .{ try attribute(a, may, "#[blaze::may("), pad });
        try change(a, &edits, bytes, at, at, text.items);
    }
    var prepend = scope != 0;
    if (prepend) {
        for (f.tree.list(f.tree.as(.root, .none).attrs)) |n| {
            if (f.mark(n) != .sans_io) continue;
            const start = starts.at(@backingInt(f.tree.token(n)));
            const end = starts.at(@backingInt(f.tree.as(.attr, n).args.end)) + 1;
            try change(a, &edits, bytes, start, end, try attribute(a, scope | effects.bit(.io), "#![blaze::limit("));
            prepend = false;
            break;
        }
    }
    var result = file;
    result.bytes = try apply(a, bytes, edits.items);
    const body = try remaining(a, result);
    result.bytes = if (!prepend)
        body
    else
        try std.fmt.allocPrint(a, "{s}\n{s}", .{ try attribute(a, scope, "#![blaze::limit("), body });
    try f.verify(try File.parse(a, result));
    return result.bytes;
}

pub fn run(io: std.Io, args: []const S, out: *std.Io.Writer) !u8 {
    const dir = std.Io.Dir.cwd();
    var failed = false;
    for (args) |path| {
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const scratch = arena.allocator();
        const bytes = try dir.readFileAlloc(io, path, scratch, .limited(64 * 1024 * 1024));
        const result = migrate(scratch, .{ .path = path, .bytes = bytes, .edition = .blaze2027 }) catch |err| {
            try out.print("{s} {t}\n", .{ path, err });
            failed = true;
            continue;
        };
        if (!mem.eql(u8, result, bytes)) try dir.writeFile(io, .{ .sub_path = path, .data = result });
    }
    return @intFromBool(failed);
}

test "migration preserves every checked and trusted effect including exceptions" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const source =
        \\#[blaze::noalloc]
        \\fn a() {}
        \\#[blaze::noalloc]
        \\fn b() {}
        \\#[blaze::nopanic]
        \\#[blaze::noalloc(trusted = "foreign contract")]
        \\fn c() {}
    ;
    const result = try migrate(arena.allocator(), .{ .path = "limits.bl", .bytes = source, .edition = .blaze2027 });
    try testing.expect(mem.startsWith(u8, result, "#![blaze::limit(alloc)]"));
    try testing.expect(mem.indexOf(u8, result, "#[blaze::may(alloc)]") != null);
    const method = try migrate(arena.allocator(), .{
        .path = "limits.bl",
        .bytes = "impl T {\n    #[blaze::noalloc]\n    fn get(&self) {}\n}\n",
        .edition = .blaze2027,
    });
    try testing.expectEqualStrings("#![blaze::limit(alloc)]\nimpl T {\n    fn get(&self) {}\n}\n", method);
}
