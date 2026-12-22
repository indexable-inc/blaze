//! Puts the edited bodies of functions into a crate that is done, so that a check of the crate after such an edit asks
//! nothing again about its names. A body adds no name that something outside it sees, unless it declares an item.
//!
//! The new body's tokens and nodes go behind those of its file, so each place of the crate stays what it was. Closures
//! and other definitions without a name have no more than their order, so the new ones take the old ones' numbers in
//! that order. What is left over is gone, and what is more goes behind all others.
//! All else is `error.NotSpliced`, and the crate, which can be half changed then, must not be used again.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const syntax = @import("../syntax/tokens.zig");
const source = @import("../syntax/source.zig");
const defs = @import("defs.zig");
const tt = @import("tt.zig");
const known = @import("../symbols.zig").known;
const Attrs = @import("attrs.zig").Attrs;
const Crate = @import("crate.zig").Crate;
const Text = @import("text.zig").Text;
const Scratch = @import("../scratch.zig").Scratch;
const Def = ids.Def;
const Place = defs.Place;
const A = std.mem.Allocator;
const Str = []const u8;

/// How many definitions an edited crate can get before it is read as a new one.
pub const spare = 128;

/// The definitions that a function's own walk made, in its order.
pub const Splice = struct {
    nested: []const Def,
    /// Which of them the new body has.
    taken: std.DynamicBitSetUnmanaged,
    /// All before it are taken.
    first: usize = 0,
    added: *std.ArrayList(Def),

    /// The definition that this one of the new body is, or null for `Crate.add` to make one.
    pub fn next(s: *Splice, c: *Crate, r: defs.Row, m: Attrs) !?Def {
        // What an attribute says of a definition is elsewhere too.
        if (m.places.len != 0) return error.NotSpliced;
        while (s.first < s.nested.len and s.taken.isSet(s.first)) s.first += 1;
        for (s.nested[s.first..], s.first..) |d, i| {
            if (s.taken.isSet(i)) continue;
            const old = c.row(d);
            if (old.kind != r.kind or old.parent != r.parent or old.name != r.name) continue;
            if (!std.meta.eql(old.vis, r.vis) or c.written.get(d.index) != null) return error.NotSpliced;
            s.taken.set(i);
            c.rows.set(d.index, r);
            try c.owners.put(c.work, r.place, c.ast(r.place.buffer).len(), d);
            return d;
        }
        return switch (r.kind) {
            .closure, .anon_const, .opaque_type, .param_impl => null,
            .module, .struct_, .union_, .enum_, .variant, .constructor, .trait, .trait_alias, .type_alias, .foreign_type, .impl, .fn_, .const_, .static, .assoc_type, .assoc_fn, .assoc_const, .field, .param_type, .param_const, .param_lifetime, .use, .extern_crate, .foreign_mod, .global_asm, .macro => error.NotSpliced,
        };
    }
};

/// A function that stands in a file itself, and its braces there.
const Body = struct { def: Def, node: tree.Index, open: u32, close: u32 };

/// Those that are in no other one, by their place.
fn bodies(a: A, c: *const Crate, b: ids.Buffer) ![]const Body {
    var out: std.ArrayList(Body) = .empty;
    const t = c.ast(b);
    const v = c.view(b);
    var at: usize = 0;
    while (std.mem.findScalarPos(tree.Tag, t.kept.tags, at, .item_fn)) |i| {
        at = i + 1;
        const n: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
        const body = t.as(.item_fn, n).body;
        if (body == .none or t.tag(body) != .block) continue;
        const p: Place = .{ .buffer = b, .node = n };
        var d = c.owners.get(p) orelse continue;
        // The future of an `async fn` stands at the same place.
        if (c.row(d).kind == .opaque_type) d = c.row(d).parent;
        const row = c.row(d);
        if ((row.kind != .fn_ and row.kind != .assoc_fn) or !std.meta.eql(row.place, p)) continue;
        const open = @backingInt(t.token(body));
        if (v.tokens.tags[open] != .l_brace) continue;
        try out.append(a, .{ .def = d, .node = n, .open = open, .close = v.mate(open) });
    }
    std.mem.sort(Body, out.items, {}, struct {
        fn before(_: void, x: Body, y: Body) bool {
            return x.open < y.open;
        }
    }.before);
    var kept: usize = 0;
    for (out.items) |x| if (kept == 0 or x.open > out.items[kept - 1].close) {
        out.items[kept] = x;
        kept += 1;
    };
    return out.items[0..kept];
}

fn isDoc(tag: syntax.Tag) bool {
    return tag == .doc_outer or tag == .doc_inner;
}

/// Of the comments that say what an item is for, outside of all bodies. Only a procedural macro can read them, in the file.
fn docs(tokens: *const syntax.Tokens, src: Str, list: []const Body) u64 {
    var h: std.hash.Wyhash = .init(0);
    var next: usize = 0;
    var i: usize = 0;
    while (i < tokens.tags.len) : (i += 1) {
        if (next < list.len and list[next].open == i) {
            i = list[next].close;
            next += 1;
        } else if (isDoc(tokens.tags[i])) {
            const text = source.comment(src, tokens.starts.?.at(i));
            h.update(std.mem.asBytes(&text.len));
            h.update(text);
        }
    }
    return h.final();
}

/// Notes what `into` has to know of a crate whose files are still here, before the crate is kept for later checks.
/// Something read the text of the files in `raw`.
pub fn prepare(backing: A, c: *Crate, raw: *const std.StringHashMapUnmanaged(void)) !void {
    std.debug.assert(c.options.again);
    var arena: std.heap.ArenaAllocator = .init(backing);
    defer arena.deinit();
    var texts = c.texts.iterator();
    while (texts.next()) |e| {
        const text = e.value_ptr;
        const at = &c.sources()[@backingInt(e.key_ptr.*)];
        // Its tokens are not all that somebody saw.
        text.fixed = at.from != .file or text.bytes == null or (text.placed orelse return error.CrateFromImage).load(.monotonic) or raw.contains(text.file);
        if (text.fixed) continue;
        _ = arena.reset(.retain_capacity);
        text.docs = docs(&at.tokens, text.bytes.?, try bodies(arena.allocator(), c, e.key_ptr.*));
    }
}

/// The functions with another body, all that they hold now, and which of that is new. What is `gone` has its row still.
pub const Out = struct { functions: []const Def, nested: []const Def, added: []const Def, gone: []const Def };
const Edit = struct { of: Body, from: u32, to: u32 };

/// `src` is what the file of buffer `b` now has. `keep` lives as long as
/// the crate is used.
pub fn into(keep: A, scratch: *Scratch, c: *Crate, b: ids.Buffer, src: Str) !Out {
    const text = c.texts.getPtr(b) orelse return error.NotSpliced;
    if (text.fixed or c.lost) return error.NotSpliced;
    const top = scratch.mark();
    defer scratch.rewind(top);
    const a = scratch.allocator();
    const old = c.view(b);
    const tokens = try source.lexInto(a, a, c.symbols, src, old.tokens.edition, .unspelled);
    const new = tt.index(a, c.symbols, tokens, b) catch |err| return if (err == error.OutOfMemory) err else error.NotSpliced;
    const list = try bodies(a, c, b);
    const edits = try compare(a, old, new, src, list);
    // How long each body of the new file is differs, but not how many there are.
    if (c.provided.count() != 0) {
        const now = try a.dupe(Body, list);
        var delta: i64 = 0;
        var next: usize = 0;
        for (now) |*x| {
            const was = x.close;
            x.open = @intCast(x.open + delta);
            if (next < edits.len and edits[next].of.node == x.node) {
                delta = @as(i64, edits[next].to) - was;
                next += 1;
            }
            x.close = @intCast(was + delta);
        }
        if (docs(&new.tokens, src, now) != text.docs) return error.NotSpliced;
    }
    const first = try grow(keep, a, c, old, new, src, edits);
    text.* = try .of(keep, text.file, src);
    c.work = keep;
    c.scratch = scratch;
    c.macros = .{};
    c.raw = .empty;
    c.reader = .items;
    c.options.read = unread;
    c.options.queue = null;
    c.options.expander = null;
    c.options.lane = null;
    defer {
        c.work = undefined;
        c.scratch = undefined;
        c.splice = null;
    }
    const before = .{ .faults = c.issues.items.len, .included = c.included, .open = c.total - c.resolved };
    const out = try keep.alloc(Def, edits.len);
    var nested: std.ArrayList(Def) = .empty;
    var added: std.ArrayList(Def) = .empty;
    var gone: std.ArrayList(Def) = .empty;
    var start = first;
    for (edits, out) |x, *d| {
        const old_ones = try replace(keep, a, c, b, x.of, start, src, &added);
        for (old_ones.nested, 0..) |of, i| try (if (old_ones.taken.isSet(i)) &nested else &gone).append(keep, of);
        start += x.to + 1 - x.from;
        d.* = x.of.def;
    }
    try nested.appendSlice(keep, added.items);
    if (added.items.len != 0 or gone.items.len != 0) try relink(keep, a, c, added.items, gone.items);
    const kept = &c.buffers.items[@backingInt(b)].tokens;
    kept.* = try kept.keep(keep);
    // A name that is nowhere is a fault as in a new crate. What leaves the crate open says so there.
    const faults = c.issues.items[before.faults..];
    for (faults) |f| if (f.code.state() != .wrong) return error.NotSpliced;
    if (c.raw.items.len != 0 or c.lost or !std.mem.eql(u8, &c.included, &before.included) or (faults.len == 0 and c.total - c.resolved != before.open))
        return error.NotSpliced;
    return .{ .functions = out, .nested = nested.items, .added = added.items, .gone = gone.items };
}
fn unread(_: A, _: Str) anyerror!Str {
    return error.NotSpliced;
}

/// Walks both files at once, over the bodies too.
fn compare(a: A, old: tt.View, new: tt.View, src: Str, list: []const Body) ![]const Edit {
    var out: std.ArrayList(Edit) = .empty;
    var i: u32 = 0;
    var j: u32 = 0;
    var next: usize = 0;
    // A replaced body leaves an earlier end of the file behind.
    const end = std.mem.findScalar(syntax.Tag, old.tokens.tags, .eof).?;
    while (i <= end) {
        if (j >= new.tokens.tags.len) return error.NotSpliced;
        const opens = next < list.len and list[next].open == i;
        // What the bracket of a body touches is in the body.
        if (!if (opens) try alike(old, new, src, i, j) else try same(old, new, src, i, j)) return error.NotSpliced;
        if (opens) {
            const x = list[next];
            next += 1;
            const close = new.mate(j);
            const equal = close - j == x.close - i and for (i..x.close + 1, j..) |p, q| {
                if (!try same(old, new, src, @intCast(p), @intCast(q))) break false;
            } else true;
            if (!equal) try out.append(a, .{ .of = x, .from = j, .to = close });
            i = x.close;
            j = close;
        }
        i += 1;
        j += 1;
    }
    if (j != new.tokens.tags.len) return error.NotSpliced;
    return out.items;
}

/// Whether two tokens are one.
fn alike(old: tt.View, new: tt.View, src: Str, i: u32, j: u32) !bool {
    const tag = old.tokens.tags[i];
    if (tag != new.tokens.tags[j]) return false;
    const word = old.tokens.text.at(i);
    if (word != new.tokens.text.at(j)) {
        // Only those that a macro reads have their text.
        if (!isDoc(tag) or word == .empty or word != try new.symbols.intern(source.comment(src, new.tokens.starts.?.at(j)))) return false;
    }
    return true;
}

/// And whether both touch what follows alike.
fn same(old: tt.View, new: tt.View, src: Str, i: u32, j: u32) !bool {
    if (!try alike(old, new, src, i, j)) return false;
    const tag = old.tokens.tags[i];
    if (tag == .eof or isDoc(tag)) return true;
    const starts = .{ old.tokens.starts.?, new.tokens.starts.? };
    return starts[0].at(i + 1) - starts[0].at(i) == starts[1].at(j + 1) - starts[1].at(j) or old.adjacent(i) == new.adjacent(j);
}

/// Puts the tokens of the new bodies behind the file's, and says where each old one now stands. Gives the first new one.
fn grow(keep: A, a: A, c: *Crate, old: tt.View, new: tt.View, src: Str, edits: []const Edit) !u32 {
    const n: u32 = @intCast(old.tokens.tags.len);
    var more: usize = 1;
    for (edits) |x| more += x.to + 1 - x.from;
    const total = std.math.cast(u32, n + more) orelse return error.OutOfMemory;
    const tags = try keep.alloc(syntax.Tag, total);
    const words = try a.alloc(ids.Symbol, total);
    const starts = try a.alloc(u32, total);
    var pairs: std.ArrayList([2]u32) = .empty;
    @memcpy(tags[0..n], old.tokens.tags);
    old.tokens.text.copy(words[0..n], 0);
    for (old.tokens.tags, 0..) |_, k| {
        const from: u32 = @intCast(k);
        const m = old.mate(from);
        if (m != from) try pairs.append(a, .{ from, m });
    }
    const at = new.tokens.starts.?;
    var i: u32 = 0;
    var j: u32 = 0;
    for (edits) |x| {
        while (i < x.of.open) : ({
            i += 1;
            j += 1;
        }) starts[i] = at.at(j);
        // Nothing asks for these any more.
        while (i < x.of.close) : (i += 1) starts[i] = at.at(x.from);
        j = x.to;
    }
    while (i < n) : (i += 1) {
        starts[i] = at.at(j);
        if (j + 1 < new.tokens.tags.len) j += 1;
    }
    for (edits) |x| {
        for (x.from..x.to + 1) |k| {
            tags[i] = new.tokens.tags[k];
            words[i] = new.tokens.text.at(k);
            starts[i] = at.at(k);
            const m = new.mate(@intCast(k));
            if (m != k) try pairs.append(a, .{ i, i - @as(u32, @intCast(k)) + m });
            i += 1;
        }
    }
    tags[i] = .eof;
    words[i] = .empty;
    starts[i] = @intCast(src.len);
    std.debug.assert(i + 1 == total);
    const to = &c.buffers.items[@backingInt(old.buffer)];
    to.tokens.tags = tags;
    to.tokens.text = .{ .all = words };
    const near = try @TypeOf(at).of(keep, starts);
    to.tokens.starts = near;
    var near_mates: @import("../../store/sparse.zig").Sparse(u16).Builder = try .init(keep, total, pairs.items.len);
    const mates: tt.View.Mates = try .of(keep, &near_mates, pairs.items);
    c.mates.items[@backingInt(old.buffer)] = mates;
    return n;
}

/// Parses the body whose tokens start at `start` and gives it to its function.
fn replace(keep: A, a: A, c: *Crate, b: ids.Buffer, f: Body, start: u32, src: Str, added: *std.ArrayList(Def)) !Splice {
    const buffer = &c.buffers.items[@backingInt(b)];
    const first = buffer.tree.len();
    const lists = buffer.tree.lists;
    // The parser adds to it, and what it leaves behind is its own.
    buffer.tree.lists = try lists.clone(keep);
    const Parser = @import("../syntax/parse.zig").Parser;
    var state: Parser = .{ .a = keep, .tokens = &buffer.tokens, .tree = buffer.tree, .pos = start, .current = .l_brace, .full = true };
    const body = @import("../syntax/stmts.zig").block(&state, .plain, .none) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else error.NotSpliced;
    if (state.pos != c.view(b).mate(start) + 1 or state.tree.errors.items.len != 0) return error.NotSpliced;
    buffer.tree = state.tree;
    for (first..buffer.tree.len()) |i| {
        const n: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
        if (buffer.tree.tag(n) != .attr) continue;
        // It would add nodes while somebody holds the tree.
        const path = buffer.tree.as(.path, buffer.tree.as(.attr, n).path);
        if (path.segments.len == 1 and buffer.tokens.text.at(@backingInt(buffer.tree.token(buffer.tree.list(path.segments)[0]))) == known("cfg_attr")) return error.NotSpliced;
    }
    try @import("files.zig").spell(a, &buffer.tree, &buffer.tokens, c.symbols, src, start, first);
    const moved = try keep.alloc(tree.Tree.Body, buffer.tree.bodies.len + 1);
    @memcpy(moved[0 .. moved.len - 1], buffer.tree.bodies);
    moved[moved.len - 1] = .{ .function = f.node, .body = body };
    buffer.tree.bodies = moved;

    var nested: std.ArrayList(Def) = .empty;
    try within(a, c, f.def, &nested);
    std.mem.sort(Def, nested.items, {}, struct {
        fn before(_: void, x: Def, y: Def) bool {
            return x.index < y.index;
        }
    }.before);
    var s: Splice = .{ .nested = nested.items, .taken = try .initEmpty(a, nested.items.len), .added = added };
    c.splice = &s;
    defer c.splice = null;
    try @import("late.zig").resolve(a, c, f.def);
    return s;
}

/// Says anew what lies in each definition that got or lost one.
fn relink(keep: A, a: A, c: *Crate, added: []const Def, gone: []const Def) !void {
    var without: std.AutoHashMapUnmanaged(Def, void) = .empty;
    for (gone) |d| try without.put(a, d, {});
    var more: std.AutoArrayHashMapUnmanaged(Def, std.ArrayList(Def)) = .empty;
    for (gone) |d| if (!without.contains(c.row(d).parent)) try more.put(a, c.row(d).parent, .empty);
    // The new ones have the highest numbers, in their order.
    for (added) |d| {
        const e = try more.getOrPutValue(a, c.row(d).parent, .empty);
        try e.value_ptr.append(a, d);
    }
    const ranges = try keep.alloc(@TypeOf(c.ranges[0]), c.rows.len);
    @memcpy(ranges[0..c.ranges.len], c.ranges);
    @memset(ranges[c.ranges.len..], .{});
    var edges: std.ArrayList(Def) = .empty;
    try edges.appendSlice(a, c.edges);
    for (more.keys(), more.values()) |parent, list| {
        const start = edges.items.len;
        const old = ranges[parent.index];
        for (c.edges[old.start..][0..old.len]) |d| if (!without.contains(d)) try edges.append(a, d);
        try edges.appendSlice(a, list.items);
        ranges[parent.index] = .{ .start = start, .len = edges.items.len - start };
    }
    c.ranges = ranges;
    c.edges = try keep.dupe(Def, edges.items);
}

fn within(a: A, c: *const Crate, d: Def, out: *std.ArrayList(Def)) !void {
    for (c.children(d)) |x| {
        switch (c.row(x).kind) {
            .closure, .anon_const, .opaque_type, .param_impl => try out.append(a, x),
            // The declaration was read before.
            .param_type, .param_const, .param_lifetime => {},
            .module, .struct_, .union_, .enum_, .variant, .constructor, .trait, .trait_alias, .type_alias, .foreign_type, .impl, .fn_, .const_, .static, .assoc_type, .assoc_fn, .assoc_const, .field, .use, .extern_crate, .foreign_mod, .global_asm, .macro => return error.NotSpliced,
        }
        try within(a, c, x, out);
    }
}
