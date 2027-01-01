//! Puts the edited bodies of functions, and new functions, into a crate that is done, so that a check of the crate
//! after such an edit asks nothing again about its names. A body adds no name that something outside it sees, unless it
//! declares an item. A new function in a module does, but the crate was checked without a fault before, so every name
//! in it meant something: only one that is written somewhere already can mean something else now, and that is refused.
//!
//! The new tokens and nodes go behind those of its file, so each place of the crate stays what it was. Closures and
//! other definitions without a name have no more than their order, so the new ones take the old ones' numbers in that
//! order. What is left over is gone, and what is more goes behind all others. The items in a body are all gone, and
//! those of the new one are new: only the body can name them. Whoever has an index of impls renews it, for an impl in a
//! body counts everywhere. All else is `error.NotSpliced`, and the crate, which can be half changed then, must not be
//! used again.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const syntax = @import("../syntax/tokens.zig");
const source = @import("../syntax/source.zig");
const defs = @import("defs.zig");
const tt = @import("tt.zig");
const known = @import("../symbols.zig").known;
const Attrs = @import("attrs.zig").Attrs;
const gates = @import("gates.zig");
const Crate = @import("crate.zig").Crate;
const Text = @import("text.zig").Text;
const Scratch = @import("../scratch.zig").Scratch;
const Def = ids.Def;
const Place = defs.Place;
const A = std.mem.Allocator;
const Str = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

/// How many definitions an edited crate can get before it is read as a new one.
pub const spare = 1024;

/// The definitions that a function's own walk made, in its order.
pub const Splice = struct {
    nested: []const Def,
    /// Which of them the new body has.
    taken: std.DynamicBitSetUnmanaged,
    /// All before it are taken.
    first: usize = 0,
    added: *ArrayList(Def),
    /// The function itself is new.
    whole: bool = false,
    /// The definitions from here on are new.
    fresh: usize,

    /// The definition that this one of the new body is, or null for `Crate.add` to make one.
    pub fn next(s: *Splice, c: *Crate, r: defs.Row, m: Attrs) !?Def {
        for (m.places) |at| if (!plain(c, at)) return error.NotSpliced;
        const inside = r.parent.index >= s.fresh;
        switch (r.kind) {
            .closure, .anon_const, .opaque_type, .param_impl => {},
            // A block with items has no name.
            .module => return if (inside or r.name == .empty) null else error.NotSpliced,
            .use, .static, .const_, .macro => return if (inside) null else error.NotSpliced,
            .struct_,
            .union_,
            .enum_,
            .variant,
            .constructor,
            .field,
            .trait,
            .trait_alias,
            .type_alias,
            .assoc_type,
            .assoc_const,
            => return if (inside) null else error.NotSpliced,
            // Of two impls the later one is at fault, and a new function has no place among the others.
            .impl => return if (inside and !s.whole) null else error.NotSpliced,
            .fn_, .assoc_fn, .param_type, .param_const, .param_lifetime => return if (s.whole or inside)
                null
            else
                error.NotSpliced,
            // The crate has lists of these, or names them outside.
            .foreign_type, .extern_crate, .foreign_mod, .global_asm => return error.NotSpliced,
        }
        // A row that is taken keeps the attributes that it had. Those behind a new one are new too, for the order.
        if (m.places.len != 0) {
            s.first = s.nested.len;
            return null;
        }
        while (s.first < s.nested.len and s.taken.isSet(s.first)) s.first += 1;
        for (s.nested[s.first..], s.first..) |d, i| {
            if (s.taken.isSet(i) or c.attrs(d).len != 0) continue;
            const old = c.row(d);
            if (old.kind != r.kind or old.parent != r.parent or old.name != r.name) continue;
            // Only the body sees these, so `vis` is no more than the block around it, which can be a new one.
            s.taken.set(i);
            c.rows.set(d.index, r);
            // One that did not move is recorded already, and two closures of an async one share a place.
            if (!std.meta.eql(old.place, r.place)) {
                try c.owners.put(c.work, r.place, c.ast(r.place.buffer).len(), d);
            }
            return d;
        }
        return null;
    }
};

/// Whether all that an attribute says of a definition is asked of the definition. Others also stand in a list of the
/// crate, which only a new crate gets.
fn plain(c: *const Crate, at: Place) bool {
    const t = c.ast(at.buffer);
    if (t.tag(at.node) == .doc) return true;
    if (t.tag(at.node) != .attr) return false;
    const path = t.as(.path, t.as(.attr, at.node).path);
    if (path.segments.len != 1 or path.global != .no) return false;
    const word = c.view(at.buffer).tokens.text.at(@backingInt(t.token(t.list(path.segments)[0])));
    inline for (.{
        "allow", "warn",   "deny", "forbid",   "expect", "cfg",
        "doc",   "inline", "cold", "must_use", "repr",   "non_exhaustive",
    }) |name| {
        if (word == known(name)) return true;
    }
    return false;
}

/// A function that stands in a file itself, and its braces there. Or an item without a definition, which its attributes
/// left out: nobody reads what is in its braces, but it has to parse.
const Body = struct { def: Def, node: tree.Index, open: u32, close: u32 };

/// By their place.
fn bodies(a: A, c: *const Crate, b: ids.Buffer) ![]const Body {
    var out: ArrayList(Body) = .empty;
    const t = c.ast(b);
    const v = c.view(b);
    var at: usize = 0;
    while (mem.findScalarPos(tree.Tag, t.kept.tags, at, .item_fn)) |i| {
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
    for (c.left.items) |p| {
        if (p.buffer == b) {
            var open = @backingInt(t.token(p.node));
            switch (t.get(p.node)) {
                .item_fn => |x| if (x.body == .none or t.tag(x.body) != .block) continue else {
                    open = @backingInt(t.token(x.body));
                },
                .item_mod => |x| if (x.inline_ != .inline_) continue,
                .item_impl, .item_trait => {},
                else => continue,
            }
            while (v.tokens.tags[open] != .l_brace) open += 1;
            try out.append(a, .{ .def = .none, .node = p.node, .open = open, .close = v.mate(open) });
        }
    }
    mem.sort(Body, out.items, {}, struct {
        fn before(_: void, x: Body, y: Body) bool {
            return x.open < y.open;
        }
    }.before);
    return out.items;
}

/// Those that are in no other one of the list.
fn outer(a: A, list: []const Body) ![]const Body {
    var out: ArrayList(Body) = .empty;
    for (list) |x| if (out.items.len == 0 or x.open > out.items[out.items.len - 1].close) try out.append(a, x);
    return out.items;
}

fn isDoc(tag: syntax.Tag) bool {
    return tag == .doc_outer or tag == .doc_inner;
}

/// A place between two items of a module, or of an impl without a trait.
const Slot = struct {
    /// The token that comes next.
    at: u32,
    parent: Def,
    after: tree.Index = .none,

    /// What the place knows of `macro_rules!`: the same as the item after it, or as the end of all of them.
    fn site(s: Slot, c: *const Crate, b: ids.Buffer) !Crate.Snapshot {
        if (s.after == .none) return c.ends.get(s.parent) orelse error.NotSpliced;
        const p: Place = .{ .buffer = b, .node = s.after };
        return if (c.owners.get(p)) |d| c.sites.items[own(c, d).index] else c.stops.get(p) orelse error.NotSpliced;
    }
};

/// The item that stands where `d` does. The future of an `async fn` stands at the same place.
fn own(c: *const Crate, d: Def) Def {
    return if (c.row(d).kind == .opaque_type) c.row(d).parent else d;
}

/// By their place.
fn slots(a: A, c: *const Crate, b: ids.Buffer) ![]const Slot {
    var out: ArrayList(Slot) = .empty;
    const t = c.ast(b);
    const root: tree.Index = @fromBackingInt(@as(
        u32,
        @intCast(mem.findScalar(tree.Tag, t.kept.tags, .root) orelse return &.{}),
    ));
    try between(
        a,
        c,
        b,
        t.as(.root, root).items,
        @intCast(mem.findScalar(syntax.Tag, c.view(b).tokens.tags, .eof).?),
        &out,
    );
    return out.items;
}

fn between(a: A, c: *const Crate, b: ids.Buffer, items: tree.List, end: u32, out: *ArrayList(Slot)) !void {
    const t = c.ast(b);
    // One without an item that is there has no definition to ask.
    const parent = for (t.list(items)) |n| {
        if (c.owners.get(.{ .buffer = b, .node = n })) |d| break c.row(own(c, d)).parent;
    } else return;
    for (t.list(items)) |n| {
        var at = @backingInt(t.token(n));
        switch (t.get(n)) {
            inline else => |x| if (@hasField(@TypeOf(x), "attrs")) {
                if (x.attrs.len != 0) at = @min(at, @backingInt(t.token(t.list(x.attrs)[0])));
            },
        }
        try out.append(a, .{ .at = at, .parent = parent, .after = n });
        if (t.tag(n) == .item_impl) {
            const x = t.as(.item_impl, n);
            if (x.trait == .none and x.items.len != 0) {
                const v = c.view(b);
                const first = @backingInt(t.token(t.list(x.items)[0]));
                var open = @backingInt(t.token(n));
                while (v.tokens.tags[open] != .l_brace or v.mate(open) < first) open += 1;
                try between(a, c, b, x.items, v.mate(open), out);
            }
            continue;
        }
        if (t.tag(n) != .item_mod) continue;
        const inside = t.as(.item_mod, n);
        if (inside.inline_ != .inline_) continue;
        const v = c.view(b);
        const open = @backingInt(inside.name) + 1;
        if (v.tokens.tags[open] == .l_brace) try between(a, c, b, inside.items, v.mate(open), out);
    }
    try out.append(a, .{ .at = end, .parent = parent });
}

/// The last token and the name of a function without attributes that starts at `from`, if one does.
fn function(v: tt.View, from: u32) ?struct { to: u32, name: ids.Symbol } {
    const tags = v.tokens.tags;
    var i = from;
    while (tags[i] == .doc_outer) i += 1;
    if (tags[i] == .kw_pub) i = if (tags[i + 1] == .l_paren) v.mate(i + 1) + 1 else i + 1;
    while (true) : (i += 1) switch (tags[i]) {
        .kw_const, .kw_async, .kw_unsafe => {},
        .kw_fn => break,
        else => return null,
    };
    if (tags[i + 1] == .eof) return null;
    const name = v.tokens.text.at(i + 1);
    i += 2;
    while (true) : (i += 1) switch (tags[i]) {
        .l_paren, .l_bracket => i = v.mate(i),
        .l_brace => return .{ .to = v.mate(i), .name = name },
        .r_brace, .semi, .eof => return null,
        else => {},
    };
}

/// Of the comments that say what an item is for, outside of all bodies. Only a procedural macro can read them, in the
/// file.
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
            h.update(mem.asBytes(&text.len));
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
        text.fixed = at.from != .file or
            text.bytes == null or
            (text.placed orelse return error.CrateFromImage).load(.monotonic) or
            raw.contains(text.file);
        if (text.fixed) continue;
        _ = arena.reset(.retain_capacity);
        text.docs = docs(
            &at.tokens,
            text.bytes.?,
            try outer(arena.allocator(), try bodies(arena.allocator(), c, e.key_ptr.*)),
        );
    }
}

/// The functions with another body, all that they hold now, and which of that is new. What is `gone` has its row still.
/// `around` got something that has a name.
pub const Out = struct {
    functions: []const Def,
    nested: []const Def,
    added: []const Def,
    gone: []const Def,
    around: []const Def,
};
/// Tokens `from` to `to` of the new file, for the body `of` or for a new function at the empty place that `of` is then.
const Edit = struct { of: Body, from: u32, to: u32, new: ?struct { slot: Slot, name: ids.Symbol } = null };
/// What a buffer of the crate comes from now.
pub const File = struct { buffer: ids.Buffer, src: Str };

/// `program` are its crates, `written` is what stood in them, `macros` answers the calls of procedural macros, and `keep`
/// lives as long as they are used.
pub fn into(
    keep: A,
    scratch: *Scratch,
    c: *Crate,
    program: []const *const Crate,
    written: Written,
    macros: ?@import("proc.zig").Expander,
    changed: []const File,
) !Out {
    // Where a macro remembers calls, those behind an edited one can get another answer.
    if (c.lost or c.remembered) return error.NotSpliced;
    const top = scratch.mark();
    defer scratch.rewind(top);
    const a = scratch.allocator();
    const Work = struct { new: tt.View, edits: []const Edit, text: Text, start: u32 = 0 };
    const works = try a.alloc(Work, changed.len);
    var names: std.AutoHashMapUnmanaged(ids.Symbol, void) = .empty;
    for (changed, works) |file, *w| {
        const text = c.texts.getPtr(file.buffer) orelse return error.NotSpliced;
        if (text.fixed) return error.NotSpliced;
        const old = c.view(file.buffer);
        const tokens = try source.lexInto(a, a, c.symbols, .{
            .path = text.file,
            .bytes = file.src,
            .edition = old.tokens.edition,
            .docs = .unspelled,
        });
        const new = tt.index(a, c.symbols, tokens, file.buffer) catch |err|
            return if (err == error.OutOfMemory) err else error.NotSpliced;
        var now: ArrayList(Body) = .empty;
        const all = try bodies(a, c, file.buffer);
        const list = try outer(a, all);
        const now_text: Text = try .of(keep, text.file, file.src);
        const edits = try renumbered(
            a,
            c,
            file.buffer,
            new,
            now_text,
            list,
            try compare(a, old, new, file.src, list, all, try slots(a, c, file.buffer), &now),
        );
        if (c.provided.count() != 0 and docs(&new.tokens, file.src, now.items) != text.docs) return error.NotSpliced;
        for (edits) |x| {
            if (x.new == null and x.of.def == Def.none) {
                const again = try @import("../syntax/parse.zig").parseFull(a, &new.tokens);
                if (again.tree.faults().len != 0) return error.NotSpliced;
                break;
            }
        }
        for (edits) |x| {
            if (x.new) |f| {
                if (written.has(f.name)) return error.NotSpliced;
                try names.put(a, f.name, {});
            }
        }
        w.* = .{ .new = new, .edits = edits, .text = now_text };
    }

    c.work = keep;
    c.table.a = keep;
    c.table.noting = true;
    c.scratch = scratch;
    // It asks for no file, and what it adds stays as long as the crate.
    var files: @import("files.zig").Files = .{
        .a = c.a,
        .texts = .{ .kept = c.a },
        .symbols = c.symbols,
        .edition = c.options.edition,
        .cfg = c.unkeyed.cfg,
        .read = unread,
    };
    c.files = &files;
    c.macros = .{};
    c.raw = .empty;
    c.reader = .items;
    c.options.read = unread;
    c.unkeyed.queue = null;
    c.unkeyed.expander = macros;
    c.unkeyed.lane = null;
    defer {
        c.unkeyed.expander = null;
        c.work = undefined;
        c.table.a = undefined;
        c.table.noting = false;
        c.scratch = undefined;
        c.files = undefined;
        c.splice = null;
    }
    const before = .{ .faults = c.issues.items.len, .included = c.included, .open = c.total - c.resolved };
    const fresh = c.rows.len;
    const read_before: gates.From = try .now(a, c);
    var functions: ArrayList(Def) = .empty;
    var nested: ArrayList(Def) = .empty;
    var added: ArrayList(Def) = .empty;
    var gone: ArrayList(Def) = .empty;
    var around: ArrayList(Def) = .empty;
    for (changed, works) |file, *w| {
        w.start = try grow(keep, a, c, c.view(file.buffer), w.new, file.src, w.edits);
        c.texts.getPtr(file.buffer).?.* = w.text;
    }
    // Any body can name a new function.
    for (changed, works) |file, w| {
        var start = w.start;
        for (w.edits) |x| {
            if (x.new) |f| {
                try functions.append(keep, try add(keep, a, c, file, f.slot, start, start + x.to - x.from, &added));
                try around.append(keep, f.slot.parent);
            }
            start += x.to + 1 - x.from;
        }
    }
    // An import in a crate above that takes all of a module takes a new one too, and that crate is done.
    if (names.count() != 0) for (program) |other| other.invalidateFound();
    var it = names.keyIterator();
    while (it.next()) |name| {
        for (program) |other| if (other != c and other.table.takes(&c.table, .values, name.*)) return error.NotSpliced;
    }
    for (functions.items) |d| {
        var s: Splice = .{ .nested = &.{}, .taken = .{}, .added = &added, .whole = true, .fresh = fresh };
        c.splice = &s;
        defer c.splice = null;
        try walk(a, c, d, &added);
    }
    for (changed, works) |file, w| {
        var start = w.start;
        for (w.edits) |x| {
            if (x.new == null and x.of.def != Def.none) {
                const old_ones = try replace(keep, a, c, file.buffer, x.of, start, file.src, &added);
                for (old_ones.nested, 0..) |of, i| {
                    try (if (old_ones.taken.isSet(i)) &nested else &gone).append(keep, of);
                }
                try functions.append(keep, x.of.def);
            }
            start += x.to + 1 - x.from;
        }
    }
    try c.endImports();
    var named = c.table.named.keyIterator();
    // The impls of a crate count once a path names it. One with procedural macros gives nothing but those.
    while (named.next()) |root| if (!c.loads(root.owner()) and !c.home(root.*).procedural) return error.NotSpliced;
    for (added.items) |d| if (c.row(d).kind == .module) try c.scoped(d);
    try nested.appendSlice(keep, added.items);
    if (added.items.len != 0 or gone.items.len != 0) try relink(keep, a, c, added.items, gone.items);
    for (changed) |file| {
        const kept = &c.buffers.items[@backingInt(file.buffer)].tokens;
        kept.* = try kept.keep(keep);
    }
    if (c.options.libraries.len != 0) try gates.checkFrom(a, c, read_before);
    // A name that is nowhere is a fault as in a new crate. What leaves the crate open says so there.
    const faults = c.issues.items[before.faults..];
    for (faults) |f| if (f.code.state() != .wrong) return error.NotSpliced;
    if (c.raw.items.len != 0 or
        c.lost or
        c.remembered or
        !mem.eql(u8, &c.included, &before.included) or
        (faults.len == 0 and c.total - c.resolved != before.open))
        return error.NotSpliced;
    return .{
        .functions = functions.items,
        .nested = nested.items,
        .added = added.items,
        .gone = gone.items,
        .around = around.items,
    };
}

/// Which names stand somewhere in the crates of a program, also in what a macro gave, by their number.
pub const Written = struct {
    bits: []const u64,

    pub fn of(a: A, crates: []const *const Crate) !Written {
        var bits: ArrayList(u64) = .empty;
        for (crates) |c| {
            for (c.sources()) |x| {
                for (0..x.tokens.tags.len) |i| {
                    const word = @backingInt(x.tokens.text.at(i));
                    if (word / 64 >= bits.items.len) try bits.appendNTimes(a, 0, word / 64 + 1 - bits.items.len);
                    bits.items[word / 64] |= @as(u64, 1) << @intCast(word % 64);
                }
            }
        }
        return .{ .bits = bits.items };
    }

    fn has(w: Written, name: ids.Symbol) bool {
        const word = @backingInt(name);
        return word / 64 < w.bits.len and w.bits[word / 64] >> @intCast(word % 64) & 1 != 0;
    }
};

fn unread(_: A, _: Str) anyerror!Str {
    return error.NotSpliced;
}

/// Walks both files at once, over the bodies too. `now` gets those of the new file, and the new functions.
fn compare(
    a: A,
    old: tt.View,
    new: tt.View,
    src: Str,
    list: []const Body,
    all: []const Body,
    places: []const Slot,
    now: *ArrayList(Body),
) ![]const Edit {
    var out: ArrayList(Edit) = .empty;
    var i: u32 = 0;
    var j: u32 = 0;
    var next: usize = 0;
    var slot: usize = 0;
    // The last place between two items, where a function can be new.
    var last: struct { j: u32 = 0, next: usize = 0, out: usize = 0, now: usize = 0 } = .{};
    // A replaced body leaves an earlier end of the file behind.
    const end = mem.findScalar(syntax.Tag, old.tokens.tags, .eof).?;
    while (i <= end) {
        while (slot < places.len and places[slot].at == i) {
            slot += 1;
            last = .{ .j = j, .next = next, .out = out.items.len, .now = now.items.len };
        }
        if (j >= new.tokens.tags.len) return error.NotSpliced;
        const opens = next < list.len and list[next].open == i;
        // What the bracket of a body touches is in the body, and an item does not touch the next one.
        const loose = opens or (slot < places.len and places[slot].at == i + 1);
        if (!if (loose) try alike(old, new, src, i, j) else try same(old, new, src, i, j)) {
            if (slot == 0) return error.NotSpliced;
            const f = function(new, last.j) orelse return error.NotSpliced;
            const at = places[slot - 1];
            out.shrinkRetainingCapacity(last.out);
            now.shrinkRetainingCapacity(last.now);
            next = last.next;
            i = at.at;
            try out.append(a, .{
                .of = .{ .def = .none, .node = .none, .open = i, .close = i },
                .from = last.j,
                .to = f.to,
                .new = .{ .slot = at, .name = f.name },
            });
            try now.append(a, .{ .def = .none, .node = .none, .open = last.j, .close = f.to });
            j = f.to + 1;
            last = .{ .j = j, .next = next, .out = out.items.len, .now = now.items.len };
            continue;
        }
        if (opens) {
            const x = list[next];
            next += 1;
            const close = new.mate(j);
            while (slot < places.len and places[slot].at <= x.close) slot += 1;
            const apart = slot < places.len and places[slot].at == x.close + 1;
            const equal = close - j == x.close - i and for (i..x.close + 1, j..) |p, q| {
                if (!if (apart and p == x.close)
                    try alike(old, new, src, @intCast(p), @intCast(q))
                else
                    try same(old, new, src, @intCast(p), @intCast(q)))
                {
                    break false;
                }
            } else true;
            if (!equal) {
                try out.appendSlice(
                    a,
                    try inner(a, old, new, src, x, j, all) orelse &.{.{ .of = x, .from = j, .to = close }},
                );
            }
            try now.append(a, .{ .def = x.def, .node = x.node, .open = j, .close = close });
            i = x.close;
            j = close;
        }
        i += 1;
        j += 1;
    }
    if (j != new.tokens.tags.len) return error.NotSpliced;
    return out.items;
}

/// The edited functions that the body `x`, which is at `from` now, declares, if nothing else in it changed. So the body
/// itself can declare what an edited one cannot.
fn inner(a: A, old: tt.View, new: tt.View, src: Str, x: Body, from: u32, all: []const Body) !?[]const Edit {
    var out: ArrayList(Edit) = .empty;
    var i = x.open + 1;
    var j = from + 1;
    var next = for (all, 0..) |f, k| {
        if (f.open > x.open) break k;
    } else return null;
    while (i < x.close) : ({
        i += 1;
        j += 1;
    }) {
        while (next < all.len and all[next].open < i) next += 1;
        const opens = next < all.len and all[next].open == i;
        if (j >= new.mate(from) or !if (opens) try alike(old, new, src, i, j) else try same(old, new, src, i, j)) {
            return null;
        }
        if (!opens) continue;
        const f = all[next];
        const close = new.mate(j);
        const equal = close - j == f.close - i and for (i..f.close, j..) |p, q| {
            if (!try same(old, new, src, @intCast(p), @intCast(q))) break false;
        } else true;
        if (!equal) {
            try out.appendSlice(
                a,
                try inner(a, old, new, src, f, j, all) orelse &.{.{ .of = f, .from = j, .to = close }},
            );
        }
        i = f.close;
        j = close;
    }
    return if (j == new.mate(from) and out.items.len != 0) out.items else null;
}

/// `edits`, and the bodies around each `line!()` that says something else in the new file, with the tokens they had.
fn renumbered(
    a: A,
    c: *const Crate,
    b: ids.Buffer,
    new: tt.View,
    text: Text,
    list: []const Body,
    edits: []const Edit,
) ![]const Edit {
    const lines = c.lines.get(b) orelse return edits;
    var out: ArrayList(Edit) = .empty;
    try out.appendSlice(a, edits);
    var seen: std.AutoHashMapUnmanaged(u32, void) = .empty;
    each: for (lines.items) |x| {
        const harness = x.what == .harness_line or x.what == .harness_column;
        var i: u32 = 0;
        var j: u32 = 0;
        for (edits) |e| {
            if (e.of.open > x.token) break;
            if (x.token <= e.of.close and e.new == null) {
                if (harness) return error.NotSpliced;
                continue :each;
            }
            i = e.of.close;
            j = if (e.new == null) e.to else e.to + 1;
        }
        const mapped = j + x.token - i;
        std.debug.assert(mapped < new.tokens.tags.len);
        const at = text.noted(new.tokens.starts.?.at(mapped));
        if (x.is == switch (x.what) {
            .line, .harness_line => at.line,
            .column, .harness_column => at.column,
        }) continue;
        if (harness) return error.NotSpliced;
        const of = for (list) |f| {
            if (f.open < x.token and x.token < f.close) break f;
        } else return error.NotSpliced;
        if ((try seen.getOrPut(a, of.open)).found_existing) continue;
        const from = j + of.open - i;
        try out.append(a, .{ .of = of, .from = from, .to = new.mate(from) });
    }
    mem.sort(Edit, out.items, {}, struct {
        fn before(_: void, x: Edit, y: Edit) bool {
            return x.of.open < y.of.open;
        }
    }.before);
    // An edit in a body that says another line now is a part of it.
    var kept: usize = 0;
    for (out.items) |x| {
        if (kept == 0 or x.of.open >= out.items[kept - 1].of.close) {
            out.items[kept] = x;
            kept += 1;
        }
    }
    out.shrinkRetainingCapacity(kept);
    return out.items;
}

/// Whether two tokens are one.
fn alike(old: tt.View, new: tt.View, src: Str, i: u32, j: u32) !bool {
    const tag = old.tokens.tags[i];
    if (tag != new.tokens.tags[j]) return false;
    const word = old.tokens.text.at(i);
    if (word != new.tokens.text.at(j)) {
        // Only those that a macro reads have their text.
        if (!isDoc(tag) or
            word == .empty or
            word != try new.symbols.intern(source.comment(src, new.tokens.starts.?.at(j))))
        {
            return false;
        }
    }
    return true;
}

/// And whether both touch what follows alike.
fn same(old: tt.View, new: tt.View, src: Str, i: u32, j: u32) !bool {
    if (!try alike(old, new, src, i, j)) return false;
    const tag = old.tokens.tags[i];
    if (tag == .eof or isDoc(tag)) return true;
    const starts = .{ old.tokens.starts.?, new.tokens.starts.? };
    return starts[0].at(i + 1) - starts[0].at(i) == starts[1].at(j + 1) - starts[1].at(j) or
        old.adjacent(i) == new.adjacent(j);
}

/// Puts the new tokens behind the file's, and says where each old one now stands. Gives the first new one.
fn grow(keep: A, a: A, c: *Crate, old: tt.View, new: tt.View, src: Str, edits: []const Edit) !u32 {
    const n: u32 = @intCast(old.tokens.tags.len);
    var more: usize = 1;
    for (edits) |x| more += x.to + 1 - x.from;
    const total = std.math.cast(u32, n + more) orelse return error.OutOfMemory;
    const tags = try keep.alloc(syntax.Tag, total);
    const words = try a.alloc(ids.Symbol, total);
    const starts = try a.alloc(u32, total);
    var pairs: ArrayList([2]u32) = .empty;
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
        j = if (x.new == null) x.to else x.to + 1;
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
    const near = try keep.create(@TypeOf(at.*));
    near.* = try .of(keep, starts);
    to.tokens.starts = near;
    var near_mates: @import("../../store/sparse.zig").Sparse(u16).Builder = try .init(keep, total, pairs.items.len);
    const mates: tt.View.Mates = try .of(keep, &near_mates, pairs.items);
    c.mates.items[@backingInt(old.buffer)] = mates;
    return n;
}

/// Parses what stands in the tokens `start` to `end`, a body or a function, behind the nodes of the file.
fn parse(
    keep: A,
    a: A,
    c: *Crate,
    file: File,
    start: u32,
    end: u32,
    comptime what: enum { body, function },
) !tree.Index {
    const buffer = &c.buffers.items[@backingInt(file.buffer)];
    const first = buffer.tree.len();
    const Parser = @import("../syntax/parse.zig").Parser;
    var state: Parser = .{
        .a = keep,
        .tokens = &buffer.tokens,
        .tree = try buffer.tree.fork(keep),
        .pos = start,
        .full = true,
    };
    state.current = state.classify(start);
    const node = (switch (what) {
        .body => @import("../syntax/stmts.zig").block(&state, .plain, .none),
        .function => read(&state),
    }) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else error.NotSpliced;
    if (state.pos != end + 1 or state.tree.faults().len != 0) return error.NotSpliced;
    buffer.tree = state.tree;
    for (first..buffer.tree.len()) |i| {
        const n: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
        if (buffer.tree.tag(n) != .attr) continue;
        // It would add nodes while somebody holds the tree.
        const path = buffer.tree.as(.path, buffer.tree.as(.attr, n).path);
        if (path.segments.len == 1 and
            buffer.tokens.text.at(@backingInt(buffer.tree.token(buffer.tree.list(path.segments)[0]))) ==
                known("cfg_attr"))
        {
            return error.NotSpliced;
        }
    }
    try @import("files.zig").spell(a, &buffer.tree, &buffer.tokens, c.symbols, file.src, start, first);
    return node;
}

fn read(p: *@import("../syntax/parse.zig").Parser) !tree.Index {
    return @import("../syntax/items.zig").item(p, try @import("../syntax/attrs.zig").attrs(p, false));
}

/// Gives its module or impl the function in the tokens `start` to `end`, whose body nobody has walked yet.
fn add(keep: A, a: A, c: *Crate, file: File, slot: Slot, start: u32, end: u32, added: *ArrayList(Def)) !Def {
    c.current = try slot.site(c, file.buffer);
    const node = try parse(keep, a, c, file, start, end, .function);
    if (c.ast(file.buffer).tag(node) != .item_fn) return error.NotSpliced;
    var s: Splice = .{ .nested = &.{}, .taken = .{}, .added = added, .whole = true, .fresh = c.rows.len };
    c.splice = &s;
    defer c.splice = null;
    const at = added.items.len;
    try @import("collect.zig").late(c, slot.parent, .{ .buffer = file.buffer, .node = node });
    return if (added.items.len == at) error.NotSpliced else added.items[at];
}

/// Parses the body whose tokens start at `start` and gives it to its function.
fn replace(keep: A, a: A, c: *Crate, b: ids.Buffer, f: Body, start: u32, src: Str, added: *ArrayList(Def)) !Splice {
    const body = try parse(keep, a, c, .{ .buffer = b, .src = src }, start, c.view(b).mate(start), .body);
    const grown = c.buffers.items[@backingInt(b)].tree.grown.?;
    const moved = try keep.alloc(tree.Tree.Body, grown.bodies.len + 1);
    @memcpy(moved[0 .. moved.len - 1], grown.bodies);
    moved[moved.len - 1] = .{ .function = f.node, .body = body };
    grown.bodies = moved;

    var nested: ArrayList(Def) = .empty;
    try within(a, c, f.def, false, &nested);
    mem.sort(Def, nested.items, {}, struct {
        fn before(_: void, x: Def, y: Def) bool {
            return x.index < y.index;
        }
    }.before);
    var s: Splice = .{
        .nested = nested.items,
        .taken = try .initEmpty(a, nested.items.len),
        .added = added,
        .fresh = c.rows.len,
    };
    c.splice = &s;
    defer c.splice = null;
    try walk(a, c, f.def, added);
    return s;
}

/// Reads the names in the body of `d`, and in the items that it declares.
fn walk(a: A, c: *Crate, d: Def, added: *const ArrayList(Def)) !void {
    var next = added.items.len;
    try @import("late.zig").resolve(a, c, d);
    while (next < added.items.len) : (next += 1) try @import("late.zig").resolve(a, c, added.items[next]);
}

/// Says anew what lies in each definition that got or lost one.
fn relink(keep: A, a: A, c: *Crate, added: []const Def, gone: []const Def) !void {
    var without: std.AutoHashMapUnmanaged(Def, void) = .empty;
    for (gone) |d| try without.put(a, d, {});
    var more: std.AutoArrayHashMapUnmanaged(Def, ArrayList(Def)) = .empty;
    for (gone) |d| if (!without.contains(c.row(d).parent)) try more.put(a, c.row(d).parent, .empty);
    // The new ones have the highest numbers, in their order.
    for (added) |d| {
        const e = try more.getOrPutValue(a, c.row(d).parent, .empty);
        try e.value_ptr.append(a, d);
    }
    const ranges = try keep.alloc(@TypeOf(c.ranges[0]), c.rows.len);
    @memcpy(ranges[0..c.ranges.len], c.ranges);
    @memset(ranges[c.ranges.len..], .{});
    var edges: ArrayList(Def) = .empty;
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

fn within(a: A, c: *const Crate, d: Def, inside: bool, out: *ArrayList(Def)) !void {
    for (c.children(d)) |x| {
        const row = c.row(x);
        switch (row.kind) {
            .closure, .anon_const, .opaque_type, .param_impl => try out.append(a, x),
            // The declaration was read before, but for one in the body.
            .param_type, .param_const, .param_lifetime => if (inside) try out.append(a, x),
            .module, .use, .static, .const_, .fn_, .macro => try out.append(a, x),
            .struct_,
            .union_,
            .enum_,
            .variant,
            .constructor,
            .field,
            .trait,
            .trait_alias,
            .type_alias,
            .impl,
            .assoc_type,
            .assoc_fn,
            .assoc_const,
            => try out.append(a, x),
            .foreign_type, .extern_crate, .foreign_mod, .global_asm => return error.NotSpliced,
        }
        try within(a, c, x, inside or row.kind == .module, out);
    }
}
