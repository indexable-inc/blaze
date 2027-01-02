//! One crate as records that a database takes: its items, what each uses, and what the compiler knows of it. The format
//! is `blaze world`'s: a JSON object a line, first the crate, then its items by file and position, then what was not
//! read.
const std = @import("std");
const ids = @import("../ids.zig");
const outline = @import("outline.zig");
const digest = @import("digest.zig");
const Uses = @import("uses.zig").Uses;
const Keep = @import("keep.zig").Keep;
const reuse = @import("../reuse.zig");
const bodies = @import("bodies.zig");
const Database = @import("../session.zig").Database;
const Crate = @import("../names/crate.zig").Crate;
const Read = @import("../names/modules.zig").Read;
const Def = ids.Def;
const Writer = std.Io.Writer;
const A = std.mem.Allocator;
const S = []const u8;

pub const machine = @import("machine.zig");
pub const Decision = @import("keep.zig").Decision;
pub const hasBody = bodies.hasBody;
pub const fact = @import("fact.zig");
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const json = std.json;
const mem = std.mem;

pub const version = 1;
pub const Claim = bodies.Claim;

/// Index all selected crates together, in world order. A match is evidence
/// for review, never permission to merge two declarations.
pub const Copies = struct {
    const Item = struct { package: S, id: S };
    groups: std.AutoArrayHashMapUnmanaged(digest.Pair, ArrayList(Item)) = .empty,

    pub fn collect(c: *Copies, a: A, package: S, w: *const World) !void {
        for (w.used, 0..) |used, i| {
            const key = digest.content(w.outline, @intCast(i), used) orelse continue;
            const slot = try c.groups.getOrPut(a, key);
            if (!slot.found_existing) slot.value_ptr.* = .empty;
            try slot.value_ptr.append(a, .{ .package = package, .id = w.outline.definitions[i].id });
        }
    }

    pub fn write(c: *const Copies, to: *Writer) !void {
        for (c.groups.values()) |group| {
            if (group.items.len < 2) continue;
            try to.writeByte('[');
            for (group.items, 0..) |item, i| {
                if (i != 0) try to.writeByte(',');
                try list(to, &.{ item.package, item.id });
            }
            try to.writeAll("]\n");
        }
    }
};

/// `program` is the name of one, `tests` of the one that runs those of this crate.
pub const Header = struct { name: S, version: S, edition: S, target: S, program: ?S = null, tests: ?S = null };

/// Asks for the records of a crate at the end of its check, which knows what still stands of an earlier run.
pub const Asked = struct {
    a: A,
    backing: A,
    c: *const Crate,
    dir: S,
    read: Read,
    request: ?fact.Request = null,
    made: anyerror!World = error.NotAsked,

    pub fn run(x: *Asked, db: *Database, keeping: ?reuse.Keeping) A.Error!void {
        x.made = World.query(x.a, x.backing, db, x.c, x.dir, x.read, keeping, x.request);
        _ = x.made catch |err| if (err == error.OutOfMemory) return error.OutOfMemory;
    }
};

pub const World = struct {
    outline: *outline.Outline,
    uses: Uses,
    used: []const digest.UsesOf,
    digests: []const digest.Pair,
    /// By definition, then by place.
    facts: []const bodies.Fact,
    table: []const fact.Row = &.{},
    claims: []const ArrayList(Claim),
    unsafe_count: usize,
    /// By `keep.What`, how many bodies and functions were read, and not taken from an earlier run. Null where nothing
    /// is kept.
    made: ?@FieldType(Keep, "made") = null,

    /// `a` keeps all of it, and `backing` has what one body needs. Files are shown from `dir`.
    pub fn of(a: A, backing: A, db: *Database, c: *const Crate, dir: S, read: Read, keeping: ?reuse.Keeping) !World {
        return query(a, backing, db, c, dir, read, keeping, null);
    }

    pub fn query(
        a: A,
        backing: A,
        db: *Database,
        c: *const Crate,
        dir: S,
        read: Read,
        keeping: ?reuse.Keeping,
        request: ?fact.Request,
    ) !World {
        const o = try a.create(outline.Outline);
        o.* = try .of(a, c, dir, read);
        var uses: Uses = try .of(a, o);
        var kept: ?Keep = if (keeping) |x| try .of(a, undefined, db.symbols, x, &uses) else null;
        var table: ArrayList(fact.Row) = .empty;
        const claims = try a.alloc(ArrayList(Claim), o.definitions.len);
        @memset(claims, .empty);
        const facts = try bodies.Bodies.of(a, backing, db, &uses, if (kept) |*k| k else null, claims, request, &table);
        var unsafe_count: usize = 0;
        for (facts) |f| {
            if (f.name == .unsafe) unsafe_count += 1;
        }
        const used = try grouped(a, o, &uses);
        return .{
            .outline = o,
            .uses = uses,
            .used = used,
            .digests = try digest.all(a, o, used),
            .facts = facts,
            .table = table.items,
            .claims = claims,
            .unsafe_count = unsafe_count,
            .made = if (kept) |*k| k.made else null,
        };
    }

    pub const Rename = union(enum) { edits: []const @import("../check.zig").Edit, refusal: S };

    /// A private free function in one checked crate. An unused spelling in
    /// every source scope rules out capture even when the types would agree.
    pub fn rename(w: *const World, a: A, id: S, label: S) !Rename {
        const o = w.outline;
        const x = for (o.definitions) |item| {
            if (mem.eql(u8, item.id, id)) break item;
        } else return .{ .refusal = "no such definition in this crate" };
        if (x.def == Def.none or !o.isSource(x.place.buffer) or o.c.column(x.def, .kind) != .fn_)
            return .{ .refusal = "select a free function written in source" };
        const tr = o.c.ast(x.place.buffer);
        if (tr.tag(x.place.node) != .item_fn) return .{ .refusal = "expected a function declaration" };
        const f = tr.as(.item_fn, x.place.node);
        if (f.vis != .none or f.flags.is_extern or mem.eql(u8, x.name, "main"))
            return .{ .refusal = "cannot establish all external uses of this function" };
        var lex = try @import("../syntax/lexer.zig").lex(a, label);
        defer lex.deinit(a);
        if (lex.invalid_count != 0 or lex.tokens.len != 2 or lex.tokens.items(.tag)[0] != .ident or
            lex.slice(label, 0).len != label.len or mem.eql(u8, label, "_"))
            return .{ .refusal = "choose one non-keyword identifier" };
        var edits: ArrayList(@import("../check.zig").Edit) = .empty;
        const link = try fmt.allocPrint(a, "[`{s}`]", .{id});
        const short = try fmt.allocPrint(a, "[`{s}`]", .{x.name});
        var declaration = false;
        for (o.files, 0..) |file, index| {
            const b = file.buffer;
            const path = o.c.texts.get(b).?.file;
            const v = o.c.view(b);
            for (v.tokens.tags, 0..) |tag, i| {
                const token: u32 = @intCast(i);
                if (tag == .doc_outer or tag == .doc_inner) {
                    const doc = o.spelling(b, token);
                    const owner = o.definitions[o.owner(b, token)];
                    const local = tag == .doc_outer and owner.parent == x.parent;
                    for ([_]S{ link, short }, 0..) |needle, k| {
                        if (k == 1 and !local) continue;
                        var it = mem.splitSequence(u8, doc, needle);
                        while (it.next()) |_| {
                            const end = it.index orelse break;
                            const pos = o.start(b, token) + end - 2 - x.name.len;
                            try edits.append(a, .{
                                .file = path,
                                .original = file.bytes,
                                .start = pos,
                                .end = pos + x.name.len,
                                .text = label,
                            });
                        }
                    }
                    continue;
                }
                if (tag != .ident and tag != .raw_ident) continue;
                const word = v.word(token);
                if (mem.eql(u8, word, label)) {
                    return .{ .refusal = try fmt.allocPrint(a, "{s} is already used in {s} at byte {d}", .{
                        label,
                        path,
                        o.start(b, token),
                    }) };
                }
                if (!mem.eql(u8, word, x.name)) continue;
                switch (w.uses.meaning(@intCast(index), token)) {
                    .item => |d| if (d != x.def) continue,
                    .nothing => continue,
                    .off, .dead, .typed, .several, .unknown => return .{
                        .refusal = "an occurrence is inactive or unresolved",
                    },
                }
                if (w.uses.shorthand.contains(.{ .buffer = b, .token = token }))
                    return .{ .refusal = "a shorthand field needs an explicit binding" };
                if (b == x.place.buffer and token == @backingInt(f.name)) declaration = true;
                const pos = o.start(b, token);
                try edits.append(a, .{
                    .file = path,
                    .original = file.bytes,
                    .start = pos,
                    .end = pos + o.spelling(b, token).len,
                    .text = label,
                });
            }
        }
        if (!declaration) return .{ .refusal = "the declaration has no unique source location" };
        return .{ .edits = edits.items };
    }

    /// One proposal covering every direct call in this
    /// configuration. Decline a public API, a generated use or a function value.
    pub fn nameArguments(w: *const World, a: A, owner: u32) !?@import("../check.zig").Fix {
        const check = @import("../check.zig");
        const tree = @import("../syntax/tree.zig");
        const o = w.outline;
        const x = o.definitions[owner];
        if (x.def == Def.none or !o.isSource(x.place.buffer) or o.c.column(x.def, .kind) != .fn_) return null;
        const b = x.place.buffer;
        const tr = o.c.ast(b);
        if (tr.tag(x.place.node) != .item_fn) return null;
        const f = tr.as(.item_fn, x.place.node);
        const v = o.c.view(b);
        const name = @backingInt(f.name);
        const ed = v.tokens.editionAt(name);
        if (!ed.isBlaze() or f.vis != .none or f.flags.is_extern or f.flags.variadic or f.using != .none or
            f.params.len == 0 or v.tokens.tags[name + 1] != .l_paren) return null;
        const labels = try a.alloc(S, f.params.len);
        for (tr.list(f.params), labels) |n, *label| {
            if (tr.tag(n) != .param) return null;
            const p = tr.as(.param, n);
            if (p.pat == .none or tr.tag(p.pat) != .pat_bind or p.attrs.len != 0 or p.code == .yes or
                p.mode == .change or p.mode == .keep or tr.tag(p.ty) != .ty_path) return null;
            const bound = tr.as(.pat_bind, p.pat);
            if (bound.flags.is_mut or bound.flags.by_ref or bound.sub != .none) return null;
            const path = o.c.path(.{ .buffer = b, .node = tr.as(.ty_path, p.ty).path }) orelse return null;
            if (path.res != .prim or path.res.prim == .str) return null;
            label.* = o.spelling(b, @backingInt(bound.name));
        }
        var edits: ArrayList(check.Edit) = .empty;
        var calls: usize = 0;
        var refs: usize = 0;
        for (o.c.sources(), 0..) |*src, index| {
            const buffer: ids.Buffer = @fromBackingInt(@as(u32, @intCast(index)));
            const home = o.homes[index].file;
            const t = &src.tree;
            for (0..t.len()) |j| {
                const n: tree.Index = @fromBackingInt(@as(u32, @intCast(j)));
                if (t.tag(n) == .expr_path) {
                    const res = o.c.path(.{ .buffer = buffer, .node = t.as(.expr_path, n).path }) orelse continue;
                    if (res.res == .def and res.res.def == x.def) refs += 1;
                }
                if (t.tag(n) != .expr_call) continue;
                const call = t.as(.expr_call, n);
                if (t.tag(call.callee) != .expr_path) continue;
                const callee = @import("../names/late.zig").functionTarget(o.c, .{
                    .buffer = buffer,
                    .node = call.callee,
                }) orelse continue;
                if (callee != x.def) continue;
                if (home == outline.none or call.args.len != labels.len) return null;
                const first = @backingInt(t.token(call.callee));
                const view = o.c.view(buffer);
                if (!view.tokens.editionAt(first).isBlaze() or view.tokens.tags[first + 1] != .l_paren) return null;
                const path = o.files[home].path;
                for (t.list(call.args), labels) |arg, label| {
                    if (t.tag(arg) == .expr_struct_field or t.tag(arg) == .expr_mode or t.tag(arg) == .expr_attrs) {
                        return null;
                    }
                    const pos = o.start(buffer, @backingInt(t.token(arg)));
                    const insert = try fmt.allocPrint(a, "{s}: ", .{label});
                    try edits.append(a, .{ .file = path, .start = pos, .end = pos, .text = insert });
                }
                calls += 1;
            }
        }
        if (calls == 0 or calls != refs) return null;
        return .{ .kind = .choice, .name = "name the arguments at all calls", .edits = edits.items };
    }

    pub fn writeFacts(w: *const World, to: *Writer) !void {
        for (w.table) |row| {
            try json.Stringify.value(row, .{}, to);
            try to.writeByte('\n');
        }
        for (w.outline.unread.items) |x| {
            try json.Stringify.value(.{ .unread = x }, .{}, to);
            try to.writeByte('\n');
        }
    }

    pub fn write(w: *const World, a: A, header: Header, to: *Writer) !void {
        const o = w.outline;
        try to.print("{{\"world\":{d},\"package\":", .{version});
        try string(to, header.name);
        inline for (.{ "version", "edition", "target" }) |f| {
            try to.writeAll(",\"" ++ f ++ "\":");
            try string(to, @field(header, f));
        }
        inline for (.{ "program", "tests" }) |f| {
            if (@field(header, f)) |x| {
                try to.writeAll(",\"" ++ f ++ "\":");
                try string(to, x);
            }
        }
        try to.print(",\"unsafe_count\":{d},\"known\":[", .{w.unsafe_count});
        for (bodies.Name.known(o.c.harness != Def.none), 0..) |x, i| {
            try to.print("{s}\"{t}\"", .{ if (i == 0) "" else ",", x });
        }
        try to.writeAll("],\"cfg\":");
        try list(to, try active(a, o.c.outside_body_key.cfg));
        try to.writeAll(",\"files\":[");
        var before: S = "";
        for (o.files, 0..) |f, i| {
            // One file can be two modules.
            if (i != 0 and mem.eql(u8, before, f.path)) continue;
            before = f.path;
            try to.writeAll(if (i == 0) "{\"path\":" else ",{\"path\":");
            try string(to, f.path);
            var sum: [32]u8 = undefined;
            std.crypto.hash.sha2.Sha256.hash(f.bytes, &sum, .{});
            try to.print(",\"digest\":\"{x}\",\"size\":{d}}}", .{ sum, f.bytes.len });
        }
        try to.writeAll("]}\n");
        var unread: ArrayList(outline.Unread) = .empty;
        try unread.appendSlice(a, o.unread.items);
        var facts = w.facts;
        for (0..o.definitions.len) |i| {
            var n: usize = 0;
            while (n < facts.len and facts[n].owner == i) n += 1;
            try w.definition(a, @intCast(i), facts[0..n], &unread, to);
            facts = facts[n..];
        }
        try to.print("{{\"end\":true,\"definitions\":{d},\"unread\":[", .{o.definitions.len});
        for (unread.items, 0..) |x, i| {
            try to.writeAll(if (i == 0) "{\"id\":" else ",{\"id\":");
            try string(to, x.id);
            try to.writeAll(",\"why\":");
            try string(to, x.why);
            if (x.file != outline.none) {
                try to.writeAll(",\"file\":");
                try string(to, o.files[x.file].path);
                try to.print(",\"span\":[{d},{d}]", .{ x.span[0], x.span[1] });
            }
            try to.writeByte('}');
        }
        try to.writeAll("]}\n");
    }

    fn definition(
        w: *const World,
        a: A,
        i: u32,
        facts: []const bodies.Fact,
        unread: *ArrayList(outline.Unread),
        to: *Writer,
    ) !void {
        const o = w.outline;
        const x = &o.definitions[i];
        const file = o.homes[@backingInt(x.place.buffer)].file;
        try to.writeAll("{\"id\":");
        try string(to, x.id);
        try to.print(",\"kind\":\"{t}\",\"parent\":", .{x.kind});
        try reference(to, o, x.parent);
        try to.writeAll(",\"name\":");
        try string(to, x.name);
        if (file == outline.none) try to.writeAll(",\"file\":null,\"span\":null") else {
            try to.writeAll(",\"file\":");
            try string(to, o.files[file].path);
            const span: [2]u32 = if (x.parent == outline.none)
                .{ 0, @intCast(o.files[file].bytes.len) }
            else
                o.span(x.place.buffer, x.extent);
            try to.print(",\"span\":[{d},{d}]", .{ span[0], span[1] });
        }
        try to.writeAll(",\"made_by\":");
        try reference(to, o, x.maker);
        try to.print(",\"head\":\"{x}\",\"body\":\"{x}\",\"uses\":{{\"head\":", .{
            w.digests[i].head,
            w.digests[i].body,
        });
        try list(to, w.used[i].head);
        try to.writeAll(",\"body\":");
        try list(to, w.used[i].body);
        try to.writeAll("},\"refs\":[");
        if (file != outline.none) {
            var lost: [std.enums.values(Lost).len]bool = @splat(false);
            var n: usize = 0;
            var token = x.extent.first;
            const v = o.c.view(x.place.buffer);
            // Where the arguments of the macro call that is read now end.
            var macro: u32 = 0;
            while (token < x.extent.end) : (token += 1) {
                const inner = o.owner(x.place.buffer, token);
                if (inner != i) {
                    token = o.definitions[inner].extent.end - 1;
                    continue;
                }
                const tag = v.tokens.tags[token];
                if (tag == .bang and token >= macro) switch (v.tokens.tags[token + 1]) {
                    .l_paren, .l_bracket, .l_brace => if (token > x.extent.first and
                        v.tokens.tags[token - 1] == .ident)
                    {
                        macro = v.mate(token + 1);
                    },
                    else => {},
                };
                switch (w.uses.meaning(file, token)) {
                    .off => {},
                    .nothing => if (tag == .int_lit) try w.unresolved(x, token, .tuple, &n, &lost, to),
                    .unknown => {
                        const dot = token > 0 and v.tokens.tags[token - 1] == .dot;
                        if ((token < macro or (x.kind == .macro and dot)) and
                            (@import("../syntax/tokens.zig").isIdentLike(tag) or (dot and tag == .int_lit)))
                            try w.unresolved(x, token, .macro, &n, &lost, to);
                    },
                    .dead => try w.unresolved(x, token, .off, &n, &lost, to),
                    .several => try w.unresolved(x, token, .several, &n, &lost, to),
                    .typed => try w.unresolved(
                        x,
                        token,
                        if (token > 0 and v.tokens.tags[token - 1] == .dot) .receiver else .typed,
                        &n,
                        &lost,
                        to,
                    ),
                    .item => |d| {
                        const at = o.start(x.place.buffer, token);
                        try to.print("{s}[{d},{d},", .{
                            if (n == 0) "" else ",",
                            at,
                            at + o.spelling(x.place.buffer, token).len,
                        });
                        n += 1;
                        try string(to, try o.names.get(d));
                        if (w.uses.shorthand.contains(.{ .buffer = x.place.buffer, .token = token })) {
                            try to.writeAll(",\"shorthand\"");
                        }
                        try to.writeByte(']');
                    },
                }
            }
            for (lost, std.enums.values(Lost)) |yes, why| {
                if (yes) try unread.append(a, .{ .id = x.id, .why = why.text() });
            }
        }
        try to.writeAll("],\"claims\":");
        try json.Stringify.value(w.claims[i].items, .{ .emit_null_optional_fields = false }, to);
        try to.writeAll(",\"facts\":[");
        for (facts, 0..) |f, k| {
            try to.print("{s}{{\"fact\":\"{t}\",\"at\":", .{ if (k == 0) "" else ",", f.name });
            if (f.at) |at| try to.print("[{d},{d}]", .{ at[0], at[1] }) else try to.writeAll("null");
            try to.writeAll(",\"value\":");
            try string(to, f.value);
            try to.print(",\"state\":\"{s}\",\"why\":", .{if (f.known) "derived" else "unknown"});
            try string(to, f.why);
            try to.writeByte('}');
        }
        try to.writeAll("]}\n");
    }

    /// Why nobody knows what a word names.
    const Lost = enum {
        macro,
        several,
        typed,
        receiver,
        tuple,
        off,

        fn text(why: Lost) S {
            return switch (why) {
                .macro => "macro tokens",
                .several => "several meanings",
                .typed => "needs types",
                .receiver => "no checked receiver",
                .tuple => "tuple element has no declaration",
                .off => "cfg off",
            };
        }
    };

    fn unresolved(
        w: *const World,
        x: *const outline.Definition,
        token: u32,
        why: Lost,
        n: *usize,
        lost: *[std.enums.values(Lost).len]bool,
        to: *Writer,
    ) !void {
        const o = w.outline;
        const at = o.start(x.place.buffer, token);
        try to.print("{s}[{d},{d},\"unresolved\",\"{s}\"]", .{
            if (n.* == 0) "" else ",",
            at,
            at + o.spelling(x.place.buffer, token).len,
            why.text(),
        });
        n.* += 1;
        lost[@backingInt(why)] = true;
    }
};

/// What `cfg` says yes to, sorted and as it is written there.
fn active(a: A, set: @import("../names/cfg.zig").Set) ![]const S {
    var out: ArrayList(S) = .empty;
    try out.appendSlice(a, set.flags);
    for (set.values) |v| try out.append(a, try fmt.allocPrint(a, "{s}=\"{s}\"", .{ v.key, v.value }));
    for (set.features) |f| try out.append(a, try fmt.allocPrint(a, "feature=\"{s}\"", .{f}));
    mem.sort(S, out.items, {}, struct {
        fn before(_: void, x: S, y: S) bool {
            return mem.lessThan(u8, x, y);
        }
    }.before);
    var n: usize = 0;
    for (out.items) |x| {
        if (n == 0 or !mem.eql(u8, out.items[n - 1], x)) {
            out.items[n] = x;
            n += 1;
        }
    }
    return out.items[0..n];
}

/// By definition, sorted and each once.
fn grouped(a: A, o: *outline.Outline, uses: *const Uses) ![]const digest.UsesOf {
    const Named = struct { owner: u32, hidden: u32, name: S };
    const flat = try a.alloc(Named, uses.all.count());
    defer a.free(flat);
    var it = uses.all.keyIterator();
    var n: usize = 0;
    while (it.next()) |x| : (n += 1) {
        flat[n] = .{ .owner = x.owner, .hidden = x.hidden, .name = try o.names.get(x.target) };
    }
    mem.sort(Named, flat, {}, struct {
        fn before(_: void, x: Named, y: Named) bool {
            if (x.owner != y.owner) return x.owner < y.owner;
            if (x.hidden != y.hidden) return x.hidden < y.hidden;
            return mem.lessThan(u8, x.name, y.name);
        }
    }.before);
    const names = try a.alloc(S, flat.len);
    for (flat, names) |x, *to| to.* = x.name;
    const out = try a.alloc(digest.UsesOf, o.definitions.len);
    @memset(out, .{});
    var from: usize = 0;
    while (from < flat.len) {
        const first = flat[from];
        var end = from + 1;
        while (end < flat.len and flat[end].owner == first.owner and flat[end].hidden == first.hidden) end += 1;
        if (first.hidden == 0) out[first.owner].head = names[from..end] else out[first.owner].body = names[from..end];
        from = end;
    }
    return out;
}

fn string(to: *Writer, s: S) !void {
    try json.Stringify.encodeJsonString(s, .{}, to);
}

fn list(to: *Writer, names: []const S) !void {
    try to.writeByte('[');
    for (names, 0..) |x, i| {
        if (i != 0) try to.writeByte(',');
        try string(to, x);
    }
    try to.writeByte(']');
}

fn reference(to: *Writer, o: *const outline.Outline, i: u32) !void {
    if (i == outline.none) return to.writeAll("null");
    try string(to, o.definitions[i].id);
}

pub const OpenClaim = struct {
    unit: usize,
    owner: u32,
    claim: *Claim,
    dependents: usize,

    fn before(_: void, x: OpenClaim, y: OpenClaim) bool {
        return x.dependents > y.dependents;
    }
};

/// All selected packages of one check share definition IDs. A use in the
/// signature and another in the body belong to the same dependent.
pub fn openClaims(a: A, units: []const Asked) ![]const OpenClaim {
    var counts: std.AutoHashMapUnmanaged(Def, usize) = .empty;
    defer counts.deinit(a);
    for (units) |unit| {
        const w = try unit.made;
        var it = w.uses.all.keyIterator();
        while (it.next()) |use| {
            if (use.hidden != 0 and w.uses.all.contains(.{ .owner = use.owner, .hidden = 0, .target = use.target })) {
                continue;
            }
            const count = try counts.getOrPut(a, use.target);
            if (!count.found_existing) count.value_ptr.* = 0;
            count.value_ptr.* += 1;
        }
    }
    var rows: ArrayList(OpenClaim) = .empty;
    for (units, 0..) |unit, i| {
        const w = try unit.made;
        for (w.claims, w.outline.definitions, 0..) |group, item, owner| {
            if (group.items.len == 0) continue;
            const dependents = counts.get(item.def) orelse 0;
            for (group.items) |*claim| {
                if (claim.state != .open) continue;
                try rows.append(a, .{ .unit = i, .owner = @intCast(owner), .claim = claim, .dependents = dependents });
            }
        }
    }
    mem.sort(OpenClaim, rows.items, {}, OpenClaim.before);
    return rows.items;
}
