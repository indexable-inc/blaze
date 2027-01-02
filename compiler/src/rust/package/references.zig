//! Which first path segments of a crate's source can be packages. A name that the crate declares itself is its own.
//! Conditions on items are evaluated. What a macro makes is not seen, nor what only a glob of another crate brings in.
const std = @import("std");
const Reach = @import("reach.zig").Reach;
const refused = @import("reach.zig").why;
const modules = @import("../names/modules.zig");
const lexer = @import("../syntax/lexer.zig");
const cfg = @import("cfg.zig");
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const path = std.fs.path;
const Tag = lexer.TokenTag;
const ArrayList = std.ArrayList;
const mem = std.mem;
const heap = std.heap;

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

pub const Place = struct {
    file: S,
    line: usize,

    pub fn format(p: Place, w: *Io.Writer) Io.Writer.Error!void {
        // A person sees `/` on every system.
        var parts = mem.splitScalar(u8, p.file, path.sep);
        try w.writeAll(parts.first());
        while (parts.next()) |part| try w.print("/{s}", .{part});
        try w.print(":{d}", .{p.line});
    }
};
/// A place while its source is at hand. Only the few that are of another package are worth a count of lines.
const Use = struct {
    file: S = "",
    bytes: S = "",
    at: u32 = 0,

    fn place(u: Use) Place {
        return .{ .file = u.file, .line = 1 + mem.count(u8, u.bytes[0..u.at], "\n") };
    }
};
/// Each name with the first place that uses it.
pub const Names = std.StringArrayHashMapUnmanaged(Place);

pub const Result = struct {
    names: Names = .empty,
    /// The root of a crate that exports macros which run in the compiler.
    proc_macro: bool = false,
};

/// Reads only what the compiler would read for the package, whatever a `#[path]` says.
const Reader = struct {
    io: Io,
    reach: Reach,

    fn read(a: A, file: []const u8) anyerror![]const u8 {
        const self = current orelse return error.NoSourceRoot;
        return Io.Dir.cwd().readFileAlloc(self.io, try self.canonical(a, file), a, .limited(64 << 20));
    }

    fn canonical(self: Reader, a: A, file: []const u8) ![]const u8 {
        const real = try Io.Dir.cwd().realPathFileAlloc(self.io, file, a);
        _ = try self.reach.check(real);
        return real;
    }
};
/// `Dir.child` takes a plain function.
threadlocal var current: ?Reader = null;

fn enter(reader: ?Reader) ?Reader {
    defer current = reader;
    return current;
}

/// The conditions of a source and their answers. Nothing else of the flags changes what is read.
const Asked = std.StringArrayHashMapUnmanaged(bool);

fn isOn(condition: S, flags: []const S) bool {
    // A condition that is not understood is reported where the crate is read.
    return cfg.holds(condition, flags) catch true;
}

/// Reads a package again only for flags that change the answer to one of its conditions. For many sets of flags over
/// sources that do not change meanwhile.
pub const Scans = struct {
    /// Holds the results. The sources are not kept.
    a: A,
    known: std.StringHashMapUnmanaged(ArrayList(Scan)) = .empty,

    const Scan = struct { asked: Asked, result: Result };

    pub fn of(s: *Scans, io: Io, workspace: ?S, dir: S, files: []const S, flags: []const S) !Result {
        const a = s.a;
        const key = try mem.join(a, "\x00", &.{ workspace orelse "", dir, try mem.join(a, "\x00", files) });
        const slot = try s.known.getOrPut(a, key);
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        next: for (slot.value_ptr.items) |scan| {
            for (scan.asked.keys(), scan.asked.values()) |condition, answer| {
                if (isOn(condition, flags) != answer) continue :next;
            }
            return scan.result;
        }
        var scratch: heap.ArenaAllocator = .init(heap.page_allocator);
        defer scratch.deinit();
        var asked: Asked = .empty;
        const read = try collect(scratch.allocator(), io, workspace, dir, files, flags, &asked);
        var kept: Scan = .{ .asked = .empty, .result = .{ .proc_macro = read.proc_macro } };
        for (asked.keys(), asked.values()) |condition, answer| {
            try kept.asked.put(a, try a.dupe(u8, condition), answer);
        }
        for (read.names.keys(), read.names.values()) |name, place| {
            try kept.result.names.put(a, try a.dupe(u8, name), .{
                .file = try a.dupe(u8, place.file),
                .line = place.line,
            });
        }
        try slot.value_ptr.append(a, kept);
        return kept.result;
    }
};

/// The names in `files`, each the root of a crate of the package in `dir`, as compiled under `flags`. The package may
/// name files in `workspace`, a canonical directory. See `Reach`.
pub fn of(a: A, io: Io, workspace: ?S, dir: S, files: []const S, flags: []const S) !Result {
    var asked: Asked = .empty;
    return collect(a, io, workspace, dir, files, flags, &asked);
}

fn collect(a: A, io: Io, workspace: ?S, dir: S, files: []const S, flags: []const S, asked: *Asked) !Result {
    const own = try Io.Dir.cwd().realPathFileAlloc(io, dir, a);
    const reader: Reader = .{ .io = io, .reach = .{ .dirs = &.{own}, .workspace = workspace } };
    const previous = enter(reader);
    defer _ = enter(previous);
    var out: Result = .{};
    for (files) |entry| {
        const file = try path.join(a, &.{ dir, entry });
        var walk: Walk = .{ .a = a, .reader = reader, .flags = flags, .asked = asked };
        const root = try walk.scope(null, true);
        try walk.file(file, try Reader.read(a, file), .root(file), root, 0);
        try walk.finish(&out.names);
        out.proc_macro = out.proc_macro or walk.proc_macro;
    }
    return out;
}

const Scope = struct { parent: ?usize, module: bool, globs: ArrayList([]const S) = .empty };
const Key = struct { scope: usize, name: S };
const Keys = struct {
    pub fn hash(_: Keys, k: Key) u64 {
        return std.hash.Wyhash.hash(k.scope, k.name);
    }

    pub fn eql(_: Keys, x: Key, y: Key) bool {
        return x.scope == y.scope and eq(x.name, y.name);
    }
};
/// `child` is the scope of a module declared here.
const Declared = struct { child: ?usize };

const Walk = struct {
    a: A,
    reader: Reader,
    flags: []const S,
    asked: *Asked,
    scopes: ArrayList(Scope) = .empty,
    declared: std.HashMapUnmanaged(Key, Declared, Keys, 80) = .empty,
    used: std.ArrayHashMapUnmanaged(Key, Use, struct {
        pub fn hash(_: @This(), k: Key) u32 {
            return @truncate(Keys.hash(.{}, k));
        }

        pub fn eql(_: @This(), x: Key, y: Key, _: usize) bool {
            return Keys.eql(.{}, x, y);
        }
    }, true) = .empty,
    /// Named from the root of all crates, as in `::json` and `extern crate json`.
    absolute: std.StringArrayHashMapUnmanaged(Use) = .empty,
    proc_macro: bool = false,

    /// `condition` goes on to what ends it in the source, the bracket or for `cfg_attr` a comma and the rest. See
    /// `cfg.holds`.
    fn on(w: *Walk, condition: S) !bool {
        const slot = try w.asked.getOrPut(w.a, condition);
        if (!slot.found_existing) slot.value_ptr.* = isOn(condition, w.flags);
        return slot.value_ptr.*;
    }

    fn scope(w: *Walk, parent: ?usize, module: bool) !usize {
        try w.scopes.append(w.a, .{ .parent = parent, .module = module });
        return w.scopes.items.len - 1;
    }

    fn declare(w: *Walk, in: usize, name: S, child: ?usize) !void {
        const slot = try w.declared.getOrPut(w.a, .{ .scope = in, .name = name });
        if (!slot.found_existing or child != null) slot.value_ptr.* = .{ .child = child };
    }

    fn file(w: *Walk, name: S, bytes: S, dir: modules.Dir, in: usize, depth: usize) !void {
        if (depth >= 128) return error.ModuleDepthExceeded;
        _ = try w.reader.canonical(w.a, name);
        const lexed = try lexer.lex(w.a, bytes);
        const source: Source = .{
            .w = w,
            .name = name,
            .bytes = bytes,
            .lexed = lexed,
            .tags = lexed.tokens.items(.tag),
            .starts = lexed.tokens.items(.start),
        };
        try source.scan(dir, in, depth);
    }

    fn finish(w: *Walk, out: *Names) !void {
        for (w.absolute.keys(), w.absolute.values()) |name, at| {
            _ = try out.getOrPutValue(w.a, name, at.place());
        }
        for (w.used.keys(), w.used.values()) |use, at| {
            if (!w.local(use.scope, use.name)) {
                _ = try out.getOrPutValue(w.a, use.name, at.place());
            }
        }
    }

    /// The names in a macro belong to where it is used, which can be any module of the crate.
    const anywhere = std.math.maxInt(usize);

    fn local(w: *Walk, from: usize, name: S) bool {
        if (from == anywhere) {
            var keys = w.declared.keyIterator();
            while (keys.next()) |key| if (eq(key.name, name)) return true;
            return false;
        }
        var at = from;
        while (true) {
            if (w.holds(at, name, 0)) return true;
            if (w.scopes.items[at].module) return false;
            at = w.scopes.items[at].parent orelse return false;
        }
    }

    fn holds(w: *Walk, in: usize, name: S, depth: usize) bool {
        if (w.declared.contains(.{ .scope = in, .name = name })) return true;
        // Two modules can import each other.
        if (depth == 8) return false;
        for (w.scopes.items[in].globs.items) |glob| {
            const target = w.moduleAt(in, glob) orelse continue;
            if (target != in and w.holds(target, name, depth + 1)) return true;
        }
        return false;
    }

    fn enclosing(w: *Walk, from: usize) usize {
        var at = from;
        while (!w.scopes.items[at].module) at = w.scopes.items[at].parent.?;
        return at;
    }

    fn moduleAt(w: *Walk, in: usize, names: []const S) ?usize {
        var at = w.enclosing(in);
        for (names) |name| {
            if (eq(name, "self")) continue;
            if (eq(name, "crate")) {
                at = 0;
            } else if (eq(name, "super")) {
                at = w.enclosing(w.scopes.items[at].parent orelse return null);
            } else at = (w.declared.get(.{ .scope = at, .name = name }) orelse return null).child orelse return null;
        }
        return at;
    }
};

const Source = struct {
    w: *Walk,
    name: S,
    bytes: S,
    lexed: lexer.LexResult,
    tags: []const Tag,
    starts: []const u32,

    fn word(s: Source, i: usize) S {
        const text = s.lexed.slice(s.bytes, i);
        return if (s.tags[i] == .raw_ident) text[2..] else text;
    }

    /// Names from the root of all crates have no scope.
    fn use(s: Source, in: ?usize, i: usize) !void {
        const w = s.w;
        const name = s.word(i);
        const place = if (in) |scope|
            (try w.used.getOrPutValue(w.a, .{ .scope = scope, .name = name }, .{})).value_ptr
        else
            (try w.absolute.getOrPutValue(w.a, name, .{})).value_ptr;
        if (place.file.len == 0) place.* = .{ .file = s.name, .bytes = s.bytes, .at = s.starts[i] };
    }

    fn is(s: Source, i: usize, text: S) bool {
        return i < s.tags.len and s.tags[i] != .eof and eq(s.word(i), text);
    }

    fn string(s: Source, i: usize) !?S {
        if (i >= s.tags.len or (s.tags[i] != .str_lit and s.tags[i] != .raw_str_lit)) return null;
        return try lexer.unescapeStringLit(s.w.a, s.word(i), s.tags[i]);
    }

    /// After the bracket that closes the one at `start`.
    fn closed(s: Source, start: usize) usize {
        var depth: usize = 0;
        var i = start;
        while (s.tags[i] != .eof) : (i += 1) switch (s.tags[i]) {
            .l_brace, .l_bracket, .l_paren => depth += 1,
            .r_brace, .r_bracket, .r_paren => {
                depth -|= 1;
                if (depth == 0) return i + 1;
            },
            else => {},
        };
        return i;
    }

    /// After what an attribute before `start` is about: an item, a statement, a field, an argument or a match arm.
    fn afterItem(s: Source, start: usize) usize {
        var i = start;
        while (s.tags[i] == .pound and s.tags[i + 1] == .l_bracket) i = s.closed(i + 1);
        var first = i;
        if (s.tags[first] == .kw_pub) {
            first += 1;
            if (s.tags[first] == .l_paren) first = s.closed(first);
        }
        // A comma can also stand between generic parameters.
        const item = switch (s.tags[first]) {
            .kw_fn,
            .kw_impl,
            .kw_struct,
            .kw_enum,
            .kw_trait,
            .kw_type,
            .kw_unsafe,
            .kw_const,
            .kw_static,
            .kw_use,
            .kw_mod,
            .kw_extern,
            .kw_async,
            .kw_macro_rules,
            .kw_let,
            => true,
            else => s.tags[first].isIdentLike() and s.tags[first + 1].isAnyKeywordOrIdent(),
        };
        while (s.tags[i] != .eof) switch (s.tags[i]) {
            .semi => return i + 1,
            .comma => {
                i += 1;
                if (!item) return i;
            },
            .l_bracket, .l_paren => i = s.closed(i),
            .l_brace => {
                i = s.closed(i);
                if (s.tags[i] == .comma and !item) return i + 1;
                if (s.tags[i] != .semi and s.tags[i] != .kw_else and s.tags[i] != .dot) return i;
            },
            .r_brace, .r_bracket, .r_paren => return i,
            else => i += 1,
        };
        return i;
    }

    /// The bracket that closes what `start` lies in.
    fn blockEnd(s: Source, start: usize) usize {
        var i = start;
        while (true) switch (s.tags[i]) {
            .eof, .r_brace => return i,
            .l_brace, .l_bracket, .l_paren => i = s.closed(i),
            else => i += 1,
        };
    }

    /// Reads one tree of `use` and returns the index after it.
    fn tree(s: Source, in: usize, start: usize, before: []const S, absolute: bool) anyerror!usize {
        const w = s.w;
        var i = start;
        var names: ArrayList(S) = .empty;
        try names.appendSlice(w.a, before);
        var all = absolute;
        if (s.tags[i] == .colon_colon) {
            if (before.len == 0) all = true;
            i += 1;
        }
        while (true) {
            const tag = s.tags[i];
            if (tag == .l_brace) {
                i += 1;
                while (s.tags[i] != .r_brace and s.tags[i] != .eof and s.tags[i] != .semi) {
                    const next = try s.tree(in, i, names.items, all);
                    i = if (s.tags[next] == .comma) next + 1 else next;
                    if (i == next and s.tags[i] != .r_brace) return i;
                }
                return if (s.tags[i] == .r_brace) i + 1 else i;
            }
            if (tag == .star) {
                if (!all) try w.scopes.items[in].globs.append(w.a, names.items);
                return i + 1;
            }
            // `$crate` and what a macro puts here.
            if (tag == .dollar) return s.pastTree(i);
            if (!tag.isAnyKeywordOrIdent()) return i;
            const text = s.word(i);
            if (names.items.len == 0 and tag.isIdentLike()) {
                try s.use(if (all) null else in, i);
            }
            i += 1;
            if (s.tags[i] == .colon_colon) {
                try names.append(w.a, text);
                i += 1;
                continue;
            }
            if (s.tags[i] == .kw_as) {
                if (s.tags[i + 1].isIdentLike()) try w.declare(in, s.word(i + 1), null);
                return i + 2;
            }
            // `use json;` and `use json::json;` leave the crate its name.
            if (names.items.len != 0 and !eq(names.items[0], text)) {
                try w.declare(in, if (tag == .kw_self) names.items[names.items.len - 1] else text, null);
            }
            return i;
        }
    }

    fn pastTree(s: Source, start: usize) usize {
        var i = start;
        while (true) switch (s.tags[i]) {
            .l_brace => i = s.closed(i),
            .comma, .semi, .r_brace, .eof => return i,
            else => i += 1,
        };
    }

    fn scan(s: Source, root: modules.Dir, top: usize, depth: usize) anyerror!void {
        const w = s.w;
        const a = w.a;
        const tags = s.tags;
        const Where = struct { dir: modules.Dir, scope: usize };
        var here: Where = .{ .dir = root, .scope = top };
        var parents: ArrayList(Where) = .empty;
        var explicit: ?S = null;
        var macro_end: usize = 0;
        var i: usize = 0;
        while (tags[i] != .eof) {
            const tag = tags[i];
            switch (tag) {
                .kw_macro_rules => if (tags[i + 1] == .bang and tags[i + 2].isAnyKeywordOrIdent()) {
                    macro_end = s.closed(i + 3);
                    i += 3;
                    continue;
                },
                .pound => {
                    const inner = tags[i + 1] == .bang;
                    const open = i + 1 + @as(usize, @intFromBool(inner));
                    if (tags[open] != .l_bracket or tags[open + 1] == .eof) {
                        i += 1;
                        continue;
                    }
                    const end = s.closed(open);
                    if (tags[open + 2] == .l_paren and tags[open + 3] != .eof) {
                        const attr = s.is(open + 1, "cfg_attr");
                        if (attr or s.is(open + 1, "cfg")) {
                            const yes = try w.on(s.bytes[s.starts[open + 3]..s.starts[end - 1]]);
                            if (attr) {
                                if (yes) {
                                    for (open + 3..end) |j| {
                                        if (s.is(j, "path") and tags[j + 1] == .eq) {
                                            explicit = try s.string(j + 2) orelse explicit;
                                        }
                                    }
                                }
                                i = if (yes) open + 3 else end;
                            } else i = if (yes) end else if (inner) s.blockEnd(end) else s.afterItem(end);
                            continue;
                        }
                    }
                    if (!inner and s.is(open + 1, "test") and tags[open + 2] == .r_bracket) {
                        i = if (try w.on("test)")) end else s.afterItem(end);
                        continue;
                    }
                    if (s.is(open + 1, "path") and tags[open + 2] == .eq) {
                        explicit = try s.string(open + 3) orelse explicit;
                    }
                    if (depth == 0 and mem.startsWith(u8, s.word(open + 1), "proc_macro")) w.proc_macro = true;
                    i = open + 1;
                    continue;
                },
                .kw_use => {
                    i = try s.tree(here.scope, i + 1, &.{}, false);
                    continue;
                },
                .kw_extern => if (tags[i + 1] == .kw_crate and tags[i + 2].isAnyKeywordOrIdent()) {
                    if (tags[i + 2].isIdentLike()) try s.use(null, i + 2);
                    if (tags[i + 3] == .kw_as and tags[i + 4].isIdentLike()) {
                        // At the root of a crate this name is known in every module.
                        try w.declare(here.scope, s.word(i + 4), null);
                        i += 2;
                    }
                    i += 3;
                    continue;
                },
                .kw_mod => if (tags[i + 1].isIdentLike() and (tags[i + 2] == .semi or tags[i + 2] == .l_brace)) {
                    const inline_ = tags[i + 2] == .l_brace;
                    const name = s.word(i + 1);
                    const inside = try w.scope(here.scope, true);
                    try w.declare(here.scope, name, inside);
                    defer explicit = null;
                    i += 3;
                    const child = here.dir.child(a, a, name, explicit, inline_, Reader.read) catch |err| {
                        // Name collection reports missing and refused modules.
                        if (err != error.FileNotFound and refused(err) == null) return err;
                        continue;
                    };
                    if (inline_) {
                        try parents.append(a, here);
                        here = .{ .dir = child.dir, .scope = inside };
                    } else try w.file(child.file.?, child.source.?, child.dir, inside, depth + 1);
                    continue;
                },
                .kw_struct, .kw_enum, .kw_trait, .kw_type, .kw_union => if (tags[i + 1].isIdentLike())
                    try w.declare(here.scope, s.word(i + 1), null),
                .l_brace => {
                    try parents.append(a, here);
                    here.scope = try w.scope(here.scope, false);
                    explicit = null;
                },
                .r_brace => {
                    here = parents.pop() orelse here;
                    explicit = null;
                },
                .semi => explicit = null,
                else => {},
            }
            // What these hold is code of the crate that uses the macro.
            if (tag.isIdentLike() and tags[i + 1] == .bang) {
                if (mem.find(u8, s.word(i), "quote") != null or s.is(i, "stringify")) {
                    i = s.closed(i + 2);
                    continue;
                }
            }
            if (tag.isIdentLike() and tags[i + 1] == .colon_colon and tags[i + 2] != .lt) {
                const after = i != 0 and tags[i - 1] == .colon_colon;
                if (after and (i < 2 or !(tags[i - 2].isAnyKeywordOrIdent() or tags[i - 2] == .gt))) {
                    try s.use(null, i);
                } else if (!after and (i == 0 or tags[i - 1] != .dollar)) {
                    try s.use(if (i < macro_end) Walk.anywhere else here.scope, i);
                }
            }
            if (tag.isIdentLike() and tags[i + 1] == .bang and s.is(i, "include") and tags[i + 2] == .l_paren) {
                if (try s.string(i + 3)) |name| {
                    const file = try path.join(a, &.{ path.dirname(s.name) orelse ".", name });
                    if (Reader.read(a, file)) |bytes| {
                        try w.file(file, bytes, here.dir, here.scope, depth + 1);
                    } else |err| if (err != error.FileNotFound and refused(err) == null) {
                        return err;
                    }
                }
            }
            i += 1;
        }
    }
};

fn expectNames(a: A, io: Io, dir: S, flags: []const S, want: []const S) !void {
    const got = (try of(a, io, null, dir, &.{"lib.rs"}, flags)).names.keys();
    for (want) |name| {
        for (got) |x| {
            if (eq(x, name)) break;
        } else {
            std.debug.print("missing {s}\n", .{name});
            return error.TestUnexpectedResult;
        }
    }
    for (got) |x| {
        for (want) |name| {
            if (eq(x, name)) break;
        } else {
            std.debug.print("unexpected {s}\n", .{x});
            return error.TestUnexpectedResult;
        }
    }
}

test "rust.package references leave out what the crate declares and what its conditions drop" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "deep");
    const files = [_][2]S{
        .{
            "lib.rs",
            \\#![cfg_attr(test, allow(dead_code))]
            \\extern crate alias as short;
            \\use {a::{b, c}, d as renamed, ::e::f};
            \\mod json;
            \\pub mod inner { use super::*; pub fn x() { json::read(); renamed::y(); outside::z(); } }
            \\mod other { use a::far; pub fn x() { json::read(); } }
            \\#[cfg(feature = "fast")] pub(crate) mod fast { use quick::go; }
            \\#[cfg(not(feature = "fast"))] fn slow<A, B>() { slowly::go(); }
            \\#[cfg_attr(unix, path = "deep/unix.rs")] mod sys;
            \\#[cfg_attr(windows, derive(win::Derive))] struct Plain { #[cfg(windows)] w: win::Handle, u: posix::Fd }
            \\fn f() { { use g::text; text::h(); } text::i(); match 1 { #[cfg(windows)] 1 => win::a(), _ => every::b(), _ => direct::<u8>() } }
            \\macro_rules! m { ($t:ident) => { $crate::x(); $t::y(); made::z(); far::w(); quote!{ ::user::v() } } }
            \\#[test] #[ignore] fn only_a_test() { tested::go(); }
            \\fn q() { <T as Tr>::new::<u8>(); ::rooted::k(); self::nope::l(); Vec::<u8>::new(); } // comment::n
            \\include!("part.inc");
        },
        .{ "json.rs", "use r#type; use crate::b; pub fn read() { \"text::s\"; }" },
        .{ "deep/unix.rs", "use nix::fd;" },
        .{ "part.inc", "fn included() { parts::go(); }" },
    };
    for (files) |file| try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const both = [_]S{
        "alias", "a",    "d",  "e",      "outside", "json",  "nix", "posix", "g", "text",
        "every", "made", "Tr", "rooted", "type",    "parts",
    };
    // `Tr` follows no path, so it is not among them.
    const want = try mem.concat(a, S, &.{ both[0..12], both[13..] });
    try expectNames(a, t.io, root, &.{ "unix", "feature=\"fast\"" }, try mem.concat(a, S, &.{ want, &.{"quick"} }));
    try expectNames(a, t.io, root, &.{"unix"}, try mem.concat(a, S, &.{ want, &.{"slowly"} }));
}

test "rust.package references know a crate of macros by its exports" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "macros.rs",
        .data = "#[proc_macro_derive(Row, attributes(row))] pub fn row(x: proc_macro::TokenStream) -> proc_macro::TokenStream { x }",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "plain.rs", .data = "fn f(x: proc_macro::TokenStream) {}" });
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try t.expect((try of(a, t.io, null, root, &.{"macros.rs"}, &.{})).proc_macro);
    try t.expect(!(try of(a, t.io, null, root, &.{"plain.rs"}, &.{})).proc_macro);
}

test "rust.package references of many conditions are those of each, and a source is read once for each answer" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data =
        \\#[cfg(windows)] use win::a;
        \\#[cfg_attr(unix, path = "sys.rs")] mod other;
        \\#[test] fn f() { tested::b(); }
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "other.rs", .data = "use plain::c;" });
    // It is asked only where the module is read.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "sys.rs", .data = "#[cfg(feature = \"x\")] use posix::d;" });
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var scans: Scans = .{ .a = a };
    const sets = [_][]const S{
        &.{"windows"},                    &.{"unix"}, &.{ "unix", "test" }, &.{ "unix", "feature=\"x\"" },
        &.{ "unix", "debug_assertions" }, &.{},
    };
    for (sets) |flags| {
        const want = try of(a, t.io, null, root, &.{"lib.rs"}, flags);
        const got = try scans.of(t.io, null, root, &.{"lib.rs"}, flags);
        try t.expectEqualDeep(want.names.keys(), got.names.keys());
        try t.expectEqualDeep(want.names.values(), got.names.values());
    }
    try tmp.dir.deleteFile(t.io, "lib.rs");
    for (sets) |flags| _ = try scans.of(t.io, null, root, &.{"lib.rs"}, flags);
    try t.expectError(error.FileNotFound, scans.of(t.io, null, root, &.{"lib.rs"}, &.{ "windows", "test" }));
}
