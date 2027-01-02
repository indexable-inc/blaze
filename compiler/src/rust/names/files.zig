//! The module files of one crate. A file's own `mod` items name the next ones, so
//! any thread can read, lex and parse them before the walk gets there. Only the
//! walk gives a file its number, so the crate is the same however the work was
//! shared, and a wrong guess costs time but no answer.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const cfg = @import("cfg.zig");
const modules = @import("modules.zig");
const tt = @import("tt.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const source = @import("../syntax/source.zig");
const Scratch = @import("../scratch.zig").Scratch;
const known = @import("../symbols.zig").known;
const Arena = @import("../../fast/arena.zig");
const A = std.mem.Allocator;
const Str = []const u8;
const Dir = modules.Dir;
const ArrayList = std.ArrayList;
const Io = std.Io;
const parking = Io.Threaded.global_single_threaded.io();

/// `lost` when the file has no tree: an empty one stands for it, with the reason in its `errors`.
pub const Parsed = struct { view: tt.View, src: Str, tree: tree.Tree, node: tree.Index, lost: bool = false };
pub const Loaded = struct { child: modules.Child, parsed: anyerror!Parsed };

/// What makes a file's tree. What stays lives in `keep` at its exact size, the index of delimiters in `texts`.
pub fn parse(keep: A, texts: A, scratch: *Scratch, symbols: *tt.Symbols, file: source.File) !Parsed {
    const timer = @import("../../accel/platform.zig").Timer.start();
    defer timer.report("parse");
    const top = scratch.mark();
    defer scratch.rewind(top);
    const src = file.bytes;
    var tokens = try source.lexInto(keep, scratch.allocator(), symbols, file);
    var view = tt.index(texts, symbols, tokens, @fromBackingInt(0)) catch |err| switch (err) {
        error.MismatchedDelimiter, error.UnclosedDelimiter, error.InvalidToken => return lose(
            keep,
            &tokens,
            symbols,
            src,
            tt.broken(&tokens, symbols) orelse return err,
        ),
        else => return err,
    };
    const made = try @import("../syntax/parse.zig").parseFull(scratch.allocator(), &view.tokens);
    if (made.tree.faults().len != 0) {
        return lose(keep, &tokens, symbols, src, tt.broken(&tokens, symbols) orelse made.tree.faults()[0]);
    }
    try spell(scratch.allocator(), &made.tree, &view.tokens, symbols, src, 0, 0);
    view.tokens = try view.tokens.keep(keep);
    return .{
        .view = view,
        .src = src,
        .tree = try made.tree.exact(keep, @import("attrs.zig").conditional(&made.tree, view)),
        .node = made.node,
    };
}

fn lose(keep: A, tokens: *const Tokens, symbols: *tt.Symbols, src: Str, why: tree.Error) !Parsed {
    var t: tree.Tree = .{};
    const root = try t.add(keep, @fromBackingInt(0), .{ .root = .{ .attrs = .{}, .items = .{} } });
    try (try t.more(keep)).errors.append(keep, why);
    return .{
        .view = .{ .tokens = try tokens.keep(keep), .symbols = symbols, .buffer = @fromBackingInt(0), .mates = .{} },
        .src = src,
        .tree = t,
        .node = root,
        .lost = true,
    };
}

/// Gives doc comments that a macro reads their text. The others have a node, and `proc.zig` finds theirs in the file.
/// Only of tokens and nodes that are not before the given ones.
pub fn spell(
    scratch: A,
    t: *const tree.Tree,
    tokens: *Tokens,
    symbols: *tt.Symbols,
    src: Str,
    token: u32,
    first: usize,
) !void {
    var left: ArrayList(u32) = .empty;
    for (tokens.tags[token..], token..) |tag, i| {
        if (tag == .doc_outer or tag == .doc_inner) try left.append(scratch, @intCast(i));
    }
    if (left.items.len == 0) return;
    var marked: std.DynamicBitSetUnmanaged = try .initEmpty(scratch, tokens.tags.len);
    for (first..t.len()) |n| {
        const node: tree.Index = @fromBackingInt(@as(u32, @intCast(n)));
        if (t.tag(node) == .doc) marked.set(@backingInt(t.token(node)));
    }
    const text = @constCast(tokens.text.all);
    for (left.items) |i| {
        if (!marked.isSet(i)) text[i] = try source.intern(scratch, symbols, source.comment(src, tokens.starts.?.at(i)));
    }
}

const File = struct {
    files: *Files,
    dir: Dir,
    name: Str,
    path: ?Str,
    /// Set by whoever loads it, the walk or another thread.
    claimed: std.atomic.Value(bool) = .init(false),
    /// The walk extends the tree it gets, so a second `mod` of the same file loads its own.
    taken: bool = false,
    done: Io.Event = .unset,
    result: anyerror!Loaded = undefined,

    pub fn run(f: *File, scratch: *Scratch) void {
        if (!f.files.texts.enter()) return;
        defer f.files.texts.leave();
        if (f.files.over.load(.monotonic) or f.claimed.swap(true, .monotonic)) return;
        f.result = f.files.load(scratch, f.dir, f.name, f.path);
        f.done.set(parking);
    }
};

/// The text of a crate's files and its indexes of delimiters. It ends with the crate's own work, but another thread may
/// then still read a file that nobody wanted, so the last one to leave frees it.
pub const Texts = union(enum) {
    /// They stay as long as the crate.
    kept: A,
    own: struct { arena: Arena, users: std.atomic.Value(u32) = .init(1) },

    pub fn allocator(t: *Texts) A {
        return switch (t.*) {
            .kept => |a| a,
            .own => |*o| o.arena.allocator(),
        };
    }

    /// No, where the memory is gone.
    fn enter(t: *Texts) bool {
        if (t.* == .kept) return true;
        const users = &t.own.users;
        var n = users.load(.monotonic);
        while (n != 0) n = users.cmpxchgWeak(n, n + 1, .acquire, .monotonic) orelse return true;
        return false;
    }

    pub fn leave(t: *Texts) void {
        if (t.* == .own and t.own.users.fetchSub(1, .acq_rel) == 1) t.own.arena.deinit();
    }
};

pub const Files = struct {
    /// Shared by the threads.
    a: A,
    texts: Texts,
    symbols: *tt.Symbols,
    edition: ids.Edition,
    cfg: cfg.Set,
    read: modules.Read,
    /// Null when no other thread helps.
    queue: ?*Queue = null,
    /// The crate's place in the plan, for who reads its files.
    unit: u32 = 0,
    ahead: std.StringHashMapUnmanaged(*File) = .empty,
    /// The crate is built. Files still waiting were guesses.
    over: std.atomic.Value(bool) = .init(false),

    /// The file of `mod name;`, for the walk.
    pub fn take(f: *Files, scratch: *Scratch, dir: Dir, name: Str, path: ?Str) anyerror!Loaded {
        const q = f.queue orelse return f.load(scratch, dir, name, path);
        const file = blk: {
            const top = scratch.mark();
            defer scratch.rewind(top);
            const k = try key(scratch.allocator(), dir, name, path);
            q.mutex.lockUncancelable(parking);
            defer q.mutex.unlock(parking);
            break :blk f.ahead.get(k);
        } orelse return f.load(scratch, dir, name, path);
        if (file.taken) return f.load(scratch, dir, name, path);
        file.taken = true;
        if (!file.claimed.swap(true, .monotonic)) return f.load(scratch, dir, name, path);
        file.done.waitUncancelable(parking);
        return file.result;
    }

    fn load(f: *Files, scratch: *Scratch, dir: Dir, name: Str, path: ?Str) anyerror!Loaded {
        const child = try dir.child(f.a, f.texts.allocator(), name, path, false, f.read);
        const parsed = parse(f.a, f.texts.allocator(), scratch, f.symbols, .{
            .path = child.file.?,
            .bytes = child.source.?,
            .edition = f.edition,
            .docs = .unspelled,
        });
        if (parsed) |*p| try f.ask(scratch, p, child.dir) else |_| {}
        return .{ .child = child, .parsed = parsed };
    }

    /// Queues the files this one names. Whatever macros or `cfg_attr` decide is left to the walk.
    pub fn ask(f: *Files, scratch: *Scratch, p: *const Parsed, dir: Dir) A.Error!void {
        const q = f.queue orelse return;
        if (p.tree.tag(p.node) != .root) return;
        const top = scratch.mark();
        defer scratch.rewind(top);
        var found: ArrayList(*File) = .empty;
        try f.scan(scratch.allocator(), p, dir, p.tree.as(.root, p.node).items, &found, 0);
        if (found.items.len == 0) return;
        q.mutex.lockUncancelable(parking);
        defer q.mutex.unlock(parking);
        const texts = f.texts.allocator();
        for (found.items) |file| {
            const slot = try f.ahead.getOrPut(texts, try key(texts, file.dir, file.name, file.path));
            if (slot.found_existing) continue;
            slot.value_ptr.* = file;
            try q.files.append(q.a, file);
            q.wake.signal(parking);
        }
    }

    fn scan(
        f: *Files,
        a: A,
        p: *const Parsed,
        dir: Dir,
        items: tree.List,
        out: *ArrayList(*File),
        depth: u32,
    ) A.Error!void {
        if (depth == 64) return;
        const tr = &p.tree;
        next: for (tr.list(items)) |n| {
            if (tr.tag(n) != .item_mod) continue;
            const x = tr.as(.item_mod, n);
            if (x.inline_ == .inline_ and x.items.len == 0) continue;
            var path: ?Str = null;
            for (tr.list(x.attrs)) |at| {
                if (tr.tag(at) != .attr) continue;
                const attr = tr.as(.attr, at);
                const name = tr.as(.path, attr.path);
                if (name.segments.len != 1) continue;
                const start = @backingInt(tr.token(tr.list(name.segments)[0]));
                const args = @backingInt(attr.args.start);
                const end = @backingInt(attr.args.end);
                const word = p.view.tokens.text.at(start);
                if (word == known("cfg")) {
                    var active: ArrayList(cfg.Range) = .empty;
                    // Judged when the item is collected.
                    var needs: cfg.Needs = .{};
                    if (!(cfg.appendActive(a, p.view, start, end, f.cfg, &active, &needs) catch continue :next)) {
                        continue :next;
                    }
                } else if (word == known("path")) {
                    const tags = p.view.tokens.tags;
                    if (end != args + 2 or tags[args] != .eq) continue :next;
                    if (tags[args + 1] != .str_lit and tags[args + 1] != .raw_str_lit) continue :next;
                    path = @import("../syntax/lexer.zig").unescapeStringLit(
                        f.texts.allocator(),
                        p.view.word(args + 1),
                        @fromBackingInt(@backingInt(tags[args + 1])),
                    ) catch |err| switch (err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        error.InvalidLiteral => continue :next,
                    };
                }
            }
            const name = p.view.word(@backingInt(x.name));
            if (x.inline_ == .inline_) {
                const child = dir.child(f.a, f.texts.allocator(), name, path, true, f.read) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => continue,
                };
                try f.scan(a, p, child.dir, x.items, out, depth + 1);
                continue;
            }
            const file = try f.a.create(File);
            file.* = .{ .files = f, .dir = dir, .name = name, .path = path };
            try out.append(a, file);
        }
    }

    /// Everything the search for a module depends on.
    fn key(a: A, dir: Dir, name: Str, path: ?Str) A.Error!Str {
        return if (path) |p|
            std.mem.concat(a, u8, &.{ "=", dir.explicit, "/", p })
        else
            std.mem.concat(a, u8, &.{ "+", dir.implicit, "/", name });
    }
};

/// Crates whose dependencies are built, and files those crates will ask for. A thread takes a crate
/// first: only crates make other crates possible.
pub const Queue = struct {
    a: A,
    mutex: Io.Mutex = .init,
    wake: Io.Condition = .init,
    crates: ArrayList(u32) = .empty,
    crate_at: usize = 0,
    files: ArrayList(*File) = .empty,
    file_at: usize = 0,
    /// Crates not built yet. Zero lets every thread go.
    left: usize,

    pub const Job = union(enum) { crate: u32, file: *File };

    pub fn next(q: *Queue) ?Job {
        q.mutex.lockUncancelable(parking);
        defer q.mutex.unlock(parking);
        while (q.left != 0) {
            if (q.crate_at < q.crates.items.len) {
                defer q.crate_at += 1;
                return .{ .crate = q.crates.items[q.crate_at] };
            }
            if (q.file_at < q.files.items.len) {
                defer q.file_at += 1;
                return .{ .file = q.files.items[q.file_at] };
            }
            q.wake.waitUncancelable(parking, &q.mutex);
        }
        return null;
    }

    /// One crate is built and `ready` can start. Null ends the queue.
    pub fn finish(q: *Queue, ready: ?[]const u32) A.Error!void {
        q.mutex.lockUncancelable(parking);
        defer q.mutex.unlock(parking);
        defer q.wake.broadcast(parking);
        if (ready) |list| {
            errdefer q.left = 0;
            try q.crates.appendSlice(q.a, list);
            q.left -|= 1;
        } else q.left = 0;
    }
};

test "rust.names a file without a tree says at which token it broke" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    var scratch: Scratch = .init(t.allocator);
    defer scratch.deinit();
    for ([_]struct { Str, usize, Str }{
        .{ "fn a() { (1 }", 9, "this bracket is never closed" },
        .{ "fn a() { 1 } }", 13, "this bracket closes nothing" },
        .{ "fn a() { 1) }", 10, "this bracket closes nothing" },
        .{ "fn a() { if true { 1 }\nfn b() {}", 7, "this bracket is never closed" },
        .{ "fn a() { \"abc }", 9, "this string has no end" },
        .{ "fn a() { /* abc }", 9, "this comment has no end" },
        .{ "fn a() { 1 + ; }", 13, "expected identifier" },
    }) |case| {
        const made = try parse(a, a, &scratch, syms, .{ .path = "lib.rs", .bytes = case[0], .edition = .rust2021 });
        const why = made.tree.faults()[0];
        try t.expect(made.lost);
        try t.expectEqual(case[1], made.view.tokens.starts.?.at(@backingInt(why.token)));
        try t.expectEqualStrings(case[2], why.message);
    }
    const valid = try parse(a, a, &scratch, syms, .{
        .path = "lib.rs",
        .bytes = "fn a() { [(1)] }",
        .edition = .rust2021,
    });
    try t.expect(!valid.lost);
}
