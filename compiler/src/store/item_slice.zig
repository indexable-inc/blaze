//! Byte ranges borrow the original source. Only the item table is allocated.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;
pub const Hash = [32]u8;
pub const ItemKind = enum(u8) { @"fn", @"struct", @"enum", trait, impl, @"const", static, type, mod, use, macro_rules, extern_block, macro_call };

pub const SlicedItem = struct {
    kind: ItemKind,
    start: u32,
    end: u32,
    name_start: u32,
    name_end: u32,
    sig_start: u32,
    sig_end: u32,
    body_start: u32,
    body_end: u32,
    sig_hash: Hash,
    body_hash: Hash,
    pub fn fullSlice(self: SlicedItem, src: []const u8) []const u8 {
        return src[self.start..self.end];
    }
    pub fn nameSlice(self: SlicedItem, src: []const u8) []const u8 {
        return src[self.name_start..self.name_end];
    }
    pub fn sigSlice(self: SlicedItem, src: []const u8) []const u8 {
        return src[self.sig_start..self.sig_end];
    }
    pub fn bodySlice(self: SlicedItem, src: []const u8) []const u8 {
        return src[self.body_start..self.body_end];
    }
};

pub const SlicedFile = struct {
    items: std.ArrayListUnmanaged(SlicedItem) = .empty,
    pub fn deinit(self: *SlicedFile, gpa: Allocator) void {
        self.items.deinit(gpa);
    }
};

fn digest(comptime domain: []const u8, kind: ItemKind, bytes: []const u8) Hash {
    var hash = Blake3.init(.{});
    hash.update("blaze.item." ++ domain ++ ".v1:");
    hash.update(&.{@backingInt(kind)});
    hash.update(bytes);
    var out: Hash = undefined;
    hash.final(&out);
    return out;
}

const Span = struct {
    a: usize,
    b: usize,
    fn is(t: Span, s: []const u8, word: []const u8) bool {
        return std.mem.eql(u8, s[t.a..t.b], word);
    }
};
fn ident(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_' or c >= 128;
}
fn opening(c: u8) bool {
    return c == '{' or c == '(' or c == '[';
}
const Scanner = struct {
    s: []const u8,
    i: usize = 0,
    fn at(l: *Scanner, p: usize) u8 {
        return if (p < l.s.len) l.s[p] else 0;
    }
    fn trivia(l: *Scanner) !void {
        while (l.i < l.s.len) {
            const c = l.s[l.i];
            if (std.ascii.isWhitespace(c)) {
                l.i += 1;
                continue;
            }
            if (c != '/') break;
            switch (l.at(l.i + 1)) {
                '/' => l.i = std.mem.findScalarPos(u8, l.s, l.i + 2, '\n') orelse l.s.len,
                '*' => {
                    l.i += 2;
                    var depth: usize = 1;
                    while (depth != 0) {
                        if (l.i >= l.s.len) return error.UnclosedComment;
                        const x = l.s[l.i];
                        l.i += 1;
                        if (x == '/' and l.at(l.i) == '*') {
                            depth += 1;
                            l.i += 1;
                        } else if (x == '*' and l.at(l.i) == '/') {
                            depth -= 1;
                            l.i += 1;
                        }
                    }
                },
                else => break,
            }
        }
    }

    // Consume literals atomically. An unescaped character must be followed
    // immediately by a quote after one UTF-8 scalar, unlike a lifetime.
    fn literal(l: *Scanner) !bool {
        const a = l.i;
        var p = a;
        if (l.at(p) == 'b' or l.at(p) == 'c') p += 1;
        if (l.at(p) == 'r') {
            p += 1;
            const first = p;
            while (l.at(p) == '#') p += 1;
            if (l.at(p) != '"') return false;
            const hashes = l.s[first..p];
            while (std.mem.findScalarPos(u8, l.s, p + 1, '"')) |q| {
                if (std.mem.startsWith(u8, l.s[q + 1 ..], hashes)) {
                    l.i = q + 1 + hashes.len;
                    return true;
                }
                p = q;
            }
            return error.UnclosedString;
        }
        const quote = l.at(p);
        if (quote != '"' and quote != '\'') return false;
        p += 1;
        if (quote == '\'' and l.at(p) != '\\') {
            p += 1;
            while (l.at(p) & 0xc0 == 0x80) p += 1;
            if (l.at(p) != quote) return false;
            l.i = p + 1;
            return true;
        }
        while (p < l.s.len) : (p += 1) {
            if (l.s[p] == quote) {
                l.i = p + 1;
                return true;
            }
            if (l.s[p] == '\\') p += 1;
        }
        return error.UnclosedString;
    }

    fn next(l: *Scanner) !Span {
        try l.trivia();
        const a = l.i;
        if (a == l.s.len) return error.UnexpectedEof;
        const c = l.s[a];
        if (!try l.literal()) {
            l.i += 1;
            if (ident(c)) {
                if (c == 'r' and l.at(l.i) == '#' and ident(l.at(l.i + 1))) l.i += 1;
                while (ident(l.at(l.i))) l.i += 1;
            } else if (c == '-' and l.at(l.i) == '>') l.i += 1;
        }
        return .{ .a = a, .b = l.i };
    }

    // The opening delimiter has already been consumed. Keep the hot path
    // for ordinary body bytes independent of header tokenization.
    fn group(l: *Scanner) !void {
        var depth: usize = 1;
        while (l.i < l.s.len) {
            switch (l.s[l.i]) {
                '{', '[', '(' => depth += 1,
                '}', ']', ')' => {
                    depth -= 1;
                    if (depth == 0) {
                        l.i += 1;
                        return;
                    }
                },
                '/' => {
                    const before = l.i;
                    try l.trivia();
                    if (before != l.i) continue;
                },
                '"', '\'', 'r', 'b', 'c' => if (try l.literal()) continue,
                else => {},
            }
            l.i += 1;
        }
        return error.UnclosedGroup;
    }
};

fn keyword(t: Span, s: []const u8) ?ItemKind {
    inline for (.{ ItemKind.@"fn", ItemKind.@"struct", ItemKind.@"enum", ItemKind.trait, ItemKind.impl, ItemKind.@"const", ItemKind.static, ItemKind.type, ItemKind.mod, ItemKind.use, ItemKind.macro_rules }) |k| {
        if (t.is(s, @tagName(k))) return k;
    }
    if (t.is(s, "union")) return .@"struct";
    return null;
}
fn trim(s: []const u8, a: usize, b: usize) usize {
    var end = b;
    while (end > a and std.ascii.isWhitespace(s[end - 1])) end -= 1;
    return end;
}

fn item(l: *Scanner, start: usize, first: Span) !SlicedItem {
    const s = l.s;
    var t = first;
    var constant = false;
    var external = false;
    const kind: ItemKind = while (true) {
        if (t.is(s, "pub")) {
            try l.trivia();
            if (l.at(l.i) == '(') {
                l.i += 1;
                try l.group();
            }
        } else if (t.is(s, "extern")) {
            external = true;
            try l.trivia();
            _ = try l.literal();
        } else if (t.is(s, "const")) {
            constant = true;
        } else if (!t.is(s, "unsafe") and !t.is(s, "async") and !t.is(s, "default") and !t.is(s, "auto")) {
            if (external and s[t.a] == '{') break .extern_block;
            // An extern crate declaration imports a name like a use item.
            if (external and t.is(s, "crate")) break .use;
            if (constant and !t.is(s, "fn") and !t.is(s, "impl") and !t.is(s, "trait")) break .@"const";
            break keyword(t, s) orelse .macro_call;
        }
        t = try l.next();
    };
    var name = Span{ .a = t.a, .b = t.a };
    switch (kind) {
        .extern_block => {},
        .macro_call => {
            name = t;
            while (true) {
                t = try l.next();
                if (t.is(s, "!")) break;
                if (!t.is(s, ":")) name = t;
                if (!ident(s[t.a]) and s[t.a] != ':') return error.ExpectedMacro;
            }
            t = try l.next();
        },
        .macro_rules => {
            if (!(try l.next()).is(s, "!")) return error.ExpectedMacro;
            name = try l.next();
            t = try l.next();
        },
        .impl => t = try l.next(),
        else => {
            if (kind != .@"const") t = try l.next();
            if (kind == .static and t.is(s, "mut")) t = try l.next();
            name = t;
            if (kind != .use) t = try l.next();
        },
    }
    const assignment = kind == .@"const" or kind == .static or kind == .type;
    const mac = kind == .macro_call or kind == .macro_rules;
    var angles: usize = 0;
    var split: ?usize = null;
    var body: ?usize = null;
    var in_where = false;
    var bang = false;
    var previous_ident = false;
    while (true) : (t = try l.next()) {
        const c = s[t.a];
        if (c == ';') break;
        if (kind == .impl and angles == 0 and !in_where) {
            if (t.is(s, "where")) in_where = true else if (name.a == name.b and c != '<') name = t;
        }
        if (opening(c)) {
            try l.group();
            if (mac or (c == '{' and !assignment and kind != .use and angles == 0 and !bang)) {
                split = t.a;
                body = t.a;
                if (mac and c != '{') {
                    if (!(try l.next()).is(s, ";")) return error.ExpectedSemicolon;
                }
                break;
            }
        } else if (body == null) {
            if (c == '<') angles += 1;
            if (c == '>') angles -|= 1;
            if (c == '=' and assignment and angles == 0) {
                split = t.a;
                body = t.a;
            }
        }
        if (kind == .impl and !in_where and name.a != name.b) name.b = l.i;
        if (kind == .use and ident(c)) name = t;
        bang = c == '!' and previous_ident;
        previous_ident = ident(c);
    }
    const end = l.i;
    const sig_end = if (kind == .use) end else trim(s, start, split orelse t.a);
    const body_start = body orelse end;
    return .{ .kind = kind, .start = @intCast(start), .end = @intCast(end), .name_start = @intCast(name.a), .name_end = @intCast(name.b), .sig_start = @intCast(start), .sig_end = @intCast(sig_end), .body_start = @intCast(body_start), .body_end = @intCast(end), .sig_hash = digest("sig", kind, s[start..sig_end]), .body_hash = digest("body", kind, s[body_start..end]) };
}

pub fn sliceSource(gpa: Allocator, src: []const u8) !SlicedFile {
    if (src.len > std.math.maxInt(u32)) return error.FileTooLarge;
    var result: SlicedFile = .{};
    errdefer result.deinit(gpa);
    var l = Scanner{ .s = src };
    var outer: ?usize = null;
    while (true) {
        try l.trivia();
        if (l.i == src.len) break;
        const t = try l.next();
        if (t.is(src, ";")) {
            outer = null;
            continue;
        }
        if (t.is(src, "#")) {
            var bracket = try l.next();
            const inner = bracket.is(src, "!");
            if (inner) bracket = try l.next();
            if (!bracket.is(src, "[")) return error.ExpectedAttribute;
            try l.group();
            if (inner) outer = null else if (outer == null) {
                outer = t.a;
            }
            continue;
        }
        try result.items.append(gpa, try item(&l, outer orelse t.a, t));
        outer = null;
    }
    return result;
}

pub const DiffStats = struct {
    sig_changed: u32 = 0,
    body_only_changed: u32 = 0,
    unchanged: u32 = 0,
    fn count(d: *DiffStats, a: SlicedItem, b: SlicedItem) void {
        if (!std.mem.eql(u8, &a.sig_hash, &b.sig_hash)) d.sig_changed += 1 else if (!std.mem.eql(u8, &a.body_hash, &b.body_hash)) d.body_only_changed += 1 else d.unchanged += 1;
    }
};
fn same(a: SlicedItem, x: []const u8, b: SlicedItem, y: []const u8) bool {
    return a.kind == b.kind and std.mem.eql(u8, a.nameSlice(x), b.nameSlice(y));
}
// The public diff is infallible. Under memory pressure compute ranks directly.
fn diffByRank(x: []const u8, old: []const SlicedItem, y: []const u8, new: []const SlicedItem) DiffStats {
    var d: DiffStats = .{};
    var remaining = old.len;
    for (new, 0..) |b, i| {
        var rank: usize = 0;
        for (new[0..i]) |p| {
            if (same(p, y, b, y)) rank += 1;
        }
        for (old) |a| {
            if (!same(a, x, b, y)) continue;
            if (rank == 0) {
                d.count(a, b);
                remaining -= 1;
                break;
            }
            rank -= 1;
        } else d.sig_changed += 1;
    }
    d.sig_changed += @intCast(remaining);
    return d;
}
fn bucket(it: SlicedItem, s: []const u8, n: usize) usize {
    return @intCast(std.hash.Wyhash.hash(@backingInt(it.kind), it.nameSlice(s)) % n);
}
pub fn diffSlicedFiles(old_src: []const u8, old_items: []const SlicedItem, new_src: []const u8, new_items: []const SlicedItem) DiffStats {
    const n = old_items.len;
    if (n == 0) return .{ .sig_changed = @intCast(new_items.len) };
    const alloc = std.heap.smp_allocator;
    const buf = alloc.alloc(usize, n * 2) catch return diffByRank(old_src, old_items, new_src, new_items);
    defer alloc.free(buf);
    const heads = buf[0..n];
    const links = buf[n..];
    @memset(heads, n);
    // Reverse insertion keeps each collision chain in source order.
    var i = n;
    while (i != 0) {
        i -= 1;
        const h = bucket(old_items[i], old_src, n);
        links[i] = heads[h];
        heads[h] = i;
    }
    var d: DiffStats = .{};
    var remaining = n;
    for (new_items) |b| {
        var link = &heads[bucket(b, new_src, n)];
        while (link.* != n) {
            const a = old_items[link.*];
            if (same(a, old_src, b, new_src)) {
                d.count(a, b);
                remaining -= 1;
                link.* = links[link.*];
                break;
            }
            link = &links[link.*];
        } else d.sig_changed += 1;
    }
    d.sig_changed += @intCast(remaining);
    return d;
}

test "lifetimes, attributes and nested lexical islands preserve signature identity" {
    const pre =
        \\#![no_std]
        \\#[cfg(test)] #[inline] pub(in crate::x) const unsafe extern "C" fn f<'a: 'b, 'b, T: X<{3}>>(x: &'a T) -> T where T: Copy
    ;
    const x = pre ++
        \\ { /* } /* { */ */ let _ = (br##"}"#"##, cr"(", b']', '\'', '\u{1f600}', c"}"); // }
        \\ *x } struct S(u32); const K: X<A=B> = {3};
    ;
    const y = pre ++ " { todo!() } const K: X<A=B> = {3}; struct S(u32);";
    const g = std.testing.allocator;
    var a = try sliceSource(g, x);
    defer a.deinit(g);
    var b = try sliceSource(g, y);
    defer b.deinit(g);
    const items = a.items.items;
    try std.testing.expectEqual(3, items.len);
    try std.testing.expectEqualStrings(pre["#![no_std]\n".len..], items[0].sigSlice(x));
    try std.testing.expectEqualStrings("= {3};", items[2].bodySlice(x));
    try std.testing.expectEqualDeep(DiffStats{ .body_only_changed = 1, .unchanged = 2 }, diffSlicedFiles(x, items, y, b.items.items));
}
pub const DiscoveredFile = struct { path: []u8, size: u64 };
pub const PreloadedFile = struct { path: []u8, src: []u8 };
pub const DirSliceFile = struct { path: []u8, byte_len: usize, items: std.ArrayListUnmanaged(SlicedItem) = .empty, file_hash: Hash = @splat(0) };
pub const DirSliceResult = struct {
    files: []DirSliceFile,
    total_bytes: usize,
    total_items: usize,
    pub fn deinit(self: *DirSliceResult, gpa: Allocator) void {
        for (self.files) |*f| {
            gpa.free(f.path);
            f.items.deinit(std.heap.smp_allocator);
        }
        gpa.free(self.files);
    }
};
fn discover(gpa: Allocator, io: std.Io, root: []const u8, list: *std.ArrayListUnmanaged(DiscoveredFile)) !void {
    var dir = try std.Io.Dir.cwd().openDir(io, root, .{ .iterate = true });
    defer dir.close(io);
    var iter = dir.iterate();
    while (try iter.next(io)) |entry| {
        if (entry.kind == .directory) {
            for ([_][]const u8{ ".git", "target", "zig-out", ".zig-cache", ".blaze" }) |skip| {
                if (std.mem.eql(u8, entry.name, skip)) break;
            } else {
                const path = try std.fs.path.join(gpa, &.{ root, entry.name });
                defer gpa.free(path);
                try discover(gpa, io, path, list);
            }
        } else if (entry.kind == .file and (std.mem.endsWith(u8, entry.name, ".bl") or std.mem.endsWith(u8, entry.name, ".rs"))) {
            const stat = try dir.statFile(io, entry.name, .{});
            const path = try std.fs.path.join(gpa, &.{ root, entry.name });
            errdefer gpa.free(path);
            try list.append(gpa, .{ .path = path, .size = stat.size });
        }
    }
}
fn largestFirst(_: void, a: DiscoveredFile, b: DiscoveredFile) bool {
    return if (a.size == b.size) std.mem.lessThan(u8, a.path, b.path) else a.size > b.size;
}
pub fn discoverRsFiles(gpa: Allocator, root_dir: []const u8) ![]DiscoveredFile {
    var threaded = std.Io.Threaded.init(gpa, .{});
    defer threaded.deinit();
    var list: std.ArrayListUnmanaged(DiscoveredFile) = .empty;
    errdefer {
        for (list.items) |f| gpa.free(f.path);
        list.deinit(gpa);
    }
    try discover(gpa, threaded.io(), root_dir, &list);
    std.mem.sortUnstable(DiscoveredFile, list.items, {}, largestFirst);
    return list.toOwnedSlice(gpa);
}
pub fn freeDiscoveredFiles(gpa: Allocator, files: []DiscoveredFile) void {
    for (files) |f| gpa.free(f.path);
    gpa.free(files);
}
fn readSource(gpa: Allocator, io: std.Io, path: []const u8) ![]u8 {
    return std.Io.Dir.cwd().readFileAlloc(io, path, gpa, .limited(std.math.maxInt(u32)));
}
pub fn preloadFiles(gpa: Allocator, discovered: []const DiscoveredFile) ![]PreloadedFile {
    var threaded = std.Io.Threaded.init(gpa, .{});
    defer threaded.deinit();
    const files = try gpa.alloc(PreloadedFile, discovered.len);
    var done: usize = 0;
    errdefer {
        for (files[0..done]) |f| {
            gpa.free(f.path);
            gpa.free(f.src);
        }
        gpa.free(files);
    }
    for (files, discovered) |*f, input| {
        const path = try gpa.dupe(u8, input.path);
        errdefer gpa.free(path);
        f.* = .{ .path = path, .src = try readSource(gpa, threaded.io(), path) };
        done += 1;
    }
    return files;
}
pub fn freePreloadedFiles(gpa: Allocator, files: []PreloadedFile) void {
    for (files) |f| {
        gpa.free(f.path);
        gpa.free(f.src);
    }
    gpa.free(files);
}
fn precedes(files: []const PreloadedFile, a: usize, b: usize) bool {
    const x = files[a];
    const y = files[b];
    return largestFirst({}, .{ .path = x.path, .size = x.src.len }, .{ .path = y.path, .size = y.src.len });
}

// Discovery already orders the common path. Allocate an index only for
// caller-supplied batches that arrived out of order.
fn schedule(gpa: Allocator, files: []const PreloadedFile) !?[]usize {
    for (files, 0..) |_, i| {
        if (i == 0 or !precedes(files, i, i - 1)) continue;
        const order = try gpa.alloc(usize, files.len);
        for (order, 0..) |*index, j| index.* = j;
        std.mem.sortUnstable(usize, order, files, precedes);
        return order;
    }
    return null;
}

const SliceBatch = struct {
    order: ?[]const usize,
    io: std.Io,
    loaded: ?[]const PreloadedFile,
    files: []DirSliceFile,
    next: std.atomic.Value(usize) = .init(0),
    fn run(self: *SliceBatch) !void {
        const alloc = std.heap.smp_allocator;
        while (true) {
            const rank = self.next.fetchAdd(1, .monotonic);
            if (rank >= self.files.len) return;
            const i = if (self.order) |order| order[rank] else rank;
            const file = &self.files[i];
            const src = if (self.loaded) |inputs| inputs[i].src else try readSource(alloc, self.io, file.path);
            defer if (self.loaded == null) alloc.free(src);
            file.byte_len = src.len;
            file.items = (try sliceSource(alloc, src)).items;
            file.file_hash = @import("../cas.zig").hashRaw(src);
        }
    }
};
/// Submit one batch at a time. The caller participates as worker zero.
pub const WorkerPool = struct {
    gpa: Allocator,
    state: *State,
    const State = struct {
        threaded: std.Io.Threaded,
        slots: [17]Slot = undefined,
        started: usize = 0,
    };
    const Slot = struct {
        thread: std.Thread = undefined,
        ready: std.Io.Semaphore = .{},
        done: std.Io.Semaphore = .{},
        batch: ?*SliceBatch = null,
        failure: ?anyerror = null,
        fn loop(slot: *Slot, io: std.Io) void {
            while (true) {
                slot.ready.waitUncancelable(io);
                const batch = slot.batch orelse return;
                slot.failure = null;
                batch.run() catch |err| {
                    slot.failure = err;
                };
                slot.done.post(io);
            }
        }
    };
    pub fn init(gpa: Allocator, num_workers: u32) !WorkerPool {
        const count = @min(18, if (num_workers == 0) try std.Thread.getCpuCount() else num_workers);
        const state = try gpa.create(State);
        state.* = .{ .threaded = std.Io.Threaded.init(std.heap.smp_allocator, .{}) };
        var pool = WorkerPool{ .gpa = gpa, .state = state };
        errdefer pool.deinit();
        for (state.slots[0 .. count - 1]) |*slot| {
            slot.* = .{};
            slot.thread = try std.Thread.spawn(.{}, Slot.loop, .{ slot, state.threaded.io() });
            state.started += 1;
        }
        return pool;
    }
    pub fn deinit(self: *WorkerPool) void {
        const state = self.state;
        for (state.slots[0..state.started]) |*slot| {
            slot.batch = null;
            slot.ready.post(state.threaded.io());
        }
        for (state.slots[0..state.started]) |*slot| slot.thread.join();
        state.threaded.deinit();
        self.gpa.destroy(state);
    }
    pub fn slicePreloaded(self: *WorkerPool, gpa: Allocator, files: []const PreloadedFile) !DirSliceResult {
        return self.slice(gpa, files, files);
    }
    fn slice(self: *WorkerPool, gpa: Allocator, inputs: anytype, loaded: ?[]const PreloadedFile) !DirSliceResult {
        const files = try gpa.alloc(DirSliceFile, inputs.len);
        errdefer gpa.free(files);
        var initialized: usize = 0;
        errdefer for (files[0..initialized]) |*file| {
            gpa.free(file.path);
            file.items.deinit(std.heap.smp_allocator);
        };
        for (files, inputs) |*file, input| {
            file.* = .{ .path = try gpa.dupe(u8, input.path), .byte_len = 0 };
            initialized += 1;
        }
        const io = self.state.threaded.io();
        const order = if (loaded) |sources| try schedule(gpa, sources) else null;
        defer if (order) |indices| gpa.free(indices);
        var batch = SliceBatch{ .io = io, .files = files, .loaded = loaded, .order = order };
        const slots = self.state.slots[0..@min(self.state.started, files.len -| 1)];
        for (slots) |*slot| {
            slot.batch = &batch;
            slot.ready.post(io);
        }
        const result = batch.run();
        for (slots) |*slot| slot.done.waitUncancelable(io);
        try result;
        for (slots) |*slot| if (slot.failure) |err| return err;
        var out = DirSliceResult{ .files = files, .total_items = 0, .total_bytes = 0 };
        for (files) |file| {
            out.total_items += file.items.items.len;
            out.total_bytes += file.byte_len;
        }
        return out;
    }
};
pub fn slicePreloadedParallel(gpa: Allocator, files: []const PreloadedFile, jobs: u32) !DirSliceResult {
    var pool = try WorkerPool.init(gpa, jobs);
    defer pool.deinit();
    return pool.slicePreloaded(gpa, files);
}
pub fn sliceDirectoryParallel(gpa: Allocator, root_dir: []const u8, jobs: u32) !DirSliceResult {
    const files = try discoverRsFiles(gpa, root_dir);
    defer freeDiscoveredFiles(gpa, files);
    var pool = try WorkerPool.init(gpa, jobs);
    defer pool.deinit();
    return pool.slice(gpa, files, null);
}
test "worker pool reuses workers and preserves input order" {
    const gpa = std.testing.allocator;
    var pool = try WorkerPool.init(gpa, 3);
    defer pool.deinit();
    var src = "fn example() {}".*;
    var paths = [_][1]u8{ .{'c'}, .{'b'}, .{'a'} };
    var inputs: [3]PreloadedFile = undefined;
    for (&inputs, &paths) |*f, *p| f.* = .{ .path = p, .src = &src };
    for (0..3) |_| {
        var result = try pool.slicePreloaded(gpa, &inputs);
        defer result.deinit(gpa);
        try std.testing.expectEqual(3, result.total_items);
        for (inputs, result.files) |input, file| try std.testing.expectEqualStrings(input.path, file.path);
    }
}

test "directory and preloaded batches agree in largest-first order" {
    const g = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "target");
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "target/ignored.rs", .data = "ignored" });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/z.rs", .data = "impl<T> Trait for Foo<T> where T: Copy {} unsafe extern \"C\" {}" });
    try tmp.dir.writeFile(io, .{ .sub_path = "b.rs", .data = "mod b;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "a.rs", .data = "mod a;" });
    const root = ".zig-cache/tmp/" ++ tmp.sub_path;
    const list = try discoverRsFiles(g, root);
    defer freeDiscoveredFiles(g, list);
    try std.testing.expectEqual(3, list.len);
    try std.testing.expectEqualStrings("a.rs", std.fs.path.basename(list[1].path));
    const loaded = try preloadFiles(g, list);
    defer freePreloadedFiles(g, loaded);
    var a = try slicePreloadedParallel(g, loaded, 1);
    defer a.deinit(g);
    var b = try sliceDirectoryParallel(g, root, 0);
    defer b.deinit(g);
    try std.testing.expectEqual(4, b.total_items);
    try std.testing.expectEqualStrings("Trait for Foo<T>", b.files[0].items.items[0].nameSlice(loaded[0].src));
    for (a.files, b.files) |x, y| {
        try std.testing.expectEqualStrings(x.path, y.path);
        try std.testing.expectEqual(x.file_hash, y.file_hash);
        try std.testing.expectEqualDeep(x.items.items, y.items.items);
    }
}

test "macro delimiters and occurrence-based changes" {
    const x =
        \\macro_rules! a { () => {} } macro_rules! b [ () => {} ]; macro_rules! c ( () => {} );
        \\a!(); m::b![1]; c! { 2 } fn f() -> ! { loop {} } fn f() {} mod gone;
    ;
    const y =
        \\macro_rules! a { () => {} } macro_rules! b [ () => {} ]; macro_rules! c ( () => {} );
        \\c! { 2 } a!(); m::b![1]; fn f() -> ! { panic!() } fn f(x:u8) {} static mut X:u8=0;
    ;
    const g = std.testing.allocator;
    var a = try sliceSource(g, x);
    defer a.deinit(g);
    var b = try sliceSource(g, y);
    defer b.deinit(g);
    const items = a.items.items;
    try std.testing.expectEqual(9, items.len);
    try std.testing.expectEqualStrings("[ () => {} ];", items[1].bodySlice(x));
    try std.testing.expectEqualStrings("b", items[4].nameSlice(x));
    try std.testing.expectEqualDeep(DiffStats{ .unchanged = 6, .sig_changed = 3, .body_only_changed = 1 }, diffSlicedFiles(x, items, y, b.items.items));
}
