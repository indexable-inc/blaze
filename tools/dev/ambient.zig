//! Production std lines and ambient calls. Resolve test modules after the parallel scan.
const std = @import("std");
const r = @import("run.zig");
const S = []const u8;
const A = std.mem.Allocator;
inline fn eq(a: S, b: S) bool {
    return std.mem.eql(u8, a, b);
}
const ends = std.mem.endsWith;
const Col = enum { standard, clock, env, random, exit, world, test_root };
const columns = [_]Col{ .standard, .clock, .env, .random, .exit, .world, .test_root };
const Counts = [columns.len]usize;
const zero: Counts = @splat(0);
const Site = struct {
    line: usize,
    col: Col,
    name: S,
    local_io: bool = false,
    fn hint(s: Site) S {
        return switch (s.col) {
            .standard => if (eq(s.name, "fs") or eq(s.name, "path") or eq(s.name, "{"))
                "use a bstd::fs::Dir handed in by the caller and bstd::path::Path"
            else if (eq(s.name, "time"))
                "take the clock from Io"
            else if (eq(s.name, "env"))
                "take an argument from main"
            else
                "use core or bstd and pass capabilities explicitly",
            .clock => "take the clock from Io",
            .env => "take an argument from main",
            .random => "pass the caller's bstd::Rng",
            .exit => "return the status to main",
            .world => "pass individual capabilities such as Dir or Clock",
            .test_root => "keep testing roots inside tests and pass the capability in",
        };
    }
};
const Call = struct { owner: S, name: S, col: Col };
fn bucket(name: S) usize {
    return (name.len *% 31 +% name[0]) % 256;
}
const calls = blk: {
    @setEvalBranchQuota(100000);
    var table: [256]?Call = @splat(null);
    var lines = r.lines(@embedFile("ambient-calls.txt"));
    while (lines.next()) |line| {
        var words = std.mem.tokenizeAny(u8, line, " \r");
        const col = std.meta.stringToEnum(Col, words.next().?).?;
        const owner = words.next().?;
        const name = words.next().?;
        if (words.next() != null) @compileError("extra field in ambient-calls.txt");
        var i = bucket(name);
        while (table[i]) |c| : (i = (i + 1) % table.len) {
            if (eq(c.owner, owner) and eq(c.name, name)) @compileError("duplicate ambient call");
        }
        table[i] = .{ .owner = owner, .name = name, .col = col };
    }
    break :blk table;
};
fn lookup(owner: S, name: S) ?Col {
    var i = bucket(name);
    while (calls[i]) |c| : (i = (i + 1) % calls.len) {
        if (eq(c.name, name) and (eq(c.owner, "*") or eq(c.owner, owner))) return c.col;
    }
    return null;
}
fn ident(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_' or c >= 128;
}
const Lexer = struct {
    text: S,
    i: usize = 0,
    line: usize = 1,
    fn next(l: *Lexer) S {
        const s = l.text;
        while (l.i < s.len) {
            const start = l.i;
            const c = s[start];
            l.i += 1;
            if (std.ascii.isWhitespace(c)) {
                l.line += @intFromBool(c == '\n');
                continue;
            }
            if (c == '/' and l.i < s.len) {
                if (s[l.i] == '/') {
                    l.i = std.mem.findScalarPos(u8, s, l.i, '\n') orelse s.len;
                    continue;
                }
                if (s[l.i] == '*') {
                    l.i += 1;
                    var depth: usize = 1;
                    while (l.i < s.len and depth != 0) {
                        if (r.starts(s[l.i..], "/*")) {
                            depth += 1;
                            l.i += 2;
                        } else if (r.starts(s[l.i..], "*/")) {
                            depth -= 1;
                            l.i += 2;
                        } else {
                            l.line += @intFromBool(s[l.i] == '\n');
                            l.i += 1;
                        }
                    }
                    continue;
                }
            }
            var raw = false;
            var hashes: usize = 0;
            if (c == 'r' or ((c == 'b' or c == 'c') and r.starts(s[l.i..], "r"))) {
                const from = l.i + @as(usize, @intFromBool(c != 'r'));
                var j = from;
                while (j < s.len and s[j] == '#') j += 1;
                if (j < s.len and s[j] == '"') {
                    raw = true;
                    hashes = j - from;
                    l.i = j + 1;
                } else if (c == 'r' and j == from + 1 and j < s.len and ident(s[j])) {
                    l.i = j;
                    while (l.i < s.len and ident(s[l.i])) l.i += 1;
                    return s[j..l.i];
                }
            }
            if (c == '\'' and l.i < s.len and ident(s[l.i])) {
                while (l.i < s.len and ident(s[l.i])) l.i += 1;
                if (l.i == s.len or s[l.i] != '\'') return s[start..l.i];
            }
            if (raw or c == '"' or c == '\'') {
                const quote = if (raw) @as(u8, '"') else c;
                while (l.i < s.len) {
                    const b = s[l.i];
                    l.i += 1;
                    l.line += @intFromBool(b == '\n');
                    if (!raw and b == '\\' and l.i < s.len) {
                        l.line += @intFromBool(s[l.i] == '\n');
                        l.i += 1;
                    } else if (b == quote) {
                        var n: usize = 0;
                        while (n < hashes and l.i < s.len and s[l.i] == '#') : (n += 1) l.i += 1;
                        if (n == hashes) break;
                    }
                }
            } else if (ident(c)) {
                while (l.i < s.len and ident(s[l.i])) l.i += 1;
            } else if (c == ':' and l.i < s.len and s[l.i] == ':') l.i += 1;
            return s[start..l.i];
        }
        return "";
    }
};
const Module = struct { name: S, named: ?S, testing: bool };
const File = struct {
    path: S,
    sites: std.ArrayList(Site) = .empty,
    mods: std.ArrayList(Module) = .empty,
    testing: bool = false,
    fn add(f: *File, a: A, line: usize, col: Col, name: S) !void {
        try f.sites.append(a, .{ .line = line, .col = col, .name = name });
    }
};
fn testAttr(v: []const S) bool {
    if (v.len == 0) return false;
    if (eq(v[0], "cfg")) {
        if (v.len < 4 or !eq(v[1], "(")) return false;
        if (eq(v[2], "test")) return eq(v[3], ")") or eq(v[3], ",");
        if (!eq(v[2], "all")) return false;
        var depth: usize = 0;
        for (v[3..]) |w| {
            if (eq(w, "(")) depth += 1;
            if (eq(w, ")")) depth -|= 1;
            if (depth == 1 and eq(w, "test")) return true;
        }
        return false;
    }
    var i: usize = 0;
    while (i + 2 < v.len and eq(v[i + 1], "::")) i += 2;
    return eq(v[i], "test");
}
const TypePath = struct {
    active: bool = false,
    borrowed: bool = false,
    qualified: bool = false,
    bstd: bool = false,
    fn step(p: *TypePath, w: S, after: S) void {
        if (eq(w, ":")) {
            p.* = .{ .active = true };
            return;
        }
        if (!p.active) return;
        if (eq(w, "&")) {
            p.borrowed = true;
        } else if (eq(w, "::")) {
            p.qualified = true;
        } else if (eq(after, "::")) {
            p.bstd = p.bstd or eq(w, "bstd");
        } else if (!eq(w, "mut") and w[0] != '\'') p.active = false;
    }
};

pub fn scan(a: A, path: S, text: S) !File {
    var f = File{ .path = path, .testing = ends(u8, path, "/test.rs") or ends(u8, path, "/tests.rs") };
    const entry = r.has(path, "/examples/") or r.has(path, "/src/bin/") or ends(u8, path, "/src/main.rs");
    var lex = Lexer{ .text = text };
    var prev: S = "";
    var before: S = "";
    var line_std: usize = 0;
    var segment: ?usize = null;
    var depth: usize = 0;
    var skip: ?usize = null;
    var body = false;
    var main_depth: ?usize = null;
    var main_body = false;
    var in_use = false;
    var prefix: ?usize = null;
    var named: ?S = null;
    var local_io = false;
    var ty = TypePath{};
    var words: std.ArrayList(S) = .empty;
    var w = lex.next();
    while (w.len != 0) {
        const line = lex.line;
        var after = lex.next();
        if (eq(w, "#") and (eq(after, "[") or eq(after, "!"))) {
            const inner = eq(after, "!");
            if (inner) after = lex.next();
            if (eq(after, "[")) {
                words.items.len = 0;
                var brackets: usize = 1;
                while (brackets != 0) {
                    const token = lex.next();
                    // A parser's test input may stop here. The rest of the file is then this attribute.
                    if (token.len == 0) break;
                    if (eq(token, "[")) brackets += 1;
                    if (eq(token, "]")) brackets -= 1;
                    if (brackets != 0) try words.append(a, token);
                }
                const v = words.items;
                if (testAttr(v)) {
                    if (inner and depth == 0) f.testing = true else if (skip == null) {
                        skip = depth;
                        body = false;
                    }
                }
                if (v.len == 3 and eq(v[0], "path") and eq(v[1], "=") and v[2].len >= 2 and v[2][0] == '"') named = v[2][1 .. v[2].len - 1];
                w = lex.next();
                continue;
            }
        }
        if (segment) |i| {
            f.sites.items[i].name = after;
            segment = null;
        }
        if (eq(prev, "mod") and eq(after, ";")) try f.mods.append(a, .{ .name = w, .named = named, .testing = skip != null });
        if (eq(w, ";") or eq(w, "{")) named = null;
        if (skip == null and !f.testing) {
            if (eq(w, "use") and !eq(after, "<")) in_use = true;
            if (in_use and eq(w, "{") and eq(prev, "::") and prefix == null and !eq(before, "use")) prefix = depth;
            if (eq(w, ";")) in_use = false;
            if (eq(w, "std") and line != line_std and prefix == null and !eq(prev, ".") and
                (eq(after, "::") or eq(prev, "use") or eq(prev, "crate") or (in_use and (eq(prev, ",") or eq(prev, "{")))) and
                !(eq(prev, "::") and before.len != 0 and ident(before[0]) and !eq(before, "use") and !eq(before, "return")))
            {
                if (eq(after, "::")) segment = f.sites.items.len;
                try f.add(a, line, .standard, "");
                line_std = line;
            }
            if (eq(w, "main") and eq(prev, "fn")) main_depth = depth;
            if (eq(w, "Io")) {
                if (eq(prev, "struct") or eq(prev, "trait") or eq(prev, "enum") or eq(prev, "type")) local_io = true;
                if (ty.active and (eq(after, ",") or eq(after, ")") or eq(after, "}"))) {
                    const param = main_depth != null and !main_body;
                    if (param or (ty.borrowed and (!ty.qualified or ty.bstd) and !r.starts(path, "crates/blaze-std/"))) {
                        try f.sites.append(a, .{ .line = line, .col = .world, .name = "Io", .local_io = !param and !ty.bstd });
                    }
                }
            }
            ty.step(w, after);
            if (eq(after, "(") and ident(w[0]) and !eq(prev, ".") and !eq(prev, "fn")) {
                const owner = if (eq(prev, "::")) before else "";
                if (eq(owner, "Os") and eq(w, "process")) {
                    if (!(entry and main_depth == 0 and main_body)) try f.add(a, line, .world, w);
                } else if (lookup(owner, w)) |col| try f.add(a, line, col, w);
            }
        }
        if (eq(w, "{") or eq(w, "(") or eq(w, "[")) {
            if (eq(w, "{")) {
                if (skip == depth and !eq(prev, "::")) body = true;
                if (main_depth == depth) main_body = true;
            }
            depth += 1;
        } else if (eq(w, "}") or eq(w, ")") or eq(w, "]")) {
            depth -|= 1;
            if (prefix == depth) prefix = null;
        }
        // A cfg on a field or arm must not hide the following production items.
        if (skip) |at| {
            if (depth < at or (at == depth and (eq(w, ";") or (body and eq(w, "}")) or (at > 0 and eq(w, ","))))) skip = null;
        }
        if (main_depth == depth and (eq(w, ";") or (main_body and eq(w, "}")))) {
            main_body = false;
            main_depth = null;
        }
        before = prev;
        prev = w;
        w = after;
    }
    if (f.testing) f.sites.items.len = 0;
    if (local_io) {
        var n: usize = 0;
        for (f.sites.items) |site| if (!site.local_io) {
            f.sites.items[n] = site;
            n += 1;
        };
        f.sites.items.len = n;
    }
    return f;
}

const Index = std.StringHashMapUnmanaged(usize);
const Team = struct {
    files: []File,
    io: std.Io,
    root: S,
    next: std.atomic.Value(usize) = .init(0),
};
const Worker = struct {
    arena: std.heap.ArenaAllocator = std.heap.ArenaAllocator.init(std.heap.page_allocator),
    failure: ?anyerror = null,
    path: S = "",
    fn work(self: *Worker, team: *Team) void {
        const a = self.arena.allocator();
        while (true) {
            const i = team.next.fetchAdd(1, .monotonic);
            if (i >= team.files.len) return;
            const f = &team.files[i];
            self.path = f.path;
            f.* = read(a, team, f.path) catch |err| {
                self.failure = err;
                return;
            };
        }
    }
    fn read(a: A, team: *Team, path: S) !File {
        const full = try std.fs.path.join(a, &.{ team.root, path });
        const text = std.Io.Dir.cwd().readFileAlloc(team.io, full, a, .unlimited) catch |err| {
            // A tracked file may have been deleted locally.
            if (err == error.FileNotFound) return .{ .path = path };
            return err;
        };
        return scan(a, path, text);
    }
};
fn parallel(d: *r.Dev, files: []File, workers: []Worker) !void {
    var team = Team{ .files = files, .root = d.root, .io = d.io };
    const threads = try d.a.alloc(std.Thread, workers.len - 1);
    {
        var started: usize = 0;
        defer for (threads[0..started]) |t| t.join();
        for (threads, workers[1..]) |*t, *worker| {
            t.* = try std.Thread.spawn(.{}, Worker.work, .{ worker, &team });
            started += 1;
        }
        workers[0].work(&team);
    }
    for (workers) |worker| if (worker.failure) |err| {
        try d.note("rules: {s}: {t}\n", .{ worker.path, err });
        return err;
    };
}

fn markTests(a: A, files: []File) !void {
    var index: Index = .empty;
    for (files, 0..) |f, i| try index.put(a, f.path, i);
    var queue: std.ArrayList(usize) = .empty;
    for (files, 0..) |f, i| {
        if (f.testing) try queue.append(a, i) else for (f.mods.items) |m| if (m.testing) {
            try queue.append(a, i);
            break;
        };
    }
    while (queue.pop()) |i| {
        const f = files[i];
        const dir = std.fs.path.dirnamePosix(f.path).?;
        const file = std.fs.path.basenamePosix(f.path);
        const root = eq(file, "lib.rs") or eq(file, "main.rs") or eq(file, "mod.rs") or eq(file, "build.rs") or ends(u8, dir, "/bin");
        for (f.mods.items) |m| {
            if (!f.testing and !m.testing) continue;
            const path = if (m.named) |name| try std.fs.path.resolveAllocPosix(a, &.{ dir, name }) else blk: {
                const base = if (root) dir else f.path[0 .. f.path.len - 3];
                const stem = try std.fmt.allocPrint(a, "{s}/{s}", .{ base, m.name });
                const flat = try std.fmt.allocPrint(a, "{s}.rs", .{stem});
                break :blk if (index.contains(flat)) flat else try std.fmt.allocPrint(a, "{s}/mod.rs", .{stem});
            };
            const child = index.get(path) orelse continue;
            if (!files[child].testing) {
                files[child].testing = true;
                try queue.append(a, child);
            }
        }
    }
}

const Row = struct {
    held: Counts = zero,
    now: Counts = zero,
    legacy: [3]usize = @splat(0),
    notes: [2]S = .{ "", "" },
    listed: [2]bool = @splat(false),
    fn over(row: *const Row, col: Col) bool {
        const k = @backingInt(col);
        return row.now[k] > row.held[k];
    }
};
const Rows = std.StringHashMapUnmanaged(Row);
fn getRow(a: A, rows: *Rows, name: S) !*Row {
    const e = try rows.getOrPut(a, name);
    if (!e.found_existing) e.value_ptr.* = .{};
    return e.value_ptr;
}
const names = [_]S{ "tools/ratchets/std-alloc.txt", "tools/ratchets/ambient-reach.txt" };
const pending = "# Pending initial dev rules adoption.\n";
const List = struct {
    header: S,
    which: usize,
    fn parse(a: A, rows: *Rows, which: usize, text: S) !List {
        const start = std.mem.find(u8, text, "# crate\t") orelse return error.MissingAmbientHeader;
        const end = std.mem.findScalarPos(u8, text, start, '\n') orelse return error.MissingAmbientHeader;
        const expected = if (which == 0) "# crate\tstd\tis_std\talloc\tvec_box" else "# crate\tclock\tenv\trandom\texit\tworld\ttest_root";
        if (!eq(std.mem.trim(u8, text[start..end], "\r"), expected)) return error.UnknownAmbientColumns;
        var notes: std.ArrayList(u8) = .empty;
        var lines = r.lines(text[end + 1 ..]);
        while (lines.next()) |raw| {
            const line = std.mem.trim(u8, raw, "\r");
            if (line.len == 0) continue;
            if (line[0] == '#') {
                try notes.print(a, "{s}\n", .{line});
                continue;
            }
            var parts = std.mem.splitScalar(u8, line, '\t');
            const name = parts.next().?;
            if (name.len == 0) return error.EmptyAmbientCrate;
            const row = try getRow(a, rows, name);
            if (row.listed[which]) return error.DuplicateAmbientCrate;
            row.listed[which] = true;
            row.notes[which] = notes.items;
            notes = .empty;
            const values: []usize = if (which == 0) row.held[0..1] else row.held[1..];
            for (values) |*n| n.* = try std.fmt.parseInt(usize, parts.next() orelse return error.ShortAmbientRow, 10);
            if (which == 0) for (&row.legacy) |*n| {
                n.* = try std.fmt.parseInt(usize, parts.next() orelse return error.ShortAmbientRow, 10);
            };
            if (parts.next() != null) return error.LongAmbientRow;
        }
        if (notes.items.len != 0) return error.UnattachedAmbientComment;
        return .{ .header = text[0 .. end + 1], .which = which };
    }
    fn render(list: List, a: A, rows: Rows, keys: []const S, adopt: bool) !S {
        var out: std.ArrayList(u8) = .empty;
        const i = list.which;
        const header = if (adopt and r.starts(list.header, pending)) list.header[pending.len..] else list.header;
        try out.appendSlice(a, header);
        for (keys) |key| {
            const row = rows.getPtr(key).?;
            var values = row.now;
            if (!adopt) for (&values, row.held) |*value, limit| {
                value.* = @min(value.*, limit);
            };
            const selected: []const usize = if (i == 0) values[0..1] else values[1..];
            var any = false;
            for (selected) |n| any = any or n != 0;
            if (i == 0) for (row.legacy) |n| {
                any = any or n != 0;
            };
            if (!any) continue;
            try out.print(a, "{s}{s}", .{ row.notes[i], key });
            for (selected) |n| try out.print(a, "\t{d}", .{n});
            if (i == 0) for (row.legacy) |n| {
                try out.print(a, "\t{d}", .{n});
            };
            try out.append(a, '\n');
        }
        return out.items;
    }
};

fn crateName(manifests: Index, path: S) !S {
    var dir = std.fs.path.dirnamePosix(path);
    while (dir) |p| : (dir = std.fs.path.dirnamePosix(p)) {
        if (manifests.contains(p)) return p["crates/".len..];
    }
    return error.MissingCrateManifest;
}
fn tally(row: *Row, f: File) void {
    for (f.sites.items) |s| row.now[@backingInt(s.col)] += 1;
}
pub fn check(d: *r.Dev, listed: S, write: bool, adopt: bool) !bool {
    var rows: Rows = .empty;
    var lists: [2]List = undefined;
    var paths: [2]S = undefined;
    for (names, 0..) |name, i| {
        paths[i] = try d.path(&.{ d.root, name });
        lists[i] = try List.parse(d.a, &rows, i, try d.read(paths[i]));
    }
    if (adopt and (!write or !r.starts(lists[1].header, pending))) return error.AmbientColumnsAlreadyAdopted;
    var files: std.ArrayList(File) = .empty;
    var manifests: Index = .empty;
    // Catch a new crate before its first git add, without widening the script check.
    const fresh = try d.text(.{ .argv = &.{ "git", "ls-files", "-z", "--others", "--exclude-standard", "--", "crates/" }, .cwd = d.root });
    for ([_]S{ listed, fresh }) |paths_text| {
        var it = std.mem.splitScalar(u8, paths_text, 0);
        while (it.next()) |path| {
            if (!r.starts(path, "crates/") or r.has(path, "/target/") or r.has(path, "/tests/") or r.has(path, "/benches/")) continue;
            if (ends(u8, path, "/Cargo.toml")) try manifests.put(d.a, std.fs.path.dirnamePosix(path).?, 0);
            if (ends(u8, path, ".rs")) try files.append(d.a, .{ .path = path });
        }
    }
    if (files.items.len == 0) return error.NoRustSources;
    var workers: [8]Worker = @splat(.{});
    defer for (&workers) |*worker| worker.arena.deinit();
    try parallel(d, files.items, &workers);
    try markTests(d.a, files.items);
    for (files.items) |f| {
        if (f.testing or f.sites.items.len == 0) continue;
        const crate = try crateName(manifests, f.path);
        tally(try getRow(d.a, &rows, crate), f);
    }
    var keys: std.ArrayList(S) = .empty;
    var iter = rows.keyIterator();
    while (iter.next()) |key| try keys.append(d.a, key.*);
    const sorted = r.sorted(keys.items);
    var ok = true;
    var lower = false;
    for (sorted) |key| {
        const row = rows.getPtr(key).?;
        for (columns, 0..) |col, i| {
            if (row.over(col) and (!adopt or eq(key, "blaze-rows"))) {
                ok = false;
                try d.note("rules: {s} {s} {d} exceeds {d} in {s}\n", .{ key, if (i == 0) "std" else @tagName(col), row.now[i], row.held[i], names[@intFromBool(i != 0)] });
            }
            if (row.now[i] < row.held[i]) lower = true;
        }
    }
    if (!ok) {
        for (files.items) |f| {
            if (f.testing or f.sites.items.len == 0) continue;
            const row = rows.getPtr(try crateName(manifests, f.path)).?;
            for (f.sites.items) |s| if (row.over(s.col)) {
                try d.note("{s}:{d}: {s}{s} — {s}\n", .{ f.path, s.line, if (s.col == .standard) "std::" else "", s.name, s.hint() });
            };
        }
        if (adopt) return false;
    }
    if (write) {
        for (lists, paths) |list, path| try d.write(path, try list.render(d.a, rows, sorted, adopt));
    } else if (lower) try d.note("rules: lower ambient limits with dev rules --write\n", .{});
    return ok;
}

test "production Rust sites" {
    try @import("ambient_cases.zig").cases(@This());
}
test "a missing row refuses each new reach and write never grants one" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var rows: Rows = .empty;
    const header = "# crate\tclock\tenv\trandom\texit\tworld\ttest_root\n";
    const list = try List.parse(a, &rows, 1, pending ++ header);
    const row = try getRow(a, &rows, "fresh");
    tally(row, try scan(a, "crates/fresh/src/lib.rs", "use std::path::Path;\nstd::env::var_os(\"HOME\");"));
    try t.expect(row.over(.standard) and row.over(.env));
    try t.expectEqualStrings(pending ++ header, try list.render(a, rows, &.{"fresh"}, false));
    try t.expectEqualStrings(header ++ "fresh\t0\t1\t0\t0\t0\t0\n", try list.render(a, rows, &.{"fresh"}, true));
    row.now = zero;
    try t.expect(!row.over(.env));
    try t.expectError(error.ShortAmbientRow, List.parse(a, &rows, 1, header ++ "bad\t0\n"));
    const item = "x\t0\t1\t0\t0\t0\t0\n";
    try t.expectError(error.DuplicateAmbientCrate, List.parse(a, &rows, 1, header ++ item ++ item));
}
test "write lowers std, keeps reasons and leaves Rust columns alone" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var rows: Rows = .empty;
    const h = "# crate\tstd\tis_std\talloc\tvec_box\n# program entry\n";
    const list = try List.parse(a, &rows, 0, h ++ "edge\t3\t1\t4\t5\n");
    rows.getPtr("edge").?.now[0] = 1;
    try std.testing.expectEqualStrings(h ++ "edge\t1\t1\t4\t5\n", try list.render(a, rows, &.{"edge"}, false));
}
test "test modules propagate through path overrides and ordinary children" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var files = [_]File{
        try scan(a, "crates/x/src/lib.rs", "#[cfg(test)] #[path=\"spec.rs\"] mod suite; mod prod;"),
        try scan(a, "crates/x/src/spec.rs", "mod inner;"),
        try scan(a, "crates/x/src/spec/inner.rs", "use std::fs;"),
        try scan(a, "crates/x/src/prod.rs", "use std::fs;"),
    };
    try markTests(a, &files);
    try std.testing.expect(files[1].testing and files[2].testing and !files[3].testing);
}

test "each std diagnostic points at the replacement for the first segment" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const file = try scan(arena.allocator(), "crates/demo/src/lib.rs",
        \\use std::fs;
        \\use std /* comment */ :: path::Path;
        \\std::env::args();
        \\use std::time;
    );
    const hints = [_]S{ "bstd::fs::Dir", "bstd::path::Path", "argument from main", "argument from main", "clock from Io" };
    try std.testing.expectEqual(hints.len, file.sites.items.len);
    for (file.sites.items, hints) |site, hint| try std.testing.expect(r.has(site.hint(), hint));
}

test "whole test files, conditional tests and a neighboring production item" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const path = "crates/demo/src/lib.rs";
    try std.testing.expect((try scan(a, path, "#![cfg(test)] use std::env;")).testing);
    const f = try scan(a, path,
        \\#[cfg(all(unix, test))] pub fn probe() { std::env::args(); }
        \\#[tokio::test] async fn check() { std::fs::read(p); } use std::path;
    );
    try std.testing.expectEqual(1, f.sites.items.len);
    try std.testing.expectEqualStrings("path", f.sites.items[0].name);
}
