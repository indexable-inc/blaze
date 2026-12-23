//! Read each page once. Keep its header slices in the command arena until publication.
const std = @import("std");
const r = @import("run.zig");
const S = []const u8;
const eql = r.eql;
const ratchet = "tools/ratchets/plan-frontmatter.txt";
const Status = enum { current, plan, record, superseded };

const Doc = struct {
    path: S,
    status: Status,
    summary: S,
    date: S,
    phase: S,

    fn less(_: void, x: Doc, y: Doc) bool {
        if (x.status != y.status) return @backingInt(x.status) < @backingInt(y.status);
        if (x.status != .current) {
            if (eql(x.date, y.date)) return std.mem.lessThan(u8, y.path, x.path);
            return std.mem.lessThan(u8, y.date, x.date);
        }
        // Directory order, with files before child directories in each.
        var a = std.mem.splitScalar(u8, x.path, '/');
        var b = std.mem.splitScalar(u8, y.path, '/');
        while (a.next()) |part| {
            const other = b.next() orelse return false;
            if ((a.index == null) != (b.index == null)) return a.index == null;
            if (!eql(part, other)) return std.mem.lessThan(u8, part, other);
        }
        return false;
    }
};

fn trim(s: S) S {
    return std.mem.trim(u8, s, " \t\r");
}

fn scalar(a: std.mem.Allocator, raw: S) !S {
    if (raw.len == 0) return error.EmptyField;
    if (raw[0] != '"') {
        if (std.mem.findScalar(u8, "`[]{}*&!|>'%@#,", raw[0]) != null or r.has(raw, ": ") or r.has(raw, " #") or raw[raw.len - 1] == ':' or ((raw.len == 1 or raw[1] == ' ') and (raw[0] == '-' or raw[0] == '?'))) return error.NeedsDoubleQuotes;
        return raw;
    }
    if (raw.len < 2 or raw[raw.len - 1] != '"') return error.UnclosedQuote;
    const value = raw[1 .. raw.len - 1];
    if (trim(value).len == 0) return error.EmptyField;
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(a);
    var escape = false;
    for (value) |c| {
        if (escape) {
            if (c != '"' and c != '\\') return error.InvalidEscape;
            escape = false;
        } else if (c == '\\') {
            escape = true;
            continue;
        } else if (c == '"') return error.UnescapedQuote;
        try out.append(a, c);
    }
    if (escape) return error.InvalidEscape;
    return try out.toOwnedSlice(a);
}

fn today(body: S) bool {
    var rows = r.lines(body);
    var n: usize = 0;
    var fence: S = "";
    while (rows.next()) |line| {
        const s = trim(line);
        if (fence.len != 0) {
            if (r.starts(s, fence)) fence = "";
            continue;
        }
        if (r.starts(s, "```") or r.starts(s, "~~~")) {
            fence = s[0..3];
            continue;
        }
        if (std.mem.cutPrefix(u8, s, "## ")) |title| {
            const name = std.mem.trimEnd(u8, title, " #");
            if (std.ascii.eqlIgnoreCase(name, "today") or std.ascii.eqlIgnoreCase(name, "where it stands")) return true;
            n += 1;
            if (n == 2) return false;
        }
    }
    return false;
}

fn clean(s: S) S {
    return std.mem.trimEnd(u8, trim(s), "/");
}

fn active(switches: S, old: S, new: S) bool {
    var rows = r.lines(switches);
    while (rows.next()) |line| {
        if (r.starts(line, "#")) continue;
        var cols = std.mem.splitScalar(u8, line, '\t');
        if (eql(clean(cols.next() orelse continue), old) and eql(clean(cols.next() orelse continue), new)) return true;
    }
    return false;
}

fn validPath(s: S, built: bool) bool {
    const cut = std.mem.findScalar(u8, s, '/') orelse return false;
    for (s[cut + 1 ..]) |c| if (!std.ascii.isAlphanumeric(c) and std.mem.findScalar(u8, "_./@+-", c) == null) return false;
    if (r.has(s, "/../") or std.mem.endsWith(u8, s, "/..")) return false;
    for ([_]S{ "compiler", "packages", "tools", "library", ".agents" }) |root| if (eql(root, s[0..cut])) return true;
    if (built) for ([_]S{ "harness", "docs", "site", "vendor", ".github", "licenses" }) |root| if (eql(root, s[0..cut])) return true;
    return false;
}

fn linksSource(doc: S, body: S, path: S) bool {
    candidates: for (body, 0..) |c, i| {
        if (c != ']') continue;
        var target = std.mem.cutPrefix(u8, body[i..], "](") orelse continue;
        for (doc) |ch| {
            if (ch == '/') target = std.mem.cutPrefix(u8, target, "../") orelse continue :candidates;
        }
        const tail = std.mem.cutPrefix(u8, target, path) orelse continue;
        if (r.starts(tail, ")") or r.starts(tail, "#") or r.starts(tail, "/")) return true;
    }
    return false;
}

test "a plan can link to its source or a file under it" {
    const doc = "docs/plan/a.md";
    const link = "[reader](../../packages/read/lib.rs#input)";
    try std.testing.expect(linksSource(doc, link, "packages/read"));
    try std.testing.expect(linksSource(doc, link, "packages/read/lib.rs"));
    try std.testing.expect(!linksSource(doc, link, "packages/rea"));
    try std.testing.expect(!linksSource("docs/a.md", link, "packages/read"));
}

const Scan = struct {
    d: *r.Dev,
    switches: S,
    check: bool,

    fn list(self: Scan, doc: S, key: S, raw: S, body: S) !usize {
        if (raw.len < 2 or raw[0] != '[' or raw[raw.len - 1] != ']') return error.ExpectedList;
        const items = trim(raw[1 .. raw.len - 1]);
        if (items.len == 0) return 0;
        var entries = std.mem.splitScalar(u8, items, ',');
        var seen: std.StringHashMapUnmanaged(void) = .empty;
        while (entries.next()) |item| {
            const path = clean(item);
            if ((try seen.getOrPut(self.d.a, path)).found_existing) return error.RepeatedEntry;
            if (eql(key, "switches")) {
                const at = std.mem.find(u8, path, "->") orelse return error.ExpectedSwitch;
                const old = clean(path[0..at]);
                const new = clean(path[at + 2 ..]);
                if (old.len == 0 or new.len == 0 or r.has(new, "->")) return error.ExpectedSwitch;
                if (self.check and !active(self.switches, old, new)) return error.InactiveSwitch;
            } else {
                const built = eql(key, "built");
                if (!validPath(path, built)) return error.InvalidPath;
                if (!self.check) continue;
                if ((try self.d.exists(try self.d.path(&.{ self.d.root, path }))) != built) {
                    try self.d.note("{s} lists {s}\n", .{ key, path });
                    return error.WrongPathStatus;
                }
                if (!r.has(body, try self.d.fmt("`{s}", .{path})) and !(built and linksSource(doc, body, path))) return error.UnmentionedPath;
            }
        }
        return seen.count();
    }

    fn parse(self: Scan, path: S, text: S) !Doc {
        const rest = std.mem.cutPrefix(u8, text, "---\n") orelse return error.MissingFrontMatter;
        const end = std.mem.find(u8, rest, "\n---\n") orelse return error.UnclosedFrontMatter;
        const body = rest[end + 5 ..];
        var fields: std.StringHashMapUnmanaged(S) = .empty;
        var lines = r.lines(rest[0..end]);
        var built: usize = 0;
        var plan_only = false;
        while (lines.next()) |line| {
            const at = std.mem.find(u8, line, ": ") orelse return error.ExpectedKeyValue;
            const key = line[0..at];
            const value = trim(line[at + 2 ..]);
            if (fields.contains(key)) return error.RepeatedKey;
            const is_list = eql(key, "built") or eql(key, "unbuilt") or eql(key, "switches");
            if (is_list or eql(key, "phase")) plan_only = true else if (!eql(key, "status") and !eql(key, "date") and !eql(key, "summary") and !eql(key, "superseded_by")) return error.UnknownKey;
            if (is_list) {
                const count = try self.list(path, key, value, body);
                if (eql(key, "built")) built = count;
            }
            try fields.put(self.d.a, key, if (is_list) value else try scalar(self.d.a, value));
        }
        const status = std.meta.stringToEnum(Status, fields.get("status") orelse return error.MissingStatus) orelse return error.InvalidStatus;
        const date = fields.get("date") orelse "";
        if (status != .current and date.len == 0) return error.MissingDate;
        if (date.len != 0) {
            if (date.len != 10) return error.InvalidDate;
            for (date, 0..) |c, i| if (if (i == 4 or i == 7) c != '-' else !std.ascii.isDigit(c)) return error.InvalidDate;
        }
        if ((status == .superseded) != fields.contains("superseded_by")) return error.InvalidSupersession;
        if (plan_only and status != .plan) return error.PlanFieldsRequirePlan;
        const phase = fields.get("phase") orelse "";
        if (eql(phase, "partial") or eql(phase, "unwired")) {
            if (built == 0) return error.MissingBuiltPaths;
            if (self.check and !today(body)) return error.MissingTodayHeading;
        } else if (eql(phase, "unstarted")) {
            if (built != 0) return error.UnstartedWithBuiltPaths;
        } else if (phase.len != 0) return error.InvalidPhase;
        return .{ .path = path, .status = status, .summary = fields.get("summary") orelse return error.MissingSummary, .date = date, .phase = phase };
    }
};

fn render(a: std.mem.Allocator, docs: []Doc) !S {
    std.mem.sort(Doc, docs, {}, Doc.less);
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    try w.writeAll(
        \\# Documents
        \\
    );
    for ([_]Status{ .current, .plan, .record }) |status| {
        try w.writeAll(switch (status) {
            .current => "\n## Current\n\nHow blaze is now.\n\n",
            .plan => "\n## Plans\n\nDesigns not (fully) built, newest first.\n\n",
            .record => "\n## Records\n\nResearch, reports and measurements, true on their date and not brought up to date. Newest first.\n\n",
            .superseded => return error.UnindexedStatus,
        });
        for (docs) |doc| {
            if (doc.status != status) continue;
            const name = doc.path["docs/".len..];
            try w.print("- [{s}]({s})", .{ name, name });
            if (doc.phase.len != 0) try w.print(" [{s}]", .{doc.phase});
            if (status != .current) try w.print(" ({s})", .{doc.date});
            try w.print(": {s}\n", .{doc.summary});
        }
    }
    return out.written();
}

fn publish(d: *r.Dev, path: S, data: S) !void {
    var file = try std.Io.Dir.cwd().createFileAtomic(d.io, path, .{ .replace = true });
    defer file.deinit(d.io);
    try file.file.writeStreamingAll(d.io, data);
    try file.replace(d.io);
}

pub fn run(d: *r.Dev, write: bool) !r.Exit {
    return if (try scanAll(d, if (write) .write else .check) == null) .fail else .ok;
}

/// Made when asked for. A stored copy goes stale and conflicts in every merge.
pub fn list(d: *r.Dev) !S {
    return try scanAll(d, .list) orelse unreachable;
}

/// Null if a page has a problem. `list` leaves such a page out.
fn scanAll(d: *r.Dev, mode: enum { check, write, list }) !?S {
    const write = mode == .write;
    // Serialize the whole scan so a late writer cannot restore a retired exception.
    const guard: ?std.Io.File = if (write) blk: {
        const state = try d.makeDir(try d.path(&.{ d.root, ".blaze" }));
        break :blk try std.Io.Dir.cwd().createFile(d.io, try d.path(&.{ state, "docs.lock" }), .{ .truncate = false, .lock = .exclusive });
    } else null;
    defer if (guard) |file| file.close(d.io);
    var dir = try std.Io.Dir.cwd().openDir(d.io, try d.path(&.{ d.root, "docs" }), .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(d.io);
    var files: std.ArrayList(S) = .empty;
    var walk = try dir.walkSelectively(d.a);
    defer walk.deinit();
    while (try walk.next(d.io)) |entry| {
        if (eql(entry.path, "README.md")) continue;
        if (entry.kind == .directory) {
            try walk.enter(d.io, entry);
        } else if (std.mem.endsWith(u8, entry.path, ".md")) {
            if (entry.kind != .file) return error.ExpectedRegularDoc;
            const path = try d.a.dupe(u8, entry.path);
            std.mem.replaceScalar(u8, path, std.fs.path.sep, '/');
            try files.append(d.a, try d.fmt("docs/{s}", .{path}));
        }
    }
    if (files.items.len == 0) return error.NoDocuments;
    const scan: Scan = .{ .d = d, .check = mode == .check, .switches = if (write) "" else try d.read(try d.path(&.{ d.root, "tools/switches.txt" })) };
    const list_path = try d.path(&.{ d.root, ratchet });
    const old = try d.read(list_path);
    var listed: std.StringHashMapUnmanaged(void) = .empty;
    var kept: std.Io.Writer.Allocating = .init(d.a);
    var lines = r.lines(old);
    while (lines.next()) |line| {
        if (r.starts(line, "#")) try kept.writer.print("{s}\n", .{line}) else if (trim(line).len > 0) try listed.put(d.a, trim(line), {});
    }
    var docs: std.ArrayList(Doc) = .empty;
    var problems: usize = 0;
    for (r.sorted(files.items)) |path| {
        const raw = try d.read(try d.path(&.{ d.root, path }));
        const text = if (r.has(raw, "\r\n")) try std.mem.replaceOwned(u8, d.a, raw, "\r\n", "\n") else raw;
        const doc = scan.parse(path, text) catch |err| {
            if (err == error.OutOfMemory) return err;
            if (mode == .list) continue;
            try d.note("{s}: {t}\n", .{ path, err });
            problems += 1;
            continue;
        };
        if (doc.status == .plan and doc.phase.len == 0) {
            if (listed.contains(path)) try kept.writer.print("{s}\n", .{path}) else if (mode == .check) {
                try d.note("{s}: a plan doc must declare `phase: unstarted | partial | unwired`\n", .{path});
                problems += 1;
            }
        }
        try docs.append(d.a, doc);
    }
    if (problems != 0) {
        try d.note("docs: {d} problems\n", .{problems});
        return null;
    }
    const data = try render(d.a, docs.items);
    switch (mode) {
        .list => {},
        .write => if (!eql(old, kept.written())) try publish(d, list_path, kept.written()),
        .check => {
            if (!eql(old, kept.written())) {
                try d.note(ratchet ++ " is stale: run `dev docs write` and commit it\n", .{});
                return null;
            }
            try d.say("docs: {d} docs hold\n", .{docs.items.len});
        },
    }
    return data;
}

test "front matter checks scalar quoting and early plan headings" {
    const t = std.testing;
    try t.expectError(error.NeedsDoubleQuotes, scalar(t.allocator, "x: y"));
    const text = try scalar(t.allocator, "\"x: \\\"y\\\"\"");
    defer t.allocator.free(text);
    try t.expectEqualStrings("x: \"y\"", text);
    try t.expect(today("## Goal\n## Where it stands"));
    try t.expect(!today("~~~\n## Today\n~~~\n## Goal\n## Body\n## Today"));
}

test "current files precede directories, plans sort by descending date then path" {
    const t = std.testing;
    var x: Doc = .{ .path = "docs/b.md", .status = .current, .summary = "", .date = "", .phase = "" };
    var y = x;
    y.path = "docs/a/a.md";
    try t.expect(Doc.less({}, x, y));
    x.status = .plan;
    y.status = .plan;
    x.date = "2026-01-01";
    y.date = "2026-01-02";
    try t.expect(Doc.less({}, y, x));
    y.date = x.date;
    try t.expect(Doc.less({}, x, y));
}
