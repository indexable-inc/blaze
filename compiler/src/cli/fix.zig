//! Plan against unexpanded disk bytes. All slices live in the check arena.
const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const Bytes = []const u8;
const workspace = @import("../sema/workspace/mod.zig");
const manifest = @import("../front/manifest.zig");
const lexer = @import("../front/lexer.zig");
const cas = @import("../cas.zig");
const fs_caps = @import("../store/fs_caps.zig");
const common = @import("common.zig");
const eq = common.eq;
const join = std.fs.path.join;
const fmt = std.fmt.allocPrint;
const cwd = Io.Dir.cwd;
const command = "blaze check --fix --edition=blaze-1";

fn validEdition(s: Bytes) bool {
    if (eq(s, "blaze-next") or eq(s, "blaze-2026.11")) return true;
    return std.mem.startsWith(u8, s, "blaze-") and s.len > 6 and s[6] != '0' and std.mem.findNone(u8, s[6..], "0123456789") == null;
}

fn jsonLine(out: *Io.Writer, value: anytype) !void {
    try std.json.Stringify.value(value, .{}, out);
    try out.writeByte('\n');
}

pub const Options = struct {
    pub const EditionHint = struct {
        code: Bytes = "edition_upgrade",
        crate: Bytes,
        current_edition: Bytes,
        recommended_edition: Bytes = "blaze-1",
        frontier_edition: Bytes = "blaze-next",
        fix_command: Bytes = command,
    };

    hint: ?EditionHint = null,
    apply: bool = false,
    dry: bool = false,
    json: bool = false,
    hints: bool = true,
    edition: ?Bytes = null,
    undo: ?Bytes = null,

    pub fn init(env: std.process.Environ) Options {
        return .{ .hints = !eq(workspace.lookupEnv(env, "BLAZE_NO_EDITION_HINT") orelse "", "1") };
    }

    pub fn consume(o: *Options, args: []const Bytes, i: *usize) !bool {
        const s = args[i.*];
        if (eq(s, "--fix")) {
            o.apply = true;
        } else if (eq(s, "--dry-run")) {
            o.dry = true;
        } else if (eq(s, "--json")) {
            o.json = true;
        } else if (eq(s, "--no-edition-hint")) {
            o.hints = false;
        } else if (eq(s, "--edition")) {
            o.edition = "blaze-1";
        } else if (std.mem.startsWith(u8, s, "--edition=")) {
            o.edition = s[10..];
        } else if (eq(s, "--undo")) {
            o.undo = "";
            if (i.* + 1 < args.len and isId(args[i.* + 1])) {
                i.* += 1;
                o.undo = args[i.*];
            }
        } else return false;
        return true;
    }
    pub fn validate(o: Options) !void {
        if ((o.apply and o.undo != null) or (!o.apply and (o.dry or o.edition != null))) return common.diagnose("--dry-run and --edition require --fix, which excludes --undo", .{});
        if (o.edition) |ed| if (!validEdition(ed)) return common.diagnose("invalid Blaze edition '{s}'", .{ed});
    }

    pub fn restore(o: Options, a: A, io: Io, path: Bytes, out: *Io.Writer) !u8 {
        var dir = try cwd().openDir(io, path, .{});
        defer dir.close(io);
        const p = Plan{ .a = a, .io = io, .dir = dir };
        var store = try p.checkpoints(false);
        defer store.close(io);
        const lock = try store.openFile(io, "lock", .{ .lock = .exclusive, .mode = .read_write });
        defer lock.close(io);
        const id = if (o.undo.?.len == 0) try p.read(store, "latest") else o.undo.?;
        try p.restoreCheckpoint(store, id);
        if (o.json) try jsonLine(out, .{ .checkpoint = id, .restored = true }) else try out.print("checkpoint {s} restored\n", .{id});
        return 0;
    }

    pub fn run(o: *Options, a: A, io: Io, path: Bytes, ws: *const workspace.Workspace, out: *Io.Writer, before: usize, verify: anytype) !?u8 {
        const single = workspace.isSource(path);
        var base = if (single) std.fs.path.dirname(path) orelse "." else path;
        if (single) while (!try workspace.pathExists(io, try join(a, &.{ base, "Cargo.toml" }))) {
            base = std.fs.path.dirname(base) orelse break;
        };
        var dir = try cwd().openDir(io, base, .{});
        defer dir.close(io);
        var p = Plan{ .a = a, .io = io, .dir = dir };
        const root = try dir.realPathFileAlloc(io, ".", a);
        const local = !registry(root) and !(o.apply and (std.mem.indexOf(u8, root, "/.blaze/gh/") != null or std.mem.indexOf(u8, root, "\\.blaze\\gh\\") != null));
        var seen: std.StringHashMapUnmanaged(void) = .empty;
        var owners: std.AutoHashMapUnmanaged(usize, Bytes) = .empty;
        if (local and (o.apply or o.hints)) for (ws.crates.items(.root_file), 0..) |fid, c| {
            if (fid >= ws.files.len or (single and c != 0)) continue;
            const file = ws.interner.get(ws.files.items(.path)[fid]);
            const rel = if (single) std.fs.path.basename(file) else file;
            if (!safe(rel)) continue;
            var parent = std.fs.path.dirname(rel) orelse "";
            while (true) {
                const cargo = try join(a, &.{ parent, "Cargo.toml" });
                const src = p.read(dir, cargo) catch |err| switch (err) {
                    error.FileNotFound => {
                        if (parent.len == 0) break;
                        parent = std.fs.path.dirname(parent) orelse "";
                        continue;
                    },
                    else => return err,
                };
                const m = try manifest.parse(a, src);
                if (m.package.name.len == 0) break;
                try owners.put(a, c, parent);
                if ((try seen.getOrPut(a, cargo)).found_existing) break;
                const ed = if (m.package.edition.len != 0) m.package.edition else ws.interner.get(ws.crates.items(.edition)[c]);
                if (!o.apply and o.hints and !std.mem.startsWith(u8, ed, "blaze-")) {
                    o.hint = .{ .crate = m.package.name, .current_edition = ed };
                    if (!o.json) std.debug.print("warn: crate '{s}' uses legacy edition \"{s}\" -- upgrade to \"blaze-1\" (or frontier \"blaze-next\") via: " ++ command ++ " (preview: --dry-run)\n", .{ m.package.name, ed });
                    return null;
                }
                if (o.edition) |target| {
                    if (m.package.edition_workspace) {
                        if (!(try seen.getOrPut(a, "[workspace.package]")).found_existing) {
                            const top = try p.read(dir, "Cargo.toml");
                            const inherited = (try manifest.parse(a, top)).workspace_edition orelse return error.MissingWorkspaceEdition;
                            try p.upgrade("Cargo.toml", top, inherited, target);
                        }
                    } else if (m.package.edition.len != 0) try p.upgrade(cargo, src, m.package.edition, target);
                }
                break;
            }
        };
        if (!o.apply) return null;
        if (!local or owners.count() == 0) return common.diagnose("--fix requires a local Cargo package", .{});
        for (ws.files.items(.path), ws.files.items(.crate_id)) |sym, c| {
            const parent = owners.get(c) orelse continue;
            const file = ws.interner.get(sym);
            const rel = if (single) try std.fs.path.relativeAlloc(a, root, null, root, try cwd().realPathFileAlloc(io, file, a)) else file;
            if (!safe(rel) or !std.mem.endsWith(u8, rel, ".rs")) continue;
            if (parent.len != 0 and (!std.mem.startsWith(u8, rel, parent) or rel.len <= parent.len or !std.fs.path.isSep(rel[parent.len]))) continue;
            if (!(try seen.getOrPut(a, rel)).found_existing) try p.source(rel, try p.read(dir, rel));
        }
        return try p.finish(o.*, out, before, verify);
    }
};

fn registry(file: Bytes) bool {
    var it = std.mem.tokenizeAny(u8, file, "/\\");
    while (it.next()) |part| if (eq(part, "registry") or eq(part, "vendor")) return true;
    return false;
}
fn safe(file: Bytes) bool {
    if (std.fs.path.isAbsolute(file) or registry(file) or std.mem.findScalar(u8, file, ':') != null) return false;
    var it = std.mem.splitAny(u8, file, "/\\");
    while (it.next()) |part| if (eq(part, ".blaze") or eq(part, ".git") or part.len == 0 or eq(part, "..") or eq(part, ".")) return false;
    return true;
}

const Edit = struct {
    file: Bytes,
    byte_start: usize,
    byte_end: usize,
    rule: Bytes,
    replacement: Bytes,
    fn less(_: void, x: Edit, y: Edit) bool {
        return if (eq(x.file, y.file)) x.byte_start > y.byte_start else std.mem.lessThan(u8, x.file, y.file);
    }
};
const Warning = struct { file: Bytes, line: usize, column: usize, rule: Bytes };
const Entry = struct { file: Bytes, before: Bytes, after: Bytes };
const Change = struct { file: Bytes, old: Bytes, new: Bytes, snapshot: ?Snapshot = null };
const Snapshot = struct { dir: Io.Dir, path: Bytes };
fn isId(s: Bytes) bool {
    return s.len == 64 and std.mem.findNone(u8, s, "0123456789abcdef") == null;
}
fn digest(a: A, data: Bytes) !Bytes {
    return a.dupe(u8, &cas.formatHex(cas.hashRaw(data)));
}

const Plan = struct {
    a: A,
    io: Io,
    dir: Io.Dir,
    edits: std.ArrayList(Edit) = .empty,
    warnings: std.ArrayList(Warning) = .empty,
    originals: std.StringHashMapUnmanaged(Bytes) = .empty,

    fn read(p: Plan, dir: Io.Dir, path: Bytes) !Bytes {
        return dir.readFileAlloc(p.io, path, p.a, .limited(512 * 1024 * 1024));
    }
    fn upgrade(p: *Plan, file: Bytes, src: Bytes, ed: Bytes, target: Bytes) !void {
        if (eq(ed, target)) return;
        const off = std.math.sub(usize, @intFromPtr(ed.ptr), @intFromPtr(src.ptr)) catch return error.EscapedEdition;
        if (off >= src.len or ed.len > src.len - off) return error.EscapedEdition;
        try p.originals.put(p.a, file, src);
        try p.edits.append(p.a, .{ .file = file, .byte_start = off, .byte_end = off + ed.len, .rule = "edition_upgrade", .replacement = target });
    }

    fn source(p: *Plan, file: Bytes, src: Bytes) !void {
        var l = try lexer.lex(std.heap.page_allocator, src);
        defer l.deinit(std.heap.page_allocator);
        const starts = l.tokens.items(.start);
        var cursor: usize = 0;
        var line: usize = 1;
        var bol: usize = 0;
        var in_use = false;
        var macro_depth: usize = 0;
        for (starts, 0..) |start, i| {
            const tok = l.slice(src, i);
            const prev = if (i > 0) l.slice(src, i - 1) else "";
            const open = eq(tok, "(") or eq(tok, "[") or eq(tok, "{");
            if (open and (macro_depth != 0 or eq(prev, "#") or eq(prev, "!") or (i >= 3 and eq(l.slice(src, i - 2), "!") and eq(l.slice(src, i - 3), "macro_rules")))) macro_depth += 1;
            if (macro_depth != 0) {
                if (eq(tok, ")") or eq(tok, "]") or eq(tok, "}")) macro_depth -= 1;
                continue;
            }
            if (eq(tok, "use")) in_use = true;
            if (eq(tok, ";")) in_use = false;
            if (eq(tok, "#")) {
                for ([_]Bytes{ "#[blaze::pure]", "#[blaze::noalloc]", "#[blaze::nopanic]", "#[blaze::nonblocking]" }) |attr| {
                    if (!std.mem.startsWith(u8, src[start..], attr)) continue;
                    try p.originals.put(p.a, file, src);
                    try p.edits.append(p.a, .{ .file = file, .byte_start = start, .byte_end = start + attr.len, .rule = "redundant_attribute", .replacement = "" });
                }
            }
            const rule: Bytes = if (eq(tok, ".") and i + 3 < starts.len and eq(l.slice(src, i + 1), "unwrap") and eq(l.slice(src, i + 2), "(") and eq(l.slice(src, i + 3), ")")) "unwrap" else if (in_use and eq(tok, "*")) "glob_import" else continue;
            while (cursor < start) : (cursor += 1) if (src[cursor] == '\n') {
                line += 1;
                bol = cursor + 1;
            };
            try p.warnings.append(p.a, .{ .file = file, .line = line, .column = start - bol + 1, .rule = rule });
        }
    }

    fn checkpoints(p: Plan, create: bool) !Io.Dir {
        if (create) try p.dir.createDirPath(p.io, ".blaze");
        var base = try p.dir.openDir(p.io, ".blaze", .{ .follow_symlinks = false });
        defer base.close(p.io);
        if (create) try base.createDirPath(p.io, "checkpoints");
        return base.openDir(p.io, "checkpoints", .{ .follow_symlinks = false });
    }
    fn atomic(p: Plan, dir: Io.Dir, file: Bytes, data: Bytes, permissions: Io.File.Permissions) !void {
        var tmp = try dir.createFileAtomic(p.io, file, .{ .replace = true, .permissions = permissions });
        defer tmp.deinit(p.io);
        try tmp.file.writeStreamingAll(p.io, data);
        try tmp.file.sync(p.io);
        try tmp.replace(p.io);
    }

    fn absolute(p: Plan, dir: Io.Dir, path: Bytes) !Bytes {
        var buf: [Io.Dir.max_path_bytes]u8 = undefined;
        const len = try dir.realPath(p.io, &buf);
        return join(p.a, &.{ buf[0..len], path });
    }

    // Clone into the destination directory, then verify the staged inode.
    // Concurrent edits must never publish different bytes under a planned digest.
    fn publishClone(p: Plan, src: Snapshot, dir: Io.Dir, path: Bytes, expected: Bytes, permissions: ?Io.File.Permissions) !void {
        if ((try src.dir.statFile(p.io, src.path, .{ .follow_symlinks = false })).kind != .file) return error.InvalidPath;
        var nonce: [16]u8 = undefined;
        p.io.random(&nonce);
        const tmp = try join(p.a, &.{ std.fs.path.dirname(path) orelse ".", try fmt(p.a, ".blaze-{x}", .{nonce}) });
        _ = try fs_caps.clonePath(p.io, try p.absolute(src.dir, src.path), try p.absolute(dir, tmp));
        errdefer dir.deleteFile(p.io, tmp) catch |err| std.debug.print("cleanup failed for {s}: {t}\n", .{ tmp, err });
        if ((try dir.statFile(p.io, tmp, .{ .follow_symlinks = false })).kind != .file) return error.InvalidPath;
        {
            const file = try dir.openFile(p.io, tmp, .{ .mode = .read_write });
            defer file.close(p.io);
            if (!eq(expected, try p.read(dir, tmp))) return error.WorkspaceChanged;
            if (permissions) |mode| try file.setPermissions(p.io, mode);
            try file.sync(p.io);
        }
        try dir.rename(tmp, dir, path, p.io);
    }

    fn save(p: Plan, store: Io.Dir, changes: []const Change) !Bytes {
        const entries = try p.a.alloc(Entry, changes.len);
        for (changes, entries) |ch, *entry| {
            entry.* = .{ .file = ch.file, .before = try digest(p.a, ch.old), .after = try digest(p.a, ch.new) };
            try p.publishClone(.{ .dir = p.dir, .path = ch.file }, store, entry.before, ch.old, null);
        }
        const data = try std.json.Stringify.valueAlloc(p.a, entries, .{});
        const id = try digest(p.a, data);
        try p.atomic(store, try fmt(p.a, "{s}.chk", .{id}), data, .default_file);
        try p.atomic(store, "latest", id, .default_file);
        return id;
    }

    fn restoreCheckpoint(p: Plan, store: Io.Dir, id: Bytes) !void {
        if (!isId(id)) return error.InvalidCheckpoint;
        const data = try p.read(store, try fmt(p.a, "{s}.chk", .{id}));
        if (!eq(id, try digest(p.a, data))) return error.CorruptCheckpoint;
        const entries = try std.json.parseFromSliceLeaky([]Entry, p.a, data, .{});
        var changes: std.ArrayList(Change) = .empty;
        for (entries) |e| {
            if (!safe(e.file) or !isId(e.before) or !isId(e.after) or !(eq(std.fs.path.basename(e.file), "Cargo.toml") or std.mem.endsWith(u8, e.file, ".rs"))) return error.InvalidCheckpoint;
            const saved = try p.read(store, e.before);
            if (!eq(e.before, try digest(p.a, saved))) return error.CorruptCheckpoint;
            const current = try p.read(p.dir, e.file);
            if (eq(saved, current)) continue;
            if (!eq(e.after, try digest(p.a, current))) return error.FileChangedSinceFix;
            try changes.append(p.a, .{ .file = e.file, .old = current, .new = saved, .snapshot = .{ .dir = store, .path = e.before } });
        }
        try p.commit(changes.items);
    }

    fn replace(p: Plan, file: Bytes, expected: Bytes, data: Bytes, snapshot: ?Snapshot) !void {
        var parent = std.fs.path.dirname(file);
        while (parent) |path| : (parent = std.fs.path.dirname(path)) {
            if ((try p.dir.statFile(p.io, path, .{ .follow_symlinks = false })).kind != .directory) return error.InvalidPath;
        }
        const stat = try p.dir.statFile(p.io, file, .{ .follow_symlinks = false });
        if (stat.kind != .file or !eq(expected, try p.read(p.dir, file))) return error.WorkspaceChanged;
        if (snapshot) |src| return p.publishClone(src, p.dir, file, data, stat.permissions);
        try p.atomic(p.dir, file, data, stat.permissions);
    }
    fn commit(p: Plan, changes: []const Change) !void {
        var written: usize = 0;
        errdefer while (written > 0) {
            written -= 1;
            const ch = changes[written];
            p.replace(ch.file, ch.new, ch.old, null) catch |err| std.debug.print("rollback failed for {s}: {t}\n", .{ ch.file, err });
        };
        for (changes) |ch| {
            try p.replace(ch.file, ch.old, ch.new, ch.snapshot);
            written += 1;
            if (!cas.idEql(cas.hashRaw(ch.new), cas.hashRaw(try p.read(p.dir, ch.file)))) return error.VerificationFailed;
        }
    }
    fn splice(p: Plan) ![]const Change {
        var changes: std.ArrayList(Change) = .empty;
        var rest: []const Edit = p.edits.items;
        while (rest.len != 0) {
            const file = rest[0].file;
            const old = p.originals.get(file).?;
            var end = old.len;
            var size = old.len;
            var n: usize = 0;
            for (rest) |e| {
                if (!eq(e.file, file)) break;
                if (e.byte_end > end or e.byte_start > e.byte_end) return error.OverlappingEdits;
                size = size - (e.byte_end - e.byte_start) + e.replacement.len;
                end = e.byte_start;
                n += 1;
            }
            const new = try p.a.alloc(u8, size);
            end = old.len;
            for (rest[0..n]) |e| {
                size -= end - e.byte_end;
                @memcpy(new[size..][0 .. end - e.byte_end], old[e.byte_end..end]);
                size -= e.replacement.len;
                @memcpy(new[size..][0..e.replacement.len], e.replacement);
                end = e.byte_start;
            }
            @memcpy(new[0..end], old[0..end]);
            try changes.append(p.a, .{ .file = file, .old = old, .new = new });
            rest = rest[n..];
        }
        return changes.items;
    }

    fn finish(p: Plan, o: Options, out: *Io.Writer, before: usize, verify: anytype) !u8 {
        std.mem.sort(Edit, p.edits.items, {}, Edit.less);
        const changes = try p.splice();
        var id: ?Bytes = null;
        var after = before;
        if (!o.dry and changes.len != 0) {
            var store = try p.checkpoints(true);
            defer store.close(p.io);
            const lock = try store.createFile(p.io, "lock", .{ .truncate = false, .lock = .exclusive });
            defer lock.close(p.io);
            id = try p.save(store, changes);
            if (!o.json) {
                try out.print("checkpoint {s} saved (revert: blaze check --undo)\n", .{id.?});
                try out.flush();
            }
            try p.commit(changes);
            after = verify.count() catch |err| {
                try p.restoreCheckpoint(store, id.?);
                return err;
            };
            if (after > before) {
                try p.restoreCheckpoint(store, id.?);
                if (!o.json) std.debug.print("check regressed from {d} to {d} errors, rolled back\n", .{ before, after });
            }
        }
        if (o.json) {
            if (o.dry) {
                try jsonLine(out, .{ .checkpoint = @as(?Bytes, null), .dry_run = true, .applied = false, .edits = p.edits.items, .remaining_warnings = p.warnings.items });
            } else try jsonLine(out, .{ .checkpoint = id, .dry_run = false, .applied = id != null and after <= before, .edits = p.edits.items, .remaining_warnings = p.warnings.items, .errors_before = before, .errors_after = after, .rolled_back = after > before });
        } else {
            if (o.dry) for (p.edits.items) |e| try out.print("{s}:{d}..{d}: {s} -> '{s}'\n", .{ e.file, e.byte_start, e.byte_end, e.rule, e.replacement });
            for (p.warnings.items) |w| try out.print("{s}:{d}:{d}: warn: {s}\n", .{ w.file, w.line, w.column, w.rule });
            try out.print("blaze check: edits={d} errors={d}\n", .{ p.edits.items.len, after });
        }
        return @intFromBool(after != 0);
    }
};

const testing = std.testing;
const cargoText = "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\" # keep\n";
const rustText = "#[blaze::pure]\npub fn probe() {}\n";

fn fixture(tmp: *testing.TmpDir) !void {
    try tmp.dir.createDirPath(testing.io, "src");
    try tmp.dir.writeFile(testing.io, .{ .sub_path = "Cargo.toml", .data = cargoText });
    try tmp.dir.writeFile(testing.io, .{ .sub_path = "src/lib.rs", .data = rustText });
}

test "main.check fix preview, edition hints, recheck and exact undo" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try fixture(&tmp);
    const path = try tmp.dir.realPathFileAlloc(testing.io, ".", a);
    const p = Plan{ .a = a, .io = testing.io, .dir = tmp.dir };
    var init: std.process.Init = undefined;
    init.io = testing.io;
    init.gpa = testing.allocator;
    init.minimal.environ = .empty;
    var w = Io.Writer.Allocating.init(a);
    const check = @import("check_cmd.zig").cmdCheck;
    try testing.expectEqual(0, try check(init, &.{ path, "--json" }, &w.writer));
    try testing.expect(std.mem.indexOf(u8, w.written(), "edition_upgrade") != null);
    w.writer.end = 0;
    try testing.expectEqual(0, try check(init, &.{ path, "--no-edition-hint", "--json" }, &w.writer));
    const result = try std.json.parseFromSliceLeaky(struct {
        errors: usize,
        bodies: @import("../report/model.zig").BodySummary,
    }, a, w.written(), .{ .ignore_unknown_fields = true });
    try testing.expectEqual(0, result.errors);
    try testing.expectEqualStrings("ok", result.bodies.status);
    try testing.expectEqual(1, result.bodies.total);
    try testing.expectEqual(1, result.bodies.checked);
    if (@import("builtin").os.tag != .windows) {
        init.minimal.environ = .{ .block = .{ .slice = &.{"BLAZE_NO_EDITION_HINT=1"} } };
        try testing.expect(!Options.init(init.minimal.environ).hints);
        init.minimal.environ = .empty;
    }
    w.writer.end = 0;
    try testing.expectEqual(0, try check(init, &.{ path, "--fix", "--edition", "--dry-run", "--json" }, &w.writer));
    const preview = try std.json.parseFromSliceLeaky(struct { checkpoint: ?Bytes, dry_run: bool, applied: bool, edits: []Edit }, a, w.written(), .{ .ignore_unknown_fields = true });
    try testing.expect(preview.checkpoint == null and preview.dry_run and !preview.applied);
    try testing.expectEqual(2, preview.edits.len);
    try testing.expectEqualStrings("2021", cargoText[preview.edits[0].byte_start..preview.edits[0].byte_end]);
    try testing.expectEqualStrings("#[blaze::pure]", rustText[preview.edits[1].byte_start..preview.edits[1].byte_end]);
    try testing.expectError(error.FileNotFound, tmp.dir.statFile(testing.io, ".blaze", .{}));
    for ([_]Bytes{ "blaze-1", "blaze-next", "blaze-2", "blaze-2026.11" }) |ed| {
        w.writer.end = 0;
        try testing.expectEqual(0, try check(init, &.{ path, "--fix", try fmt(a, "--edition={s}", .{ed}), "--json" }, &w.writer));
        const id = try p.read(tmp.dir, ".blaze/checkpoints/latest");
        try testing.expect(isId(id));
        try testing.expectEqualStrings(try std.mem.replaceOwned(u8, a, cargoText, "2021", ed), try p.read(tmp.dir, "Cargo.toml"));
        try testing.expectEqualStrings(rustText["#[blaze::pure]".len..], try p.read(tmp.dir, "src/lib.rs"));
        w.writer.end = 0;
        try testing.expectEqual(0, try check(init, &.{ path, "--json" }, &w.writer));
        const after = try std.json.parseFromSliceLeaky(@TypeOf(result), a, w.written(), .{ .ignore_unknown_fields = true });
        try testing.expectEqual(0, after.errors);
        try testing.expectEqualStrings("ok", after.bodies.status);
        try testing.expectEqual(1, after.bodies.checked);
        try testing.expectEqual(1, after.bodies.total);
        try testing.expectEqual(0, try check(init, &.{ path, "--undo", if (eq(ed, "blaze-1")) id else "--json" }, &w.writer));
        try testing.expectEqualStrings(cargoText, try p.read(tmp.dir, "Cargo.toml"));
        try testing.expectEqualStrings(rustText, try p.read(tmp.dir, "src/lib.rs"));
    }
}

test "main.check fix regression rolls back both files" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try fixture(&tmp);
    var p = Plan{ .a = arena.allocator(), .io = testing.io, .dir = tmp.dir };
    try p.upgrade("Cargo.toml", cargoText, (try manifest.parse(p.a, cargoText)).package.edition, "blaze-next");
    try p.source("src/lib.rs", rustText);
    const Regression = struct {
        plan: Plan,
        pub fn count(self: @This()) !usize {
            try testing.expect(!eq(rustText, try self.plan.read(self.plan.dir, "src/lib.rs")));
            return 1;
        }
    };
    var w = Io.Writer.Allocating.init(p.a);
    try testing.expectEqual(1, try p.finish(.{ .json = true }, &w.writer, 0, Regression{ .plan = p }));
    try testing.expectEqualStrings(cargoText, try p.read(tmp.dir, "Cargo.toml"));
    try testing.expectEqualStrings(rustText, try p.read(tmp.dir, "src/lib.rs"));
}

test "main.check fix ignores literals comments and macro arguments" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var p = Plan{ .a = arena.allocator(), .io = testing.io, .dir = cwd() };
    try p.source("lib.rs", "// #[blaze::pure]\nconst S:&str=\"#[blaze::pure]\"; m!(#[blaze::pure]);\nuse foo::*;\nx.unwrap();\n#[blaze::noalloc]#[blaze::nopanic]#[blaze::nonblocking]");
    try testing.expectEqual(3, p.edits.items.len);
    try testing.expectEqual(2, p.warnings.items.len);
    try testing.expectEqual(3, p.warnings.items[0].line);
    try testing.expectEqual(10, p.warnings.items[0].column);
    try testing.expectEqual(2, p.warnings.items[1].column);
}

test "main.check fix validates all blobs before undo and unwinds a partial write" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try fixture(&tmp);
    const p = Plan{ .a = arena.allocator(), .io = testing.io, .dir = tmp.dir };
    const changes = [_]Change{
        .{ .file = "Cargo.toml", .old = cargoText, .new = "[package]\n" },
        .{ .file = "src/lib.rs", .old = rustText, .new = "fn probe() {}" },
    };
    var store = try p.checkpoints(true);
    defer store.close(p.io);
    const id = try p.save(store, &changes);
    try tmp.dir.writeFile(p.io, .{ .sub_path = "src/lib.rs", .data = "changed" });
    try testing.expectError(error.WorkspaceChanged, p.commit(&changes));
    try testing.expectEqualStrings(cargoText, try p.read(tmp.dir, "Cargo.toml"));
    try testing.expectEqualStrings("changed", try p.read(tmp.dir, "src/lib.rs"));
    try fixture(&tmp);
    try p.commit(&changes);
    try store.writeFile(p.io, .{ .sub_path = try digest(p.a, rustText), .data = "corrupt" });
    try testing.expectError(error.CorruptCheckpoint, p.restoreCheckpoint(store, id));
    for (changes) |ch| try testing.expectEqualStrings(ch.new, try p.read(tmp.dir, ch.file));
}

test "main.check fix cloned checkpoints survive in-place edits before and after restore" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try fixture(&tmp);
    const p = Plan{ .a = arena.allocator(), .io = testing.io, .dir = tmp.dir };
    var store = try p.checkpoints(true);
    defer store.close(p.io);
    const ch = Change{ .file = "src/lib.rs", .old = rustText, .new = "fn changed() {}" };
    const id = try p.save(store, &.{ch});
    const blob = try digest(p.a, ch.old);
    for (0..2) |_| {
        try tmp.dir.writeFile(p.io, .{ .sub_path = ch.file, .data = ch.new });
        try testing.expectEqualStrings(ch.old, try p.read(store, blob));
        try p.restoreCheckpoint(store, id);
        try testing.expectEqualStrings(ch.old, try p.read(tmp.dir, ch.file));
    }
}
