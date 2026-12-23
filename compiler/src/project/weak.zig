//! One change per build, in file and byte order.
const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const modules = @import("../rust/names/modules.zig");
const cfg = @import("../rust/names/cfg.zig");
const tt = @import("../rust/names/tt.zig");
const tree = @import("../rust/syntax/tree.zig");

const Change = struct {
    file: S,
    source: S,
    start: usize,
    before: S,
    after: S,

    fn less(_: void, x: Change, y: Change) bool {
        return switch (std.mem.order(u8, x.file, y.file)) {
            .lt => true,
            .eq => x.start < y.start,
            .gt => false,
        };
    }
};

const swaps = std.StaticStringMap(S).initComptime(.{
    .{ "<", "<=" },  .{ "<=", "<" },  .{ ">", ">=" },       .{ ">=", ">" },
    .{ "==", "!=" }, .{ "!=", "==" }, .{ "&&", "||" },      .{ "||", "&&" },
    .{ "+", "-" },   .{ "-", "+" },   .{ "*", "/" },        .{ "/", "*" },
    .{ "%", "/" },   .{ "+=", "-=" }, .{ "-=", "+=" },      .{ "*=", "/=" },
    .{ "/=", "*=" }, .{ "%=", "/=" }, .{ "true", "false" }, .{ "false", "true" },
    .{ "0", "1" },   .{ "1", "0" },
});

fn replacement(a: A, word: S) !?S {
    if (swaps.get(word)) |after| return after;
    if (word.len < 2 or (word[0] != '0' and word[0] != '1')) return null;
    const suffix = std.mem.trimStart(u8, word[1..], "_");
    if (suffix.len > 0 and suffix[0] != 'i' and suffix[0] != 'u') return null;
    const changed = try a.dupe(u8, word);
    changed[0] ^= 1;
    return changed;
}

fn active(a: A, t: *const tree.Tree, v: tt.View, attrs: tree.List, set: cfg.Set, path: *?S) !bool {
    for (t.list(attrs)) |n| {
        if (t.tag(n) != .attr) continue;
        const attr = t.as(.attr, n);
        const segments = t.list(t.as(.path, attr.path).segments);
        if (segments.len != 1) continue;
        const start = @backingInt(t.token(segments[0]));
        var needs: cfg.Needs = .{};
        const ranges = try cfg.expand(a, v, start, @backingInt(attr.args.end), set, &needs) orelse return false;
        for (ranges) |r| {
            const name = v.word(r.start);
            if (std.mem.eql(u8, name, "test")) return false;
            if (std.mem.eql(u8, name, "path") and r.end - r.start == 3) {
                const i = r.start + 2;
                path.* = try @import("../rust/syntax/lexer.zig").unescapeStringLit(a, v.word(i), @fromBackingInt(@backingInt(v.tokens.tags[i])));
            }
        }
    }
    return true;
}

fn discover(a: A, unit: @import("../rust/package/mod.zig").Unit, read: modules.Read) ![]const Change {
    @setEvalBranchQuota(20000);
    var flags: std.ArrayList(S) = .empty;
    var values: std.ArrayList(cfg.Value) = .empty;
    for (unit.cfgs) |flag| {
        if (std.mem.eql(u8, flag, "test")) continue;
        if (std.mem.findScalar(u8, flag, '=')) |i| {
            try values.append(a, .{ .key = flag[0..i], .value = std.mem.trim(u8, flag[i + 1 ..], "\"") });
        } else try flags.append(a, flag);
    }
    const set: cfg.Set = .{ .flags = flags.items, .values = values.items, .features = unit.features };
    var changes: std.ArrayList(Change) = .empty;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var queued: std.ArrayList(modules.Child) = .empty;
    try queued.append(a, .{ .file = unit.root, .dir = .root(unit.root), .source = try read(a, unit.root) });
    while (queued.pop()) |input| {
        const file = try std.fs.path.resolveAlloc(a, &.{input.file.?});
        if ((try seen.getOrPut(a, file)).found_existing) continue;
        const source = input.source.?;
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const temp = arena.allocator();
        const symbols = try temp.create(tt.Symbols);
        try symbols.init(temp);
        const v = try tt.lex(temp, symbols, source, unit.edition);
        const parsed = try @import("../rust/syntax/parse.zig").parseFull(temp, &v.tokens);
        const t = &parsed.tree;
        if (t.faults().len != 0) return error.InvalidSource;
        const Visit = struct { node: tree.Index, dir: modules.Dir };
        var pending: std.ArrayList(Visit) = .empty;
        try pending.append(temp, .{ .node = parsed.node, .dir = input.dir });
        while (pending.pop()) |visit| {
            const n = visit.node;
            var dir = visit.dir;
            var path: ?S = null;
            // Follow children, never the raw rows. Attribute values can leave detached expressions there.
            const node = t.get(n);
            switch (node) {
                inline else => |payload| if (@hasField(@TypeOf(payload), "attrs")) {
                    if (!try active(temp, t, v, payload.attrs, set, &path)) continue;
                },
            }
            if (node == .item_mod) {
                const mod = node.item_mod;
                const child = try dir.child(a, a, v.word(@backingInt(mod.name)), path, mod.inline_ == .inline_, read);
                if (child.file != null) try queued.append(a, child);
                dir = child.dir;
            }
            const token: ?tree.Token = switch (node) {
                .lit => t.token(n),
                .expr_unary => |b| if (b.op != .deref) t.token(n) else null,
                .expr_binary => |b| b.op_token,
                .expr_assign_op => |b| b.op_token,
                else => null,
            };
            if (token) |tok| {
                const i = @backingInt(tok);
                const before = v.word(i);
                const start = v.tokens.starts.?.at(i);
                const changed: ?S = if (node == .expr_unary) "" else try replacement(a, before);
                if (changed) |after| try changes.append(a, .{
                    .file = file,
                    .source = source,
                    .start = start,
                    .before = source[start..][0..before.len],
                    .after = after,
                });
            }
            switch (node) {
                inline else => |payload| {
                    inline for (comptime std.meta.fieldNames(@TypeOf(payload))) |name| {
                        if (comptime std.mem.eql(u8, name, "attrs")) continue;
                        const field = @field(payload, name);
                        switch (@TypeOf(field)) {
                            tree.Index => if (field.unwrap()) |child| try pending.append(temp, .{ .node = child, .dir = dir }),
                            tree.List => for (t.list(field)) |child| try pending.append(temp, .{ .node = child, .dir = dir }),
                            else => {},
                        }
                    }
                },
            }
        }
    }
    return changes.items;
}

const commands = @import("commands.zig");
const confined = @import("confined.zig");
const passed = @import("passed.zig");
const files_mod = @import("files.zig");
const general = @import("../fast/general.zig").general;
const now = @import("../accel/platform.zig").now;
const Library = @import("library.zig").Library;
const Pool = @import("../fast/work_pool.zig").WorkPool;
const below = @import("../rust/paths.zig").below;
const cwd = Io.Dir.cwd;
const write = @import("../store/publication.zig").write;

pub fn wait(io: Io, pid: std.c.pid_t, end: u64) !u8 {
    var status: c_int = 0;
    var killed = false;
    while (true) {
        const result = std.c.waitpid(pid, &status, if (killed) 0 else std.posix.W.NOHANG);
        if (result == pid) {
            const term = Io.Threaded.statusToTerm(@bitCast(status));
            return if (!killed and term == .exited) term.exited else 101;
        }
        if (result < 0) {
            if (std.posix.errno(result) == .INTR) continue;
            return error.ConfinedWait;
        }
        const left = end -| now();
        if (left == 0) {
            try std.posix.kill(pid, .KILL);
            killed = true;
        } else try io.sleep(.fromNanoseconds(@intCast(@min(left, 5 * std.time.ns_per_ms))), .awake);
    }
}

fn copy(a: A, io: Io, root: S, dest: S) !void {
    const from = try cwd().openDir(io, root, .{ .iterate = true });
    defer from.close(io);
    const to = try cwd().createDirPathOpen(io, dest, .{});
    defer to.close(io);
    var walk = try from.walkSelectively(a);
    defer walk.deinit();
    while (try walk.next(io)) |e| switch (e.kind) {
        .directory => {
            if (std.mem.eql(u8, e.basename, "target") or std.mem.eql(u8, e.basename, ".git")) continue;
            try to.createDirPath(io, e.path);
            try walk.enter(io, e);
        },
        .file => try e.dir.copyFile(e.basename, to, e.path, io, .{}),
        else => continue,
    };
}

// Keep relative path dependencies and workspace inheritance intact. Only local
// packages need copying. The registry already has its own source roots.
fn mirror(a: A, io: Io, root: S, scratch: S) !S {
    const graph = @import("../rust/package/mod.zig");
    var cache = try @import("package.zig").registry(a, io, null);
    const units = try graph.plan(a, &cache, root, .{ .host = graph.machine, .target = graph.machine, .testing = true });
    const dir = try std.fs.path.join(a, &.{ scratch, root });
    try copy(a, io, root, dir);
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    for (units) |u| {
        const dep = u.package.dir;
        if (u.package.checksum != null or std.mem.eql(u8, dep, root) or below(root, dep) != null) continue;
        if ((try seen.getOrPut(a, dep)).found_existing) continue;
        try copy(a, io, dep, try std.fs.path.join(a, &.{ scratch, dep }));
    }
    const workspace = try graph.workspaceDir(a, &cache, root);
    if (!std.mem.eql(u8, workspace, root)) {
        const dest = try std.fs.path.join(a, &.{ scratch, workspace });
        try cwd().createDirPath(io, dest);
        for ([_]S{ "Cargo.toml", "Cargo.lock" }) |name| {
            const src = try std.fs.path.join(a, &.{ workspace, name });
            if (try files_mod.hasFile(io, src)) try Io.Dir.copyFileAbsolute(src, try std.fs.path.join(a, &.{ dest, name }), io, .{});
        }
    }
    return dir;
}

fn candidates(a: A, io: Io, made: commands.Made) ![]const Change {
    const saved = files_mod.enter(.{ .io = io, .roots = &.{made.dir} });
    defer _ = files_mod.enter(saved);
    var out: std.ArrayList(Change) = .empty;
    var roots: std.StringHashMapUnmanaged(void) = .empty;
    for (made.plan.?.units) |unit| {
        if (!std.mem.eql(u8, unit.package.dir, made.dir)) continue;
        if (unit.target.kind != .lib and unit.target.kind != .bin and unit.target.kind != .proc_macro) continue;
        if ((try roots.getOrPut(a, unit.root)).found_existing) continue;
        try out.appendSlice(a, try discover(a, unit, files_mod.Reader.read));
    }
    std.mem.sort(Change, out.items, {}, Change.less);
    var count: usize = 0;
    for (out.items) |c| {
        if (count != 0 and !Change.less({}, out.items[count - 1], c)) continue;
        out.items[count] = c;
        count += 1;
    }
    return out.items[0..count];
}

fn tests(a: A, io: Io, made: commands.Made, deadline: ?u64) !u8 {
    const env = try confined.environment(a);
    for (made.programs) |file| {
        const plan = try passed.plan(a, io, file, &.{}, &env, deadline == null);
        if (plan) |p| if (p.left != 0 and p.rest == 0) continue;
        const folder = if (plan != null) try confined.scratch(a, io, &env) else null;
        defer if (folder) |f| cwd().deleteTree(io, f) catch |err| std.debug.print("not removed: {s}: {t}\n", .{ f, err });
        if (plan) |*p| try passed.tell(a, io, p, folder.?);
        const code = try confined.run(a, io, .{ .package = made.dir, .keep = true, .test_of = made.started, .told = folder, .deadline = deadline }, file, &.{});
        if (code != 0) return code;
        if (deadline == null) if (plan) |*p| try passed.learn(a, io, file, p, folder.?);
    }
    return 0;
}

pub fn run(a: A, io: Io, given: commands.BuildOptions, limit: usize, pool: *Pool, w: *Io.Writer) !u8 {
    const root = try cwd().realPathFileAlloc(io, given.dir, a);
    const base = try std.fs.path.join(a, &.{ root, "target", "blaze" });
    try cwd().createDirPath(io, base);
    var env = try confined.environment(a);
    try env.put("TMPDIR", base);
    const scratch = try confined.scratch(a, io, &env);
    defer cwd().deleteTree(io, scratch) catch |err| std.debug.print("not removed: {s}: {t}\n", .{ scratch, err });
    const dir = mirror(a, io, root, scratch) catch |err| {
        try w.print("unchanged tests could not be prepared in {s} ({t})\n", .{ root, err });
        return 2;
    };
    var o = given;
    o.dir = dir;
    const testing = @import("builtin").is_test;
    const home = if (testing) dir else try commands.userHome();
    var lib: Library = undefined;
    if (testing) {
        const source = @import("../fast/os_fast.zig").envVar("BLAZE_STD") orelse return error.MissingLibrary;
        lib = try Library.open(a, general, io, source, .to(@import("../codegen/executable.zig").Target.host.?.triple()), null, pool);
        _ = try lib.index(a, general, @intCast(pool.threadCount()));
    }
    const original = try commands.make(a, io, home, if (testing) &lib else null, o, pool, w);
    const shared: ?*Library = if (testing) &lib else original.library;
    defer if (shared) |l| l.close();
    if (original.status != 0 or original.plan == null or (try commands.ownHarnesses(a, original.plan.?.units, dir)).len != 0) {
        try w.writeAll("unchanged tests could not all be built; stopping\n");
        return if (original.status == 0) 2 else original.status;
    }
    const start = now();
    const status = try tests(a, io, original, null);
    const budget = (now() - start) *| 10 +| 2 * std.time.ns_per_s;
    if (status != 0) {
        try w.writeAll("unchanged tests failed; stopping\n");
        return status;
    }
    const all = try candidates(a, io, original);
    if (shared) |l| {
        l.leave();
        // Changed builds share the open library but keep no verdicts. A verdict
        // may need the exact text, which shared builds discard after parsing.
        l.place = null;
    }
    const taken = all[0..@min(limit, all.len)];
    var noticed: usize = 0;
    var missed: usize = 0;
    var invalid: usize = 0;
    for (taken) |c| {
        const name = below(dir, c.file) orelse return error.OutsideSourceRoot;
        var arena = std.heap.ArenaAllocator.init(general);
        defer arena.deinit();
        const temp = arena.allocator();
        defer if (shared) |l| l.leave();
        var out = Io.Writer.Allocating.init(temp);
        try write(io, cwd(), c.file, &.{ c.source[0..c.start], c.after, c.source[c.start + c.before.len ..] }, .{});
        const made = try commands.make(temp, io, home, shared, o, pool, &out.writer);
        const code = if (made.status == 0) try tests(temp, io, made, now() +| budget) else null;
        try write(io, cwd(), c.file, &.{c.source}, .{});
        if (code == null) {
            invalid += 1;
        } else if (code.? != 0) {
            noticed += 1;
        } else {
            missed += 1;
            try w.print("{s}:{d}: `{s}` became `{s}`: no test fails\n", .{ name, 1 + std.mem.countScalar(u8, c.source[0..c.start], '\n'), c.before, c.after });
        }
    }
    try w.print("{d} tried, {d} noticed, {d} unnoticed, {d} not built, {d} left\n", .{ noticed + missed, noticed, missed, invalid, all.len - taken.len });
    return 0;
}

test "rust.check weak tests report only changes that pass" {
    const t = std.testing;
    confined.supported() catch return error.SkipZigTest;
    if (@import("../fast/os_fast.zig").envVar("BLAZE_STD") == null) return error.SkipZigTest;
    defer @import("../rust/flow/drops/audit.zig").allow(.states);
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[package]\nname='sample'\nversion='1.0.0'\nedition='2024'\n" });
    const source =
        \\pub fn small(x: i32) -> bool { x < 2 }
        \\pub fn spare() -> bool { true } // false
        \\#[doc = "0 + 1"] pub const NAME: &str = "false";
        \\#[cfg(test)] mod tests {
        \\    fn extra() -> bool { false }
        \\    #[test] fn edge() { assert!(!super::small(2)); }
        \\}
    ;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data = source });
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const options = (try commands.TestOptions.parse(a, &.{ "--weak", "--limit", "2", dir })).?;
    var out = Io.Writer.Allocating.init(a);
    errdefer std.debug.print("{s}", .{out.written()});
    const c = std.c;
    const kept = c.dup(1);
    defer _ = c.close(kept);
    const nowhere = c.open("/dev/null", .{ .ACCMODE = .WRONLY });
    defer _ = c.close(nowhere);
    if (kept < 0 or nowhere < 0 or c.dup2(nowhere, 1) < 0) return error.NoOutput;
    defer if (c.dup2(kept, 1) < 0) @panic("the output of the tests is lost");
    try t.expectEqual(0, try commands.runTests(t.io, options, &.{}, &out.writer));
    try t.expect(std.mem.endsWith(u8, out.written(), "src/lib.rs:2: `true` became `false`: no test fails\n2 tried, 1 noticed, 1 unnoticed, 0 not built, 0 left\n"));
    try t.expectEqualStrings(source, try tmp.dir.readFileAlloc(t.io, "src/lib.rs", a, .limited(4096)));
}
