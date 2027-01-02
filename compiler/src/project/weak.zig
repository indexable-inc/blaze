//! `blaze test --weak`: changes the package's own code in one place at a time, and lists the changes after which every
//! test still passes. It works in a copy below `target/blaze`. The order is that of the files and their bytes.
const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const modules = @import("../rust/names/modules.zig");
const cfg = @import("../rust/names/cfg.zig");
const tt = @import("../rust/names/tt.zig");
const tree = @import("../rust/syntax/tree.zig");
const ArrayList = std.ArrayList;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;

const Change = struct {
    file: S,
    source: S,
    start: usize,
    before: S,
    after: S,

    fn less(_: void, x: Change, y: Change) bool {
        return switch (mem.order(u8, x.file, y.file)) {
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
    const suffix = mem.trimStart(u8, word[1..], "_");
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
            if (mem.eql(u8, name, "test")) return false;
            if (mem.eql(u8, name, "path") and r.end - r.start == 3) {
                const i = r.start + 2;
                path.* = try @import("../rust/syntax/lexer.zig").unescapeStringLit(
                    a,
                    v.word(i),
                    @fromBackingInt(@backingInt(v.tokens.tags[i])),
                );
            }
        }
    }
    return true;
}

fn discover(a: A, unit: graph.Unit, read: modules.Read) ![]const Change {
    @setEvalBranchQuota(20000);
    var flags: ArrayList(S) = .empty;
    var values: ArrayList(cfg.Value) = .empty;
    for (unit.cfgs) |flag| {
        if (mem.eql(u8, flag, "test")) continue;
        if (mem.findScalar(u8, flag, '=')) |i| {
            try values.append(a, .{ .key = flag[0..i], .value = mem.trim(u8, flag[i + 1 ..], "\"") });
        } else try flags.append(a, flag);
    }
    const set: cfg.Set = .{ .flags = flags.items, .values = values.items, .features = unit.features };
    var changes: ArrayList(Change) = .empty;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var queued: ArrayList(modules.Child) = .empty;
    try queued.append(a, .{ .file = unit.root, .dir = .root(unit.root), .source = try read(a, unit.root) });
    while (queued.pop()) |input| {
        const file = try fs.path.resolveAlloc(a, &.{input.file.?});
        if ((try seen.getOrPut(a, file)).found_existing) continue;
        const source = input.source.?;
        var arena = heap.ArenaAllocator.init(heap.page_allocator);
        defer arena.deinit();
        const temp = arena.allocator();
        const symbols = try temp.create(tt.Symbols);
        try symbols.init(temp);
        const v = try tt.lexInto(temp, temp, symbols, .{ .path = file, .bytes = source, .edition = unit.edition });
        const parsed = try @import("../rust/syntax/parse.zig").parseFull(temp, &v.tokens);
        const t = &parsed.tree;
        if (t.faults().len != 0) return error.InvalidSource;
        const Visit = struct { node: tree.Index, dir: modules.Dir };
        var pending: ArrayList(Visit) = .empty;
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
                        if (comptime mem.eql(u8, name, "attrs")) continue;
                        const field = @field(payload, name);
                        switch (@TypeOf(field)) {
                            tree.Index => if (field.unwrap()) |child|
                                try pending.append(temp, .{ .node = child, .dir = dir }),
                            tree.List => for (t.list(field)) |child|
                                try pending.append(temp, .{ .node = child, .dir = dir }),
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
const files_mod = @import("files.zig");
const graph = @import("../rust/package/mod.zig");
const general = @import("../fast/general.zig").general;
const now = @import("../accel/platform.zig").now;
const Pool = @import("../fast/work_pool.zig").WorkPool;
const below = @import("../rust/paths.zig").below;
const cwd = Io.Dir.cwd;
const write = @import("../store/publication.zig").write;

fn copy(a: A, io: Io, root: S, dest: S) !void {
    const from = try cwd().openDir(io, root, .{ .iterate = true });
    defer from.close(io);
    const to = try cwd().createDirPathOpen(io, dest, .{});
    defer to.close(io);
    var walk = try from.walkSelectively(a);
    defer walk.deinit();
    while (try walk.next(io)) |e| switch (e.kind) {
        .directory => {
            if (mem.eql(u8, e.basename, "target") or mem.eql(u8, e.basename, ".git")) continue;
            try to.createDirPath(io, e.path);
            try walk.enter(io, e);
        },
        .file => try e.dir.copyFile(e.basename, to, e.path, io, .{}),
        else => continue,
    };
}

/// The package in `scratch`, below which every local folder keeps its whole path. So relative dependencies and what a
/// package takes from its workspace stay right. What comes from the registry has sources of its own.
fn mirror(a: A, io: Io, root: S, scratch: S, build: commands.BuildOptions) !S {
    var cache = try @import("package.zig").registry(a, io, null);
    const workspace = try graph.workspaceDir(a, &cache, root);
    var folders: ArrayList(S) = .empty;
    try folders.append(a, root);
    // Files elsewhere in the workspace: what the packages name, and where their tests write.
    var named: std.StringArrayHashMapUnmanaged(void) = .empty;
    // Such folders must be there, with what they hold. A `target`, where this copy lies too, starts empty.
    var writes: std.StringArrayHashMapUnmanaged(void) = .empty;
    for (try graph.plan(a, &cache, root, .{
        .host = graph.machine,
        .target = graph.machine,
        .testing = true,
        .features = build.features,
        .all_features = build.all_features,
        .default_features = build.default_features,
    })) |u| {
        if (u.package.checksum == null) try folders.append(a, u.package.dir);
        for (try @import("../rust/host/foreseen.zig").files(a, io, u)) |file| try named.put(a, file, {});
        for (u.package.test_writes.paths) |given| {
            const to = if ((try cwd().statFile(io, given, .{})).kind == .file) &named else &writes;
            try to.put(a, given, {});
        }
    }
    // A project resolves names among all of its packages, so it is whole or none.
    if (try @import("../rust/package/project.zig").packagesIn(a, &cache, workspace)) |members| {
        for (members) |m| try folders.append(a, m.dir);
    }
    for (writes.keys()) |given| {
        try cwd().createDirPath(io, try fs.path.join(a, &.{ scratch, given }));
        var parts = mem.splitScalar(u8, given, '/');
        while (parts.next()) |part| {
            if (mem.eql(u8, part, "target")) break;
        } else try folders.append(a, given);
    }
    mem.sort(S, folders.items, {}, struct {
        fn less(_: void, x: S, y: S) bool {
            return x.len < y.len;
        }
    }.less);
    // The shorter path comes first, so a folder inside another is there already.
    next: for (folders.items, 0..) |dir, i| {
        for (folders.items[0..i]) |outer| if (mem.eql(u8, outer, dir) or below(outer, dir) != null) continue :next;
        try copy(a, io, dir, try fs.path.join(a, &.{ scratch, dir }));
    }
    for (named.keys()) |file| {
        try Io.Dir.copyFileAbsolute(file, try fs.path.join(a, &.{ scratch, file }), io, .{ .make_path = true });
    }
    const dest = try fs.path.join(a, &.{ scratch, workspace });
    try cwd().createDirPath(io, dest);
    for ([_]S{ "Cargo.toml", "Cargo.lock", "project.bl", "blaze.lock" }) |name| {
        const from = try fs.path.join(a, &.{ workspace, name });
        if (try files_mod.hasFile(io, from)) {
            try Io.Dir.copyFileAbsolute(from, try fs.path.join(a, &.{ dest, name }), io, .{});
        }
    }
    return fs.path.join(a, &.{ scratch, root });
}

fn candidates(a: A, io: Io, made: commands.Made) ![]const Change {
    const saved = files_mod.enter(.{ .io = io, .roots = &.{made.dir} });
    defer _ = files_mod.enter(saved);
    var out: ArrayList(Change) = .empty;
    var roots: std.StringHashMapUnmanaged(void) = .empty;
    for (made.plan.?.units) |unit| {
        if (!mem.eql(u8, unit.package.dir, made.dir)) continue;
        if (unit.target.kind != .lib and unit.target.kind != .bin and unit.target.kind != .proc_macro) continue;
        if ((try roots.getOrPut(a, unit.root)).found_existing) continue;
        try out.appendSlice(a, try discover(a, unit, files_mod.Reader.read));
    }
    mem.sort(Change, out.items, {}, Change.less);
    // Two programs of a package can have a module in common.
    var count: usize = 0;
    for (out.items) |c| {
        if (count != 0 and !Change.less({}, out.items[count - 1], c)) continue;
        out.items[count] = c;
        count += 1;
    }
    return out.items[0..count];
}

const Verdict = enum { noticed, unnoticed, stopped, broken };

/// What became of each change that was tried.
const Counts = std.EnumArray(Verdict, u32);

pub fn run(a: A, io: Io, asked: commands.TestOptions, pool: *Pool, w: *Io.Writer) !u8 {
    std.debug.assert(asked.weak and asked.trial == null);
    const root = try cwd().realPathFileAlloc(io, asked.build.dir, a);
    const base = try fs.path.join(a, &.{ root, "target", "blaze" });
    cwd().createDirPath(io, base) catch |err| {
        try w.print("--weak needs a package, a folder: {s} ({t})\n", .{ root, err });
        return 1;
    };
    var env = try confined.environment(a);
    try env.put("TMPDIR", base);
    const scratch = try confined.scratch(a, io, &env);
    defer cwd().deleteTree(io, scratch) catch |err| std.debug.print("not removed: {s}: {t}\n", .{ scratch, err });

    var first = asked;
    first.build.dir = mirror(a, io, root, scratch, asked.build) catch |err| {
        try w.print("the copy of {s} could not be made: {t}\n", .{ root, err });
        return 2;
    };
    const home = try commands.store(first.build);
    const original = try commands.make(a, io, home, commands.testLibrary(), first.build, pool, w);
    const whole = original.status == 0 and
        original.plan != null and
        (try commands.ownHarnesses(a, original.plan.?.units, original.dir)).len == 0;
    const start_ns = now();
    const status = if (whole) try commands.runSuites(a, io, original, first, &.{}, w, null) else original.status;
    const took_ns = now() - start_ns;
    if (original.library) |l| commands.done(l, w, false);
    if (!whole or status != 0) {
        try w.print(
            "nothing was changed: the tests {s} as the code is\n",
            .{if (whole) "fail" else "could not all be built"},
        );
        return if (status == 0) 2 else status;
    }

    const library = commands.testLibrary() orelse original.library orelse return error.MissingLibrary;
    // Builds of changed code share the library, which stays open. They leave no verdicts: one may need the text of a
    // body, and a build that shares its library drops that after it was parsed.
    library.leave();
    const place = library.place;
    library.place = null;
    defer library.place = place;

    const all = try candidates(a, io, original);
    const taken = all[0..@min(asked.limit orelse 50, all.len)];
    var counts: Counts = .initFill(0);
    for (taken) |c| {
        const verdict = try attempt(io, first, home, library, c, took_ns, pool);
        counts.getPtr(verdict).* += 1;
        const what: S = switch (verdict) {
            .unnoticed => "no test fails",
            .stopped => "not known, the tests took more than ten times as long and were stopped",
            .noticed, .broken => continue,
        };
        const name = below(original.dir, c.file) orelse return error.OutsideSourceRoot;
        try w.print("{s}:{d}: `{s}` became `{s}`: {s}\n", .{
            name,
            1 + mem.countScalar(u8, c.source[0..c.start], '\n'),
            c.before,
            c.after,
            what,
        });
        try w.flush();
    }
    try w.print(
        "{d} changes: {d} noticed, {d} unnoticed, {d} stopped, {d} did not compile. {d} more places were not tried\n",
        .{
            taken.len,           counts.get(.noticed), counts.get(.unnoticed), counts.get(.stopped),
            counts.get(.broken), all.len - taken.len,
        },
    );
    return 0;
}

/// Makes one change in the copy, runs the tests that can reach it, and takes the change back.
fn attempt(
    io: Io,
    asked: commands.TestOptions,
    home: S,
    library: *@import("library.zig").Library,
    c: Change,
    took_ns: u64,
    pool: *Pool,
) !Verdict {
    std.debug.assert(mem.eql(u8, c.source[c.start..][0..c.before.len], c.before));
    var arena = heap.ArenaAllocator.init(general);
    defer arena.deinit();
    const a = arena.allocator();
    defer library.leave();
    // What a changed program says is of no use to anybody.
    var unheard: Io.Writer.Allocating = .init(a);
    var trial = asked;
    trial.build.rows = null;
    trial.capture = null;
    trial.quiet = true;

    try write(io, cwd(), c.file, &.{ c.source[0..c.start], c.after, c.source[c.start + c.before.len ..] }, .{});
    defer write(io, cwd(), c.file, &.{c.source}, .{}) catch |err|
        std.debug.panic("{s} keeps its change: {t}", .{ c.file, err });
    const made = try commands.make(a, io, home, library, trial.build, pool, &unheard.writer);
    if (made.status != 0) return .broken;
    const budget_ns = took_ns *| 10 +| 2 * std.time.ns_per_s;
    const lanes: u64 = std.Thread.getCpuCount() catch 1;
    var deadline: confined.Deadline = .{
        .end_ns = now() +| budget_ns,
        .cpu_s = std.math.lossyCast(u32, (budget_ns / std.time.ns_per_s) *| lanes),
    };
    trial.trial = &deadline;
    const status = try commands.runSuites(a, io, made, trial, &.{}, &unheard.writer, null);
    if (deadline.passed) return .stopped;
    return if (status == 0) .unnoticed else .noticed;
}

test "rust.check weak lists what no test notices, and stops a change that never ends" {
    const t = std.testing;
    // `blaze test --weak` runs its tests confined, which Windows cannot do yet.
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    confined.supported() catch return error.SkipZigTest;
    if (@import("../fast/os_fast.zig").envVar("BLAZE_STD") == null) return error.SkipZigTest;
    defer @import("../rust/flow/drops/audit.zig").allow(.states);
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_]S{ "app/src", "assets" }) |path| try tmp.dir.createDirPath(t.io, path);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers=['app']\nresolver='2'\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "assets/a.txt", .data = "text" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[package]\nname='sample'\nversion='1.0.0'\nedition='2024'\n",
    });
    const source =
        \\pub fn small(x: i32) -> bool { x < 2 }
        \\pub fn spare() -> bool { true } // false
        \\pub fn down(mut x: u8) -> u8 { while x != 0 { x -= 1 } x }
        \\#[doc = "0 + 1"] pub const NAME: &str = "false";
        \\#[cfg(test)] mod tests {
        \\    fn extra() -> bool { false }
        \\    #[test] fn edge() { assert!(!super::small(2)); }
        \\    #[test] fn ends() { assert_eq!(super::down(3), 0); }
        \\}
        \\pub const TEXT: &str = include_str!("../../assets/a.txt");
    ;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = source });
    const dir = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    var session: commands.Persistent = try .init(t.io);
    defer session.deinit();
    try session.loadTestLibrary(dir);
    session.enter();
    defer session.exit();
    var o = (try commands.TestOptions.parse(a, &.{ "--weak", dir })).?;
    o.quiet = true;
    var out: Io.Writer.Allocating = .init(a);
    errdefer std.debug.print("{s}", .{out.written()});
    try t.expectEqual(0, try commands.runTests(t.io, o, &.{}, &out.writer));
    try t.expect(mem.endsWith(u8, out.written(), "src/lib.rs:2: `true` became `false`: no test fails\n" ++
        "src/lib.rs:3: `1` became `0`: not known, the tests took more than ten times as long and were stopped\n" ++
        "6 changes: 4 noticed, 1 unnoticed, 1 stopped, 0 did not compile. 0 more places were not tried\n"));
    try t.expectEqualStrings(source, try tmp.dir.readFileAlloc(t.io, "app/src/lib.rs", a, .limited(4096)));
}
