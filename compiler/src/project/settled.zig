//! Packages that this compiler checked in full, so that a second `blaze check` with nothing changed answers before it
//! reads the library or any crate. A record has every file that the check read or looked for; one for each place in a
//! fixed table, so they need no cleaning. Losing one costs one check.
const std = @import("std");
const files = @import("files.zig");
const project = @import("package.zig");
const publication = @import("../store/publication.zig");
const Uses = @import("replay.zig").Uses;
const Team = @import("../fast/team.zig").Team;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const Hash = std.crypto.hash.Blake3;
const Identity = files.Witness.Identity;
const slots = 1 << 12;
const Head = extern struct {
    /// Of all that follows.
    sum: [32]u8 = undefined,
    key: [32]u8,
    count: u64,
    /// Bytes of `Uses` in JSON, which come first.
    uses: u64,
};

pub const Settled = struct {
    io: Io,
    home: S,
    slot: u16,
    key: [32]u8,

    /// `base` is the key of the library's names, and `by` the compiler. Files and what the library's own scripts left are
    /// not part of the key, but in the record.
    pub fn of(io: Io, home: S, base: [32]u8, by: [32]u8, ready: *const project.Ready, dir: S, file: ?S) Settled {
        const plan = &ready.plan;
        var name = Hash.init(.{});
        for ([_]S{ dir, file orelse "" }) |s| text(&name, s);
        var first: [32]u8 = undefined;
        name.final(&first);
        var h = Hash.init(.{});
        for ([_]S{ "settled check 2", &base, &by, &first, if (plan.printed) |p| p.dir else "" }) |s| text(&h, s);
        for (ready.keys, plan.needed) |*key, needed| text(&h, if (needed) key else "");
        // What a macro answers follows from its program, its tokens and the files that the record has.
        if (plan.macros) |m| for ([_]?*const @TypeOf(m.*){ m, if (m.own) |own| own.macros else null }) |given| {
            const macros = given orelse continue;
            text(&h, macros.tools);
            for (macros.ids) |*id| text(&h, if (id.*) |*x| x else "");
        };
        var key: [32]u8 = undefined;
        h.final(&key);
        return .{ .io = io, .home = home, .slot = std.mem.readInt(u16, first[0..2], .little) % slots, .key = key };
    }

    fn text(h: *Hash, s: S) void {
        h.update(std.mem.asBytes(&@as(u64, s.len)));
        h.update(s);
    }

    fn path(s: Settled, a: A) !S {
        return std.fmt.allocPrint(a, "{s}/.blaze/store/settled-1/{x:0>3}", .{ s.home, s.slot });
    }

    /// Whether the check with this key found nothing, and none of its files changed since. `corpus` has the outputs of
    /// the library's scripts.
    pub fn holds(s: Settled, a: A, corpus: S, team: Team) !bool {
        const bytes = Io.Dir.cwd().readFileAlloc(s.io, try s.path(a), a, .limited(256 << 20)) catch |err| return if (err == error.FileNotFound) false else err;
        if (bytes.len < @sizeOf(Head)) return false;
        const head = std.mem.bytesToValue(Head, bytes[0..@sizeOf(Head)]);
        if (!std.mem.eql(u8, &head.key, &s.key) or !std.mem.eql(u8, &head.sum, &sum(bytes[32..]))) return false;
        const Row = struct { file: S, is: ?Identity };
        const rows = try a.alloc(Row, std.math.cast(usize, head.count) orelse return error.CorruptCheckRecord);
        if (head.uses > bytes.len - @sizeOf(Head)) return error.CorruptCheckRecord;
        var at: usize = @sizeOf(Head) + @as(usize, @intCast(head.uses));
        const uses = std.json.parseFromSliceLeaky(Uses, a, bytes[@sizeOf(Head)..at], .{}) catch return error.CorruptCheckRecord;
        if (!try uses.current(a, s.io, corpus)) return false;
        for (rows) |*row| {
            const end = std.mem.findScalarPos(u8, bytes, at, 0) orelse return error.CorruptCheckRecord;
            if (bytes.len - end < 2 + @sizeOf(Identity)) return error.CorruptCheckRecord;
            row.* = .{ .file = bytes[at..end], .is = if (bytes[end + 1] == 0) null else std.mem.bytesToValue(Identity, bytes[end + 2 ..][0..@sizeOf(Identity)]) };
            at = end + 2 + @sizeOf(Identity);
        }
        if (at != bytes.len) return error.CorruptCheckRecord;
        const Looking = struct {
            io: Io,
            rows: []const Row,
            changed: *std.atomic.Value(bool),
            fn one(x: @This(), _: usize, i: usize) void {
                if (x.changed.load(.monotonic)) return;
                if (!files.Witness.holds(x.io, x.rows[i].file, x.rows[i].is)) x.changed.store(true, .monotonic);
            }
        };
        var changed: std.atomic.Value(bool) = .init(false);
        team.each(rows.len, Looking{ .io = s.io, .rows = rows, .changed = &changed }, Looking.one);
        return !changed.load(.monotonic);
    }

    /// Only for a check that found and skipped nothing.
    pub fn keep(s: Settled, a: A, uses: Uses, w: *const files.Witness) !void {
        if (w.unsure) return;
        var out: std.ArrayList(u8) = .empty;
        const library = try std.json.Stringify.valueAlloc(a, uses, .{});
        try out.appendSlice(a, std.mem.asBytes(&Head{ .key = s.key, .count = w.files.count(), .uses = library.len }));
        try out.appendSlice(a, library);
        for (w.files.keys(), w.files.values()) |file, is| {
            try out.appendSlice(a, file);
            try out.appendSlice(a, &.{ 0, @intFromBool(is != null) });
            try out.appendSlice(a, std.mem.asBytes(&(is orelse std.mem.zeroes(Identity))));
        }
        out.items[0..32].* = sum(out.items[32..]);
        try publication.write(s.io, Io.Dir.cwd(), try s.path(a), &.{out.items}, .{ .kind = .private, .make_path = true });
    }

    fn sum(bytes: S) [32]u8 {
        var out: [32]u8 = undefined;
        Hash.hash(bytes, &out, .{});
        return out;
    }
};

test "rust.check a package is settled until a file that its check read or missed changes" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.createDirPath(t.io, "dep/src/part");
    const Write = struct { S, S };
    const all = [_]Write{
        .{ "app/Cargo.toml", "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='../dep'}\n" },
        .{ "dep/Cargo.toml", "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n" },
        .{ "app/src/main.rs", "fn main() { dep::f() }" },
        .{ "dep/src/lib.rs", "mod part; pub fn f() {}" },
        .{ "dep/src/part/mod.rs", "" },
    };
    for (all) |f| try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
    // Each case starts from a record of the state before it.
    for ([_]struct { write: ?Write = null, delete: ?S = null, base: u8 = 0, asked: bool = false, settled: bool = false }{
        .{ .settled = true },
        .{ .write = .{ "app/src/main.rs", "fn main() { dep::f(); }" } },
        // As long as before.
        .{ .write = .{ "dep/src/lib.rs", "mod part; pub fn g() {}" } },
        .{ .write = .{ "dep/src/part.rs", "" } },
        .{ .delete = "dep/src/part/mod.rs" },
        .{ .write = .{ "dep/Cargo.toml", "[package]\nname='dep'\nversion='1.0.1'\nedition='2021'\n" } },
        .{ .base = 1 },
        // Nothing says any more whether the library's script still has the same program.
        .{ .asked = true },
        // Nothing reads it.
        .{ .write = .{ "dep/src/other.rs", "" }, .settled = true },
    }, 0..) |case, i| {
        errdefer std.debug.print("case {d}\n", .{i});
        var cache = try project.registry(a, t.io);
        const dir = try std.fs.path.join(a, &.{ root, "app" });
        const o: project.Options = .{ .dir = dir, .backing = t.allocator, .goal = .targets };
        const before: project.Ready = try .of(a, &cache, null, o);
        const uses: Uses = if (case.asked) .{ .programs = &.{.{ .id = @splat(200), .by = .{ .native = @splat(1) } }} } else .{};
        var witness: files.Witness = .{ .a = a, .io = t.io };
        var opened = try before.open(a, null, t.io, o, &witness);
        opened.release();
        try (Settled.of(t.io, root, @splat(0), @splat(0), &before, dir, null)).keep(a, uses, &witness);
        if (case.write) |f| try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
        if (case.delete) |f| try tmp.dir.deleteFile(t.io, f);
        cache = try project.registry(a, t.io);
        // It has no store.
        const corpus = root;
        const after: project.Ready = try .of(a, &cache, null, o);
        const now: Settled = .of(t.io, root, @splat(case.base), @splat(0), &after, dir, null);
        try t.expectEqual(case.settled, try now.holds(a, corpus, .{}));
        if (!case.settled) continue;
        // Every byte counts, and so does every length of a write that stopped early.
        const file = try now.path(a);
        const whole = try Io.Dir.cwd().readFileAlloc(t.io, file, a, .unlimited);
        for (0..whole.len) |n| {
            try Io.Dir.cwd().writeFile(t.io, .{ .sub_path = file, .data = whole[0..n] });
            try t.expect(!try now.holds(a, corpus, .{}));
            const wrong = try a.dupe(u8, whole);
            wrong[n] ^= 1;
            try Io.Dir.cwd().writeFile(t.io, .{ .sub_path = file, .data = wrong });
            try t.expect(!try now.holds(a, corpus, .{}));
        }
    }
}
