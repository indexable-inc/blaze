//! Where the instances of a program's own crates lie between two builds: see `rust/kept.zig`. One file for each
//! program, among a fixed number that programs share, so they need no cleaning. One that finds another's starts from
//! nothing.
const std = @import("std");
const session = @import("../rust/session.zig");
const reuse = @import("../rust/reuse.zig");
const names = @import("../rust/names/crate.zig");
const mono = @import("../rust/mono/mod.zig");
const publication = @import("../store/publication.zig");
const add = @import("../store/file_hash.zig").add;
const number = @import("../store/file_hash.zig").number;
const Kept = @import("../rust/kept.zig").Kept;
const Reads = @import("../rust/types/reads.zig").Reads;
const Team = @import("../fast/team.zig").Team;
const verdicts = @import("verdicts.zig");
const sources = @import("sources");
const Io = std.Io;
const A = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;
const fmt = std.fmt;
const mem = std.mem;

/// For the programs of one build, one after the other.
pub const Shelf = struct {
    /// Holds facts, shared records and their read lanes across the programs of one build.
    a: A,
    io: Io,
    home: []const u8,
    own: *const verdicts.Own,
    /// False for a single-program build, which has no later program to share with.
    share: bool = true,
    /// Of the check, then of the programs before: who made an answer says what it was made from.
    past: ?reuse.Past = null,
    /// Geometrically growing backing storage for `past.lanes` so repeated publication stays linear.
    lanes: std.ArrayList(*const Reads) = .empty,
    shared: Kept.Shared = .{},

    const slots = 1 << 8;

    pub const Shared = struct {
        path: []const u8,
        key: verdicts.Key,
        limit: usize,
    };

    pub const Place = struct {
        shelf: *Shelf,
        path: []const u8,
        shared: ?Shared = null,
        kept: *Kept,
        private_crate: ?u32,
    };

    fn probeShared(
        io: Io,
        path: []const u8,
        db: *const session.Database,
        facts: *const @import("../rust/facts.zig").Facts,
        key: verdicts.Key,
        limit: usize,
    ) Io.Cancelable!?usize {
        const file = Io.Dir.cwd().openFile(io, path, .{}) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
        defer file.close(io);
        const stat = file.stat(io) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
        if (stat.kind != .file) return null;
        const file_size = std.math.cast(usize, stat.size) orelse return null;
        var front_buf: [Kept.header_probe_size]u8 align(16) = undefined;
        const got_front = file.readPositionalAll(io, &front_buf, 0) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
        if (got_front < front_buf.len) return null;
        const front = Kept.probeSharedFront(db, facts, key, limit, file_size, &front_buf) orelse return null;
        var body_buf: [Kept.body_probe_size]u8 align(8) = undefined;
        const got_body = file.readPositionalAll(io, &body_buf, front.body_offset) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
        if (got_body < body_buf.len) return null;
        if (!Kept.probeSharedBody(front.world_key, file_size - front.body_offset, &body_buf)) return null;
        return front.units;
    }

    fn sharedTarget(
        s: *const Shelf,
        scratch: A,
        db: *const session.Database,
        root: *const names.Crate,
        product: *const mono.Product,
        sp: verdicts.Own.Shared,
        panic_mode: anytype,
        root_overflow: bool,
    ) !?Shared {
        if (@backingInt(root.options.id) < sp.end) return null;
        var sh = Blake3.init(.{});
        sh.update("shared instances 1");
        sh.update(&sp.name);
        sh.update(if (product.target) |t| @tagName(t) else "");
        sh.update(&.{
            @backingInt(panic_mode),
            @intFromBool(db.obligations),
            @intFromBool(db.quotes),
            @intFromBool(root_overflow),
            @intFromBool(root.options.ub_checks),
        });
        var shared_name: verdicts.Key = undefined;
        sh.final(&shared_name);
        sh = .init(.{});
        sh.update(&shared_name);
        sh.update(&sources.instances);
        sh.update(&sp.key);
        var shared_key: verdicts.Key = undefined;
        sh.final(&shared_key);
        const shared_path = try fmt.allocPrint(
            scratch,
            "{s}/.blaze/store/instances-1/lib-{x:0>2}",
            .{ s.home, shared_name[0] },
        );
        return .{ .path = shared_path, .key = shared_key, .limit = sp.end };
    }

    /// Null where nobody says what the package is made from.
    /// `scratch` is the per-program arena; anything that survives `close` lives in `s.a`.
    pub fn open(
        s: *Shelf,
        scratch: A,
        backing: A,
        db: *session.Database,
        root: *const names.Crate,
        product: *const mono.Product,
        team: Team,
        private_crate: ?u32,
    ) !?Place {
        const from = s.own.place orelse return null;
        // Who is the last reader of a body frees it, so its instances are made one by one.
        if (db.passing) |p| if (p.until == .readers) return null;
        var h = Blake3.init(.{});
        h.update("instances 2");
        h.update(&from.name);
        add(&h, root.options.name);
        number(&h, @backingInt(root.options.id));
        h.update(if (product.target) |t| @tagName(t) else "");
        const root_overflow = root.options.edition.isBlaze() or root.options.overflow;
        const panic_mode = try root.options.panics();
        h.update(&.{
            @backingInt(panic_mode),
            @intFromBool(db.obligations),
            @intFromBool(root_overflow),
            @intFromBool(root.options.ub_checks),
        });
        var name: verdicts.Key = undefined;
        h.final(&name);
        h = .init(.{});
        h.update(&name);
        h.update(&sources.instances);
        h.update(&from.key);
        var key: verdicts.Key = undefined;
        h.final(&key);
        const path = try fmt.allocPrint(scratch, "{s}/.blaze/store/instances-1/{x:0>2}", .{ s.home, name[0] });
        comptime std.debug.assert(slots == 1 << 8);
        const bytes: []align(16) const u8 = try publication.read(s.io, Io.Dir.cwd(), path, scratch, .@"16") orelse &.{};
        if (s.past == null) {
            s.past = s.own.past orelse .{ .key = from.key };
            if (s.past.?.lanes.len != 0) {
                try s.lanes.appendSlice(s.a, s.past.?.lanes);
                s.past.?.lanes = s.lanes.items;
            }
        }
        if (s.past.?.facts == null) {
            s.past.?.facts = try @import("../rust/facts.zig").Facts.read(s.a, backing, db, team);
        }
        const shared_info: ?Shared = if (from.shared) |sp|
            try s.sharedTarget(scratch, db, root, product, sp, panic_mode, root_overflow)
        else
            null;
        var seed: ?Kept.Seed = null;
        if (shared_info) |sh| {
            if (!Kept.matches(db, &s.past.?.facts.?, key, bytes)) {
                const shared_bytes: []align(16) const u8 =
                    try publication.read(s.io, Io.Dir.cwd(), sh.path, scratch, .@"16") orelse &.{};
                if (shared_bytes.len != 0) {
                    seed = .{ .key = sh.key, .bytes = shared_bytes, .limit = sh.limit };
                }
            }
        }
        const kept = try Kept.openWithSeed(scratch, backing, db, &s.past.?, key, bytes, seed, team);
        if (s.share) s.shared.join(kept, .{
            .target = product.target,
            .panic = panic_mode,
            .code = true,
            .obligations = db.obligations,
            .overflow = root_overflow,
            .ub_checks = root.options.ub_checks,
        });
        return .{ .shelf = s, .path = path, .shared = shared_info, .kept = kept, .private_crate = private_crate };
    }

    /// After the program is linked, or was refused.
    pub fn close(p: Place, scratch: A, whole: bool) !void {
        const s = p.shelf;
        defer p.kept.close();
        _ = try p.kept.finishLocal(scratch);
        if (!whole) return;
        if (s.share) try p.kept.publish(&s.shared, &s.past.?, &s.lanes, s.a, p.private_crate);
        if (p.shared) |sh| {
            const existing = if (p.kept.reuse.from_seed)
                p.kept.rows.count()
            else
                try probeShared(s.io, sh.path, p.kept.db, &p.kept.reuse.facts, sh.key, sh.limit);
            if (try p.kept.saveShared(scratch, sh.key, sh.limit, existing)) |shared_parts| {
                try publication.write(s.io, Io.Dir.cwd(), sh.path, shared_parts, .{
                    .kind = .private,
                    .make_path = true,
                });
            }
        }
        const parts = try p.kept.save(scratch) orelse return;
        try publication.write(s.io, Io.Dir.cwd(), p.path, parts, .{ .kind = .private, .make_path = true });
    }
};

test "project.instances shared library prefix reuses instances-1 across binaries with sound invalidation" {
    const t = std.testing;
    const check = @import("../rust/check.zig");
    const ids = @import("../rust/ids.zig");
    const work = @import("../fast/work_pool.zig");
    const Unit = @import("../rust/package/mod.zig").Unit;

    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var fresh_tmp = t.tmpDir(.{});
    defer fresh_tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const base_src = @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {}
        \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const lib_v1 =
        \\#![feature(intrinsics, rustc_attrs)]
        \\#[rustc_intrinsic] const fn overflow_checks() -> bool;
        \\pub trait Score { fn score(&self) -> i32; }
        \\pub struct Boxed { pub v: i32 }
        \\impl Score for Boxed { fn score(&self) -> i32 { self.v + 5 } }
        \\pub fn lib_one(x: i32) -> i32 { x + 1 }
        \\pub fn lib_two(x: i32) -> i32 { x + 2 }
        \\pub fn lib_three(x: i32) -> i32 { x + 3 }
        \\pub fn lib_id<T>(v: T) -> T { v }
        \\pub fn lib_score<T: Score>(v: T) -> i32 { v.score() }
        \\#[rustc_inherit_overflow_checks]
        \\pub fn lib_add(x: i32, y: i32) -> i32 { if overflow_checks() { 100 } else { 1 } }
    ;
    const lib_v2 =
        \\#![feature(intrinsics, rustc_attrs)]
        \\#[rustc_intrinsic] const fn overflow_checks() -> bool;
        \\pub trait Score { fn score(&self) -> i32; }
        \\pub struct Boxed { pub v: i32 }
        \\impl Score for Boxed { fn score(&self) -> i32 { self.v + 5 } }
        \\pub fn lib_one(x: i32) -> i32 { x + 1 }
        \\pub fn lib_two(x: i32) -> i32 { x + 200 }
        \\pub fn lib_three(x: i32) -> i32 { x + 3 }
        \\pub fn lib_id<T>(v: T) -> T { v }
        \\pub fn lib_score<T: Score>(v: T) -> i32 { v.score() }
        \\#[rustc_inherit_overflow_checks]
        \\pub fn lib_add(x: i32, y: i32) -> i32 { if overflow_checks() { 100 } else { 1 } }
    ;
    const State = struct {
        threadlocal var lib: []const u8 = "";
        threadlocal var bin: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "base")) return base_src;
            if (mem.endsWith(u8, file, "src/lib.rs")) return lib;
            return bin;
        }
    };

    const BuildResult = struct {
        code: []const u8,
        checked_lib: usize,
        made_lib: usize,
        taken_lib: usize,
        made_bin: usize,
        from_seed: bool,
    };

    const Run = struct {
        fn build(
            out_a: A,
            io: Io,
            pool: *work.WorkPool,
            home: []const u8,
            bin_name: []const u8,
            lib_src: []const u8,
            bin_src: []const u8,
            overflow: bool,
        ) !BuildResult {
            var m_arena = std.heap.ArenaAllocator.init(t.allocator);
            defer m_arena.deinit();
            const m = m_arena.allocator();

            var base_s = try session.Session.init(m, &.{});
            const base_c = try base_s.add(.{
                .symbols = base_s.symbols,
                .id = @fromBackingInt(0),
                .name = "base",
                .file = "base",
                .read = State.read,
                .edition = .rust2024,
            });
            var base_db = try base_s.queries(@intCast(pool.threadCount()));
            var base_q = base_db.worker(m, 0);
            try base_q.buildIndex();

            const bin_path = try fmt.allocPrint(m, "src/bin/{s}.rs", .{bin_name});
            const lib_unit: Unit = .{
                .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
                .primary = true,
                .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
                .crate_name = "demo",
                .root = "/ws/src/lib.rs",
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = false,
            };
            var bin_unit = lib_unit;
            bin_unit.target = .{ .kind = .bin, .name = bin_name, .path = bin_path };
            bin_unit.crate_name = bin_name;
            bin_unit.root = try fmt.allocPrint(m, "/ws/{s}", .{bin_path});
            bin_unit.cfgs = if (overflow) &.{"overflow_checks"} else &.{};
            bin_unit.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
            const units = [_]Unit{ lib_unit, bin_unit };

            var plan = try session.Plan.init(m, &units, &.{1});
            plan.printed = .{ .dir = "/ws", .as = "" };
            State.lib = lib_src;
            State.bin = bin_src;
            var front = try session.Session.init(m, &.{base_c});
            front.base = &base_db;
            var roots: std.ArrayList(check.Root) = .empty;
            while (try plan.next(&front, State.read)) |c| try roots.append(m, .{ .crate = c });
            var db = try front.queries(@intCast(pool.threadCount()));
            const at: verdicts.At = .{ .home = home, .base = @splat(11) };
            var own: verdicts.Own = .{};
            const report = try verdicts.judge(
                m,
                t.allocator,
                io,
                &db,
                roots.items,
                &plan,
                at,
                &own,
                .{ .pool = pool },
                .graph,
                null,
                null,
            );
            if (report.status() != 0) {
                for (report.faults) |f| {
                    std.debug.print("instances test fault ({s}): {t} {s}\n", .{ bin_name, f.cause, f.reason });
                }
            }
            try t.expectEqual(0, report.status());
            var checked_lib: usize = 0;
            if (own.past) |past| {
                for (past.bodies) |d| {
                    const c = db.crates.unkept[d.crate];
                    if (c.column(d, .parent) != ids.Def.none and d.crate == 1) checked_lib += 1;
                }
            }

            var shelf: Shelf = .{ .a = m, .io = io, .home = home, .own = &own, .share = false };
            const root = plan.built[1].?;
            var product: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            };
            const place = (try shelf.open(m, t.allocator, &db, root, &product, .{ .pool = pool }, null)).?;
            product.kept = try place.kept.keeper();
            try mono.fromDatabase(m, &db, root, pool, &product, null);
            const from_seed = place.kept.reuse.from_seed;
            var made_lib: usize = 0;
            var taken_lib: usize = 0;
            var made_bin: usize = 0;
            for (place.kept.used.items) |x| {
                const d = db.types.get(x.key).fn_def.def;
                if (d.crate == 1) {
                    if (x.from == .made) made_lib += 1 else taken_lib += 1;
                } else if (d.crate == 2 and x.from == .made) {
                    made_bin += 1;
                }
            }
            try Shelf.close(place, m, true);
            const code = (try @import("../codegen/x86_64.zig").compileModule(m, &product.module, .native)).bytes.items;
            return .{
                .code = try out_a.dupe(u8, code),
                .checked_lib = checked_lib,
                .made_lib = made_lib,
                .taken_lib = taken_lib,
                .made_bin = made_bin,
                .from_seed = from_seed,
            };
        }
    };

    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const fresh_home = try fresh_tmp.dir.realPathFileAlloc(t.io, ".", a);

    // bin_a also instantiates demo::lib_id::<BinAOnly> to verify target-private generic args are excluded from lib-*.
    const bin_a_src =
        \\#![no_main]
        \\struct BinAOnly(i32);
        \\pub fn start(x: i32) -> i32 {
        \\    let local = demo::lib_id(BinAOnly(x));
        \\    demo::lib_one(local.0) + demo::lib_two(x) + demo::lib_three(x) +
        \\        demo::lib_score(demo::Boxed { v: x }) + demo::lib_add(x, 1)
        \\}
    ;
    const bin_b_src =
        \\#![no_main]
        \\fn helper_b(x: i32) -> i32 { x + 7 }
        \\pub fn start(x: i32) -> i32 {
        \\    demo::lib_one(x) + demo::lib_two(x) + demo::lib_three(x) +
        \\        demo::lib_score(demo::Boxed { v: x }) + demo::lib_add(x, 1) + helper_b(x)
        \\}
    ;
    const bin_small_src =
        \\#![no_main]
        \\pub fn start(x: i32) -> i32 { demo::lib_one(x) }
    ;
    const bin_impl_src =
        \\#![no_main]
        \\struct LocalItem(i32);
        \\impl demo::Score for LocalItem { fn score(&self) -> i32 { self.0 + 99 } }
        \\pub fn start(x: i32) -> i32 {
        \\    demo::lib_one(x) + demo::lib_score(demo::Boxed { v: x }) + demo::lib_score(LocalItem(x))
        \\}
    ;

    // 1. Cold build of bin_a populates shared checked-bodies-1 and shared instances-1.
    const res_a = try Run.build(a, t.io, lease.pool, home, "bin_a", lib_v1, bin_a_src, false);
    try t.expectEqual(@as(usize, 0), res_a.taken_lib);
    try t.expect(res_a.made_lib >= 5);

    // 2. Switching to bin_b (no edits) reuses 100% of shared library checked bodies & instances.
    const res_b = try Run.build(a, t.io, lease.pool, home, "bin_b", lib_v1, bin_b_src, false);
    const fresh_b = try Run.build(a, t.io, lease.pool, fresh_home, "bin_b", lib_v1, bin_b_src, false);
    try t.expect(res_b.from_seed);
    try t.expectEqual(@as(usize, 0), res_b.checked_lib);
    try t.expectEqual(@as(usize, 0), res_b.made_lib);
    try t.expect(res_b.taken_lib >= 5);
    try t.expectEqual(@as(usize, 2), res_b.made_bin);
    try t.expectEqualSlices(u8, fresh_b.code, res_b.code);

    // 3. Smaller bin_small must NOT clobber the larger shared instances-1 cache.
    const res_small = try Run.build(a, t.io, lease.pool, home, "bin_small", lib_v1, bin_small_src, false);
    try t.expect(res_small.from_seed);
    try t.expectEqual(@as(usize, 0), res_small.made_lib);
    const res_c = try Run.build(a, t.io, lease.pool, home, "bin_c", lib_v1, bin_b_src, false);
    try t.expect(res_c.from_seed);
    try t.expectEqual(@as(usize, 0), res_c.made_lib);
    try t.expect(res_c.taken_lib >= 5);

    // 4. Soundness: 1-line edit in demo::lib_two invalidates ONLY lib_two (not lib_one/lib_three/score/add).
    const res_edit = try Run.build(a, t.io, lease.pool, home, "bin_edit", lib_v2, bin_b_src, false);
    const fresh_edit = try Run.build(a, t.io, lease.pool, fresh_home, "bin_edit", lib_v2, bin_b_src, false);
    try t.expect(res_edit.from_seed);
    try t.expectEqual(@as(usize, 1), res_edit.checked_lib);
    try t.expectEqual(@as(usize, 1), res_edit.made_lib);
    try t.expect(res_edit.taken_lib >= 4);
    try t.expectEqualSlices(u8, fresh_edit.code, res_edit.code);

    // 5. Soundness: leaf target adding a trait impl produces bit-identical output to a fresh build.
    const res_impl = try Run.build(a, t.io, lease.pool, home, "bin_impl", lib_v1, bin_impl_src, false);
    const fresh_impl = try Run.build(a, t.io, lease.pool, fresh_home, "bin_impl", lib_v1, bin_impl_src, false);
    try t.expect(res_impl.from_seed);
    try t.expectEqualSlices(u8, fresh_impl.code, res_impl.code);

    // 6. Soundness: different overflow_checks isolates shared instances-1 and matches fresh overflow build.
    const bin_ovf_src = "#![no_main] pub fn start(x: i32) -> i32 { demo::lib_add(x, 1) }";
    const res_ovf = try Run.build(a, t.io, lease.pool, home, "bin_ovf", lib_v1, bin_ovf_src, true);
    const fresh_ovf = try Run.build(a, t.io, lease.pool, fresh_home, "bin_ovf", lib_v1, bin_ovf_src, true);
    const fresh_no_ovf = try Run.build(a, t.io, lease.pool, fresh_home, "bin_no_ovf", lib_v1, bin_ovf_src, false);
    try t.expect(!res_ovf.from_seed);
    try t.expectEqual(@as(usize, 0), res_ovf.taken_lib);
    try t.expectEqualSlices(u8, fresh_ovf.code, res_ovf.code);
    try t.expect(!mem.eql(u8, fresh_no_ovf.code, fresh_ovf.code));
}
