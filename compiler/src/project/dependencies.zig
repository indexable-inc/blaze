//! The published packages below a package, with their names and all that was found out about them, in two files that
//! the next check maps. As for the library, the names have an image of their own, on which the answers lie. Both lie
//! above the library: their terms and symbols are those of the library's image, which has to be one of the same row
//! (`library_image.Root.row`). Nothing above can change an answer here, because the answers are computed by a database
//! that does not know what is above. Only published packages: their unpacked sources never change, so their directory
//! stands for them.
const std = @import("std");
const Arena = @import("../fast/arena.zig");
const heap_image = @import("../store/heap_image.zig");
const dense = @import("../store/dense.zig");
const session = @import("../rust/session.zig");
const library_names = @import("library_names.zig");
const library_image = @import("library_image.zig");
const files = @import("files.zig");
const verdicts = @import("verdicts.zig");
const Library = @import("library.zig").Library;
const Bodies = @import("bodies.zig").Bodies;
const Global = @import("../rust/types/ty.zig").Global;
const Crate = @import("../rust/names/crate.zig").Crate;
const below = @import("../rust/paths.zig").below;
const stored = @import("../rust/body/mod.zig").stored;
const Team = @import("../fast/team.zig").Team;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const sources = @import("sources");
const Place = library_names.Place;
const A = std.mem.Allocator;
const S = []const u8;
const Hash = std.crypto.hash.Blake3;
const fs = std.fs;
const heap = std.heap;

/// The names of these crates, which are written as soon as they are read. The memory that reading takes is gone then.
const Names = struct {
    crates: []const *const Crate,
    /// The last number in the row of the library that has their symbols.
    on: u64,
    /// `verdicts.content` of each.
    contents: []const verdicts.Key,
};
pub const NamesImage = heap_image.Image(Names, sources.names_errors || library_names.usual_errors, 2);

/// All that was found out about them, on their names.
pub const Root = struct {
    global: *Global,
    db: *session.Database,
    /// As in `Names`, for terms.
    on: u64,
};
pub const Image = heap_image.Image(Root, sources.library_errors || library_names.usual_errors, 3);

pub const Dependencies = struct {
    db: *session.Database,
    /// Of the names.
    below: Place,
    /// Null where the crates are in `Library.strays`.
    names: ?NamesImage,
    image: ?Image = null,
    /// Why there is an image, and it was not used.
    refused: ?anyerror = null,
    /// False where a later run can read more of a crate: a script or a macro is missing.
    whole: bool,
    /// By unit of the plan, of the crates in `db`.
    contents: []const ?verdicts.Key,
    /// The checked bodies and graphs of these crates.
    bodies: Bodies,
    team: Team,

    /// Gives `plan` the crates of its published packages and puts `front` on them. Null where there are none, or
    /// where one has an impl that nobody can place: the program that uses it reports that.
    pub fn put(
        a: A,
        backing: A,
        l: *Library,
        plan: *session.Plan,
        keys: []const session.Key,
        front: *session.Session,
        published: S,
        reader: files.Reader,
        pool: *WorkPool,
    ) !?Dependencies {
        var place = l.place orelse return null;
        if (l.names == null) return null;
        const part = try a.alloc(bool, plan.units.len);
        var count: usize = 0;
        for (plan.units, plan.needed, part, 0..) |unit, needed, *in, i| {
            in.* = needed and
                below(published, unit.package.dir) != null and
                (if (plan.printed) |p| below(p.dir, unit.package.dir) == null else true);
            for (unit.dependencies) |dep| in.* = in.* and dep.unit < i and part[dep.unit];
            count += @intFromBool(in.*);
        }
        if (count == 0) return null;
        place.kind = .below;
        place.key = key(place.key, plan, keys, part);
        const team: Team = .{ .pool = pool };
        // An earlier package of this process had the same ones. Their address is taken, so no image opens again.
        // Those that have no image were in its own memory.
        if (l.dependencies) |d| {
            if (d.names != null and std.mem.eql(u8, &d.below.key, &place.key)) {
                try give(d.db, a, l, plan, front, part);
                var again = d;
                again.team = team;
                return again;
            }
        }
        var out = (try read(a, backing, l, place, plan, front, reader, pool, part, count)) orelse return null;
        errdefer out.close();
        try give(out.db, a, l, plan, front, part);
        // The keys need the crates that `plan` has by now.
        out.bodies = try shelf(
            if (out.names != null) l.front.a else a,
            backing,
            l,
            plan,
            keys,
            part,
            out.contents,
            out.db,
            team,
        );
        return out;
    }

    /// All but `bodies`. Null where one has an impl that nobody can place.
    fn read(
        a: A,
        backing: A,
        l: *Library,
        place: Place,
        plan: *session.Plan,
        front: *session.Session,
        reader: files.Reader,
        pool: *WorkPool,
        part: []const bool,
        count: usize,
    ) !?Dependencies {
        // An image lives as long as the library, and so does what it learns.
        const long = l.front.a;
        const team: Team = .{ .pool = pool };
        const contents = try long.alloc(?verdicts.Key, part.len);
        @memset(contents, null);
        var out: Dependencies = .{
            .db = undefined,
            .below = place,
            .names = null,
            .whole = true,
            .contents = contents,
            .bodies = undefined,
            .team = team,
        };
        const first = l.front.crates.items.len;
        out.names = place.map(NamesImage, long) catch |err| none: {
            out.refused = err;
            break :none null;
        };
        if (out.names) |x| {
            if (l.image == null or std.mem.findScalar(u64, l.image.?.root.row, x.root.on) == null) {
                x.close();
                out.names = null;
            }
        }
        errdefer out.close();
        const lanes: u32 = @intCast(pool.threadCount());
        var crates: []const *const Crate = undefined;
        if (out.names == null) {
            try l.strays.ensureUnusedCapacity(long, 1);
            const memory = try backing.create(Arena);
            memory.* = .init(backing);
            // A package that is gone may have had them, so only the library knows when nobody reads them.
            l.strays.appendAssumeCapacity(memory);
            var made = front.*;
            made.a = memory.allocator();
            made.crates = try front.crates.clone(made.a);
            made.lane = .init(backing);
            defer made.lane.deinit();
            try files.some(plan, &made, reader, pool, part);
            made.lane.release();
            crates = made.crates.items[first..];
            const Hashing = struct {
                crates: []const *const Crate,
                out: []verdicts.Key,

                fn one(s: @This(), _: usize, i: usize) void {
                    s.out[i] = verdicts.content(s.crates[i]);
                }
            };
            const hashed = try made.a.alloc(verdicts.Key, crates.len);
            team.each(crates.len, Hashing{ .crates = crates, .out = hashed }, Hashing.one);
            spread(part, hashed, contents);
            for (crates) |c| {
                for (c.faults()) |f| {
                    if (f.code.state() == .gap) out.whole = false;
                }
            }
            // An image with this address is in use by another library of this process.
            if (out.refused) |err| {
                if (err == error.ImageAddressTaken) {
                    out.whole = false;
                }
            }
            if (out.whole) {
                const root: Names = .{ .crates = crates, .on = l.upcoming(place.io), .contents = hashed };
                if (place.swap(NamesImage, &l.strange, &.{l.names.?.memory}, long, backing, &root, 0)) |x| {
                    out.names = x;
                    memory.deinit();
                    backing.destroy(l.strays.pop().?);
                } else |err| {
                    out.refused = out.refused orelse err;
                    out.whole = false;
                }
            }
        }
        if (out.names) |x| {
            crates = x.root.crates;
            spread(part, x.root.contents, contents);
        }
        std.debug.assert(crates.len == count);
        if (out.names != null) out.image = out.load(long, backing, l) catch |err| none: {
            out.refused = err;
            break :none null;
        };
        if (out.image) |x| {
            out.db = x.root.db;
            return out;
        }
        // What comes above has a database and terms of its own.
        var own = try l.program(if (out.names != null) long else a, backing);
        defer own.lane.deinit();
        try own.crates.appendSlice(own.a, crates);
        const db = try own.a.create(session.Database);
        db.* = try own.queries(lanes);
        db.shared = true;
        out.db = db;
        var q = db.worker(own.a, 0);
        q.query_scratch = backing;
        defer stored.release(&q);
        const placed = if (q.buildIndex()) |_| q.faults.items.len == 0 else |err| switch (err) {
            error.Reported, error.Cycle => false,
            else => return err,
        };
        if (placed) return out;
        // The program has all crates in memory of its own then.
        for (part, plan.built) |in, *built| {
            if (in) {
                built.* = null;
            }
        }
        stored.dismiss(db);
        out.close();
        return null;
    }

    /// `some` has one for each unit of `part`, in their order.
    fn spread(part: []const bool, some: []const verdicts.Key, out: []?verdicts.Key) void {
        var at: usize = 0;
        for (part, out) |in, *to| {
            if (in) {
                to.* = some[at];
                at += 1;
            }
        }
        std.debug.assert(at == some.len);
    }

    /// Unmaps what it stands on.
    pub fn close(d: *Dependencies) void {
        if (d.image) |x| x.close();
        if (d.names) |x| x.close();
        d.image = null;
        d.names = null;
    }

    /// Where the answers on `names` lie. They point into it, so its bytes are part of their key.
    fn answers(d: *const Dependencies) Place {
        var h = Hash.init(.{});
        text(&h, "answers of dependencies 1");
        h.update(&d.below.key);
        h.update(dense.one(&d.names.?.identity()));
        var p = d.below;
        p.kind = .dependencies;
        h.final(&p.key);
        return p;
    }

    fn shelf(
        a: A,
        backing: A,
        l: *const Library,
        plan: *const session.Plan,
        keys: []const session.Key,
        part: []const bool,
        contents: []const ?verdicts.Key,
        db: *session.Database,
        team: Team,
    ) !Bodies {
        const place = l.place.?;
        const all = try verdicts.keys(
            a,
            plan,
            keys,
            .{ .home = place.home, .base = place.key, .contents = contents },
            team,
        );
        const first = l.db.?.crates.unkept.len;
        const own = try a.alloc(?verdicts.Key, db.crates.unkept.len - first);
        var at: usize = 0;
        for (part, all) |in, one| {
            if (in) {
                own[at] = one;
                at += 1;
            }
        }
        std.debug.assert(at == own.len);
        return .open(a, backing, place.io, place.home, db, first, place.key, own, team, null);
    }

    fn give(
        db: *session.Database,
        a: A,
        l: *const Library,
        plan: *session.Plan,
        front: *session.Session,
        part: []const bool,
    ) !void {
        const mapped = db.crates.unkept[l.db.?.crates.unkept.len..];
        var at: usize = 0;
        for (part, plan.built) |in, *built| {
            if (in) {
                try front.crates.append(a, mapped[at]);
                built.* = mapped[at];
                at += 1;
            }
        }
        front.base = db;
    }

    fn load(d: *const Dependencies, a: A, backing: A, l: *const Library) !?Image {
        const on = l.image orelse return null;
        const image = try d.answers().map(Image, a) orelse return null;
        const root = image.root;
        if (std.mem.findScalar(u64, on.root.row, root.on) == null) {
            image.close();
            return null;
        }
        const lower = l.db.?;
        root.global.mount(on.root.global);
        root.db.base = lower;
        root.db.index.base = &lower.index;
        root.db.scratch = backing;
        root.db.above = &@import("../rust/mono/mod.zig").above;
        return image;
    }

    /// Whether the next build gets more from a new image than from the one there is.
    pub fn grown(d: *const Dependencies) bool {
        return d.whole and (d.image == null or d.db.memo.bodies.load(.monotonic) != 0);
    }

    /// Everything is checked. What code needs of it is read from the files from now on.
    pub fn settle(d: *const Dependencies, backing: A) !void {
        if (!d.whole) return;
        _ = try d.bodies.settle(backing, d.team);
        try d.pruned(backing);
    }

    /// For the pauses of the check of a program on these. Null when nothing here can be written.
    pub fn relief(d: *const Dependencies, a: A, backing: A) !?Bodies.Relief {
        return if (d.whole) try .init(&d.bodies, a, backing, d.team) else null;
    }

    fn pruned(d: *const Dependencies, backing: A) !void {
        if (d.bodies.past.written.files == 0) return;
        d.bodies.past.written = .{};
        const time = std.Io.Clock.real.now(d.below.io).nanoseconds;
        _ = try Bodies.prune(
            d.below.io,
            d.bodies.dir,
            backing,
            time,
            time,
            try @import("../store/gc.zig").volume(d.below.io, d.bodies.dir),
            Bodies.room,
        );
    }

    /// `row` is that of the library, whose image has all terms and symbols by now.
    pub fn save(d: *const Dependencies, l: *const Library, strange: *?anyerror, backing: A, row: []const u64) !void {
        _ = try d.bodies.keep(backing, d.team);
        try d.pruned(backing);
        const root: Root = .{ .global = d.db.types.global, .db = d.db, .on = row[row.len - 1] };
        _ = try d.answers().save(
            Image,
            library_image.Above{ .bodies = false },
            strange,
            &.{ l.names.?.memory, d.names.?.memory },
            backing,
            &root,
            if (d.image) |x| x.memory.len else 0,
        );
    }
};

/// Of everything that the crates which `part` marks are made from. What the library is made of is in its row.
fn key(names: heap_image.Key, plan: *const session.Plan, keys: []const session.Key, part: []const bool) heap_image.Key {
    var h = Hash.init(.{});
    for ([_]S{
        "dependencies 4",
        &sources.library,
        &names,
        std.mem.asBytes(&@import("../fast/shape.zig").all(&.{ Names, Root })),
        std.mem.asBytes(&library_image.shaped),
    }) |s| {
        text(&h, s);
    }
    for (keys, part) |*unit, in| if (in) text(&h, unit);
    if (plan.macros) |m| {
        for ([_]?*const @TypeOf(m.*){ m, if (m.own) |own| own.macros else null }) |given| {
            const macros = given orelse continue;
            text(&h, macros.tools);
            for (part, 0..) |in, i| {
                if (in) text(&h, if (i < macros.ids.len) (if (macros.ids[i]) |*id| id else "") else "none");
            }
        }
    }
    var out: heap_image.Key = undefined;
    h.final(&out);
    return out;
}

fn text(h: *Hash, s: S) void {
    h.update(std.mem.asBytes(&@as(u64, s.len)));
    h.update(s);
}

test "rust.mono an image of the dependencies answers as they do" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const project = @import("package.zig");
    const graph = @import("../rust/package/mod.zig");
    const checker = @import("../rust/check.zig");
    const Uses = @import("replay.zig").Uses;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", arena.allocator());
    const core =
        \\#![feature(no_core,lang_items)] #![no_core] #[prelude_import] use prelude::rust_2021::*; pub mod prelude { pub mod rust_2021 { pub use crate::{Copy,Sized,Fn,FnMut,FnOnce}; } }
        \\#[lang="pointee_sized"] pub trait PointeeSized {} #[lang="meta_sized"] pub trait MetaSized: PointeeSized {} #[lang="sized"] pub trait Sized: MetaSized {}
        \\#[lang="copy"] pub trait Copy {} impl Copy for i32 {} impl<T> Copy for &T {} #[lang="tuple_trait"] pub trait Tuple {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] pub trait FnOnce<A:Tuple> { #[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self,a:A)->Self::Output; }
        \\#[lang="fn_mut"] #[rustc_paren_sugar] pub trait FnMut<A:Tuple>: FnOnce<A> { extern "rust-call" fn call_mut(&mut self,a:A)->Self::Output; }
        \\#[lang="fn"] #[rustc_paren_sugar] pub trait Fn<A:Tuple>: FnMut<A> { extern "rust-call" fn call(&self,a:A)->Self::Output; }
        \\pub struct Pair<A,B>(pub A,pub B); pub trait Read { fn read(&self)->i32; } impl Read for i32 { fn read(&self)->i32 { *self } } #[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const inner =
        "pub trait Shape { const SIDES:usize; type Of; fn of(&self)->Self::Of; } pub struct Square(pub i32); impl Shape for Square { const SIDES:usize=4; type Of=i32; fn of(&self)->i32 {self.0} } pub fn wrong()->i32 {true}";
    const outer =
        "pub use inner::{Shape,Square}; pub fn hidden(n:i32)->impl core::Read {n} pub fn with<F:Fn(i32)->i32>(f:F)->i32 {f(1)} pub fn both()->core::Pair<Square,i32> {core::Pair(Square(1),2)} pub fn area<T:Shape<Of=i32>>(x:&T)->i32 {x.of()} pub struct Row(pub [i32; <Square as Shape>::SIDES]);";
    const Step = struct { app: S, dep: S = outer, mapped: bool };
    const good =
        "use outer::*; use core::Read; struct Mine; impl Shape for Mine { const SIDES:usize=1; type Of=i32; fn of(&self)->i32 {with(|x| x)} } pub fn f()->i32 { let p=both(); let r=Row([1,2,3,4]); let _x=area(&p.0); let _y=area(&Mine); hidden(3).read() }";
    const steps = [_]Step{
        .{ .app = good, .mapped = false },
        .{ .app = good, .mapped = true },
        .{ .app = good ++ " fn g()->i32 {area(&1)}", .mapped = true },
        .{ .app = good ++ " fn g()->i32 {let p=both(); p.1} fn h(x:Row)->[i32;3] {x.0}", .mapped = true },
        .{
            .app = good ++
                " struct Twice<T>(T); impl<T:Shape<Of=i32>> Shape for Twice<T> { const SIDES:usize=2; type Of=i32; fn of(&self)->i32 {area(&self.0)} } fn g(p:&Twice<Mine>,q:&Twice<Square>)->i32 {area(p); area(q)} fn h(p:&Twice<i32>)->i32 {area(p)}",
            .mapped = true,
        },
        .{ .app = good, .dep = outer ++ " pub fn more(x:&'static i32)->&'static i32 {x}", .mapped = false },
        .{
            .app = good ++ " fn g(x:&i32)->&'static i32 {more(x)}",
            .dep = outer ++ " pub fn more(x:&'static i32)->&'static i32 {x}",
            .mapped = true,
        },
        .{ .app = good, .mapped = true },
    };
    const Maker = struct {
        dir: S,

        pub fn read(m: @This(), memory: A) !library_names.Read {
            var made = try @import("../rust/front.zig").Names.init(memory, &.{});
            const before = files.enter(.{ .io = t.io, .roots = &.{m.dir} });
            defer _ = files.enter(before);
            _ = try made.add(.{
                .id = @fromBackingInt(0),
                .symbols = made.symbols,
                .edition = .rust2021,
                .name = "core",
                .file = try fs.path.join(memory, &.{ m.dir, "lib.rs" }),
                .read = files.Reader.read,
            });
            return .{ .front = made, .plan = null };
        }

        pub fn current(_: @This(), _: Uses) !bool {
            return true;
        }
    };
    for ([_]S{ "core", "app/src", "src/inner-1.0.0/src", "home", "both" }) |dir| try tmp.dir.createDirPath(t.io, dir);
    const a = arena.allocator();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "src/inner-1.0.0/Cargo.toml",
        .data = "[package]\nname='inner'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "core/lib.rs", .data = core });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/inner-1.0.0/src/lib.rs", .data = inner });
    const pool = try WorkPool.init(t.allocator, t.io, 2);
    defer pool.deinit();
    for (steps, 0..) |step, n| {
        // A published package never changes, so another text is another version.
        const version: S = if (step.dep.len == outer.len) "outer" else "outer-2";
        try tmp.dir.createDirPath(t.io, try fs.path.join(a, &.{ "src", version, "src" }));
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fs.path.join(a, &.{ "src", version, "Cargo.toml" }),
            .data = "[package]\nname='outer'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ninner={path='../inner-1.0.0'}\n",
        });
        try tmp.dir.writeFile(t.io, .{
            .sub_path = try fs.path.join(a, &.{ "src", version, "src/lib.rs" }),
            .data = step.dep,
        });
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/Cargo.toml",
            .data = try std.mem.concat(
                a,
                u8,
                &.{
                    "[workspace]\n[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\nouter={path='../src/",
                    version,
                    "'}\n",
                },
            ),
        });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = step.app });
        var said: [2]S = undefined;
        for (&said, [_]bool{ false, true }) |*to, kept_apart| {
            var held = heap.ArenaAllocator.init(t.allocator);
            defer held.deinit();
            const mem = held.allocator();
            const dir = try fs.path.join(mem, &.{ root, "core" });
            const place: Place = try .of(mem, t.io, try fs.path.join(mem, &.{ root, "home" }), dir, .own, "");
            var l: Library = try .on(mem, mem, place, Maker{ .dir = dir }, 2);
            defer l.close();
            var cache: graph.Cache = .{
                .until = null,
                .a = mem,
                .io = t.io,
                .src_dir = try fs.path.join(mem, &.{ root, "src" }),
                .index_dir = root,
            };
            const options: project.Options = .{
                .dir = try fs.path.join(mem, &.{ root, "app" }),
                .goal = .targets,
                .backing = t.allocator,
                .pool = pool,
                .kept = if (kept_apart) .{ .library = &l, .published = cache.src_dir } else null,
            };
            {
                // A package whose memory is gone when the next one opens.
                var short = heap.ArenaAllocator.init(t.allocator);
                defer short.deinit();
                var first = try project.Package.open(short.allocator(), &l, &cache, null, options);
                first.release();
            }
            var p = try project.Package.open(mem, &l, &cache, null, options);
            defer p.release();
            var db = try p.front.queries(2);
            const team: Team = .{ .pool = pool };
            const at: verdicts.At = .{ .home = root, .base = place.key };
            const hashed = try verdicts.keys(mem, &p.plan, p.keys, at, team);
            var from = at;
            if (l.dependencies) |d| from.contents = d.contents;
            try t.expectEqualSlices(verdicts.Key, hashed, try verdicts.keys(mem, &p.plan, p.keys, from, team));
            const report = try checker.program(
                mem,
                t.allocator,
                &db,
                try p.crates(mem),
                .{ .pool = pool },
                null,
                .flow,
                null,
            );
            var out: std.Io.Writer.Allocating = .init(a);
            try @import("report.zig").write(mem, &out.writer, root, "app", report);
            to.* = out.written();
            if (kept_apart) {
                const d = l.dependencies orelse return error.NoDependencies;
                errdefer std.debug.print("step {d}: {?t} {?t}\n{s}\n", .{ n, d.refused, l.strange, to.* });
                try t.expect(d.refused == null and d.whole);
                try t.expectEqual(step.mapped, d.image != null);
                // Nothing is checked twice.
                if (n == 1) {
                    try t.expectEqual(0, d.db.memo.bodies.load(.monotonic) + l.db.?.memo.bodies.load(.monotonic));
                }
                _ = try l.keep(t.allocator);
            }
        }
        errdefer std.debug.print("step {d}\n", .{n});
        try t.expectEqualStrings(said[0], said[1]);
        try t.expect(std.mem.find(u8, said[0], "inner") != null);
    }
    // One process saves what is below each of two packages, and the next one maps both.
    for ([_]bool{ false, true }) |mapped| {
        var held = heap.ArenaAllocator.init(t.allocator);
        defer held.deinit();
        const mem = held.allocator();
        const dir = try fs.path.join(mem, &.{ root, "core" });
        const place: Place = try .of(mem, t.io, try fs.path.join(mem, &.{ root, "both" }), dir, .own, "");
        var l: Library = try .on(mem, mem, place, Maker{ .dir = dir }, 2);
        defer l.close();
        for ([_]S{ "outer", "outer-2" }) |version| {
            try tmp.dir.writeFile(t.io, .{
                .sub_path = "app/Cargo.toml",
                .data = try std.mem.concat(
                    mem,
                    u8,
                    &.{
                        "[workspace]\n[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\nouter={path='../src/",
                        version,
                        "'}\n",
                    },
                ),
            });
            var cache: graph.Cache = .{
                .until = null,
                .a = mem,
                .io = t.io,
                .src_dir = try fs.path.join(mem, &.{ root, "src" }),
                .index_dir = root,
            };
            var p = try project.Package.open(mem, &l, &cache, null, .{
                .dir = try fs.path.join(mem, &.{ root, "app" }),
                .goal = .targets,
                .backing = t.allocator,
                .pool = pool,
                .kept = .{ .library = &l, .published = cache.src_dir },
            });
            defer p.release();
            try t.expectEqual(mapped, l.dependencies.?.image != null);
            const size = try l.keep(t.allocator);
            try t.expectEqual(mapped, size == null);
            l.leave();
        }
    }
}
