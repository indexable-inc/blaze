//! The crates of the program itself, as the last whole check without a fault read them, in one file that the next check
//! maps. Edited bodies and new functions go into them (`names/splice.zig`), and nothing else of theirs is read again.
//! After any other edit they are read from their sources as if this file was not there.
//! It lies on the images of the library and of the dependencies and holds no terms, so only their files are in its key.
const std = @import("std");
const dense = @import("../store/dense.zig");
const heap_image = @import("../store/heap_image.zig");
const session = @import("../rust/session.zig");
const names = @import("../rust/names/crate.zig");
const check = @import("../rust/check.zig");
const reuse = @import("../rust/reuse.zig");
const verdicts = @import("verdicts.zig");
const splice = @import("../rust/names/splice.zig");
const library_names = @import("library_names.zig");
const library_image = @import("library_image.zig");
const files = @import("files.zig");
const Settled = @import("settled.zig").Settled;
const Library = @import("library.zig").Library;
const Scratch = @import("../rust/scratch.zig").Scratch;
const Global = @import("../rust/types/ty.zig").Global;
const sources = @import("sources");
const Place = library_names.Place;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const debug = std.debug;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;

/// A file that the check read, or did not find.
const File = struct { path: S, is: ?files.Witness.Identity };

pub const Root = struct {
    symbols: heap_image.Grown(names.Symbols),
    global: *Global,
    /// Nobody asked it anything. It knows where impls are.
    db: *session.Database,
    files: []const File,
    base: reuse.Base,
    written: splice.Written,
};
pub const Image = heap_image.Image(Root, sources.library_errors || library_names.usual_errors, 4);

/// So many bodies that differ from an image of `bodies` cost more than a new one: each edit asks for all of them again,
/// and a new one asks for all bodies once. A small image is soon made, but not for each of a few edits.
fn most(bodies: usize) usize {
    return @max(32, bodies / 4);
}

/// How many new methods the index has room for before it copies all.
const methods_ahead = 32;

pub const Program = struct {
    /// The key of the record of this check.
    key: [32]u8,
    /// What was edited since the last check without a fault. Null where nobody knows all of it: no image is used then.
    compared: ?Settled.Compared,
    witness: *files.Witness,
    db: ?*session.Database = null,
    image: ?Image = null,
    /// Why there is an image, and it was not used, though nothing is wrong with the program.
    refused: ?anyerror = null,
    own: verdicts.Own = .{},

    /// Nothing of the program is asked any more.
    pub fn close(p: *Program) void {
        if (p.image) |x| x.close();
        p.image = null;
    }

    /// Null where the libraries below change with this check.
    fn placeOf(p: *const Program, l: *const Library, lanes: usize) ?Place {
        var place = l.place orelse return null;
        const lower = l.image orelse return null;
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("program 1");
        h.update(&sources.library);
        h.update(&p.key);
        h.update(dense.one(&lower.identity()));
        const above: [2]u64 = if (l.dependencies) |d|
            .{ (d.names orelse return null).identity(), (d.image orelse return null).identity() }
        else
            @splat(0);
        h.update(dense.one(&above));
        h.update(dense.one(&@as(u64, lanes)));
        h.final(&place.key);
        place.kind = .program;
        return place;
    }

    /// Gives `plan` and `front` all crates that they still lack. False where those have to be read.
    pub fn put(
        p: *Program,
        a: A,
        backing: A,
        l: *const Library,
        plan: *session.Plan,
        front: *session.Session,
        reader: files.Reader,
        lanes: usize,
    ) !bool {
        const compared = p.compared orelse return false;
        const place = p.placeOf(l, lanes) orelse return false;
        const image = place.map(Image, a) catch |err| {
            p.refused = err;
            return false;
        } orelse return false;
        const symbols = front.symbols;
        const before = symbols.*;
        symbols.* = image.root.symbols.it.*;
        p.edit(compared, a, backing, image.root, plan, front, reader, lanes) catch |err| {
            symbols.* = before;
            image.close();
            if (err != error.NotSpliced) return err;
            return false;
        };
        p.image = image;
        p.db = image.root.db;
        return true;
    }

    fn edit(
        p: *Program,
        compared: Settled.Compared,
        a: A,
        backing: A,
        root: *Root,
        plan: *session.Plan,
        front: *session.Session,
        reader: files.Reader,
        lanes: usize,
    ) !void {
        const db = root.db;
        const lower = front.base.?;
        const own = db.crates.unkept[lower.crates.unkept.len..];
        var input_files: usize = 0;
        var compared_it = compared.files.valueIterator();
        while (compared_it.next()) |row| input_files += @intFromBool(!row.kind.isOutput());
        if (root.files.len != input_files) return error.NotSpliced;
        var texts: std.StringHashMapUnmanaged(S) = .empty;
        var witness: files.Witness = .{ .a = a, .io = reader.io };
        var again = reader;
        again.witness = &witness;
        for (root.files) |file| {
            const row = compared.files.get(file.path) orelse return error.NotSpliced;
            const is: ?files.Witness.Identity = if (row.kind == .missing) null else row.is;
            if (!compared.edited.contains(file.path) and std.meta.eql(is, file.is)) continue;
            if (!row.kind.editable()) return error.NotSpliced;
            // Whoever checks it reads it again and says why it cannot be read.
            const text = again.ofAny(a, file.path) catch |err|
                return if (err == error.OutOfMemory) err else error.NotSpliced;
            try texts.put(a, file.path, text);
        }
        var scratch: Scratch = .init(backing);
        defer scratch.deinit();
        db.scratch = backing;
        db.base = lower;
        db.index.base = &lower.index;
        db.above = &@import("../rust/mono/mod.zig").above;
        try db.memo.staff(@intCast(lanes));
        root.global.mount(lower.types.global);
        var edited: ArrayList(session.Def) = .empty;
        var added: ArrayList(session.Def) = .empty;
        var gone: ArrayList(session.Def) = .empty;
        var around: ArrayList(session.Def) = .empty;
        var found: usize = 0;
        const built = try a.dupe(?*const names.Crate, plan.built);
        const units = try a.alloc(usize, own.len);
        var at: usize = 0;
        for (built, plan.needed, 0..) |*to, needed, i| {
            if (needed and to.* == null) {
                if (at == own.len) return error.InvalidCrateOrder;
                to.* = own[at];
                units[at] = i;
                at += 1;
            }
        }
        if (at != own.len) return error.InvalidCrateOrder;
        if (texts.count() != 0) {
            for (own, units) |c, unit| {
                const crate = @constCast(c);
                var all: ArrayList(splice.File) = .empty;
                var it = crate.texts.iterator();
                while (it.next()) |e| {
                    if (texts.get(e.value_ptr.file)) |src| try all.append(a, .{ .buffer = e.key_ptr.*, .src = src });
                }
                if (all.items.len != 0) {
                    const out = try splice.into(
                        a,
                        &scratch,
                        crate,
                        own,
                        root.written,
                        try plan.answering(a, built, unit),
                        all.items,
                    );
                    found += all.items.len;
                    try edited.appendSlice(a, out.functions);
                    if (edited.items.len > most(root.base.bodies)) return error.NotSpliced;
                    for (out.gone) |d| db.definitions[db.offsets[d.crate] + d.index] = .none;
                    for (out.added) |d| {
                        if (d.index >= db.room(d.crate)) return error.NotSpliced;
                        db.definitions[db.offsets[d.crate] + d.index] = d;
                    }
                    try added.appendSlice(a, out.added);
                    try gone.appendSlice(a, out.gone);
                    try around.appendSlice(a, out.around);
                    for (out.nested) |d| {
                        if (c.row(d).kind != .constructor) {
                            _ = try db.places.getOrPutValue(a, .{ .crate = d.crate, .place = c.row(d).place }, d);
                        }
                    }
                }
            }
        }
        if (texts.count() != 0 and found == 0) return error.NotSpliced;
        var methods: ArrayList(@import("../rust/items/index.zig").New) = .empty;
        var new: std.AutoHashMapUnmanaged(session.Def, void) = .empty;
        for (added.items) |d| try new.put(a, d, {});
        for (added.items) |d| {
            const row = db.crates.unkept[d.crate].row(d);
            if (row.kind == .assoc_fn and !new.contains(row.parent)) {
                try methods.append(a, .{ .impl = row.parent, .item = d, .name = row.name });
            }
        }
        const named = try db.index.extend(a, methods.items) orelse return error.NotSpliced;
        const sought = try std.mem.concat(
            a,
            std.meta.Elem(@TypeOf(named)),
            &.{ named, try renewed(a, backing, db, gone.items, added.items) },
        );
        // Nothing fails from here on but for memory.
        for (root.files) |file| {
            if (!texts.contains(file.path)) {
                const row = compared.files.get(file.path).?;
                try p.witness.files.put(p.witness.a, file.path, if (row.kind == .missing) null else row.is);
            }
        }
        for (witness.files.keys(), witness.files.values()) |file, is| try p.witness.files.put(p.witness.a, file, is);
        @memcpy(plan.built, built);
        try front.crates.appendSlice(front.a, own);
        front.global = root.global;
        p.own.edit = .{
            .base = &root.base,
            .edited = edited.items,
            .added = added.items,
            .gone = gone.items,
            .around = around.items,
            .sought = sought,
        };
    }

    /// What the index says else now, for impls and traits in bodies. An impl whose header has a fault says so in a new
    /// crate.
    fn renewed(
        a: A,
        backing: A,
        db: *session.Database,
        gone: []const session.Def,
        added: []const session.Def,
    ) ![]const @import("../rust/items/index.zig").Key {
        var q = db.worker(a, 0);
        q.query_scratch = backing;
        defer @import("../rust/body/mod.zig").stored.release(&q);
        const keys = db.index.renew(&q, gone, added) catch |err|
            return if (err == error.OutOfMemory) err else error.NotSpliced;
        return if (q.faults.items.len != 0) error.NotSpliced else keys orelse error.NotSpliced;
    }

    /// Whether the next check gets more from a new image. Not while those below it are about to change.
    fn wanted(p: *const Program, l: *const Library) bool {
        if (p.image != null or l.image == null or l.db.?.memo.bodies.load(.monotonic) != 0) return false;
        return if (l.dependencies) |d| !d.grown() else true;
    }

    /// After a check that found and skipped nothing. `db` is what it asked.
    pub fn keep(
        p: *const Program,
        a: A,
        backing: A,
        l: *const Library,
        front: *session.Session,
        db: *const session.Database,
        report: *const check.Report,
        lanes: usize,
    ) !void {
        if (!p.wanted(l) or p.witness.unsure) return;
        const place = p.placeOf(l, lanes) orelse return;
        const base = try check.base(a, backing, db, &(p.own.past orelse return), report) orelse return;
        const own = db.crates.unkept[front.base.?.crates.unkept.len..];
        var raw: std.StringHashMapUnmanaged(void) = .empty;
        for (own) |c| for (c.raw.items) |file| try raw.put(a, file, {});
        for (own) |c| try splice.prepare(backing, @constCast(c), &raw);
        // One that has no answers and no terms.
        front.global = null;
        const fresh = try a.create(session.Database);
        fresh.* = try front.queries(@intCast(lanes));
        fresh.index = db.index;
        // They come from terms. Allocate a fresh array so the live database's cached shapes stay intact.
        const shapes = try a.alloc(@TypeOf(db.index.shapes[0]), db.index.shapes.len);
        @memset(shapes, .init(0));
        fresh.index.shapes = shapes;
        fresh.indexed = true;
        // So that a new method does not copy all.
        fresh.index.ranges = try db.index.ranges.clone(a);
        try fresh.index.ranges.ensureUnusedCapacity(a, 2 * methods_ahead);
        // An edited closure stands elsewhere, and growing copies all.
        try fresh.places.ensureUnusedCapacity(a, 1024);
        const list = try a.alloc(File, p.witness.files.count());
        for (list, p.witness.files.keys(), p.witness.files.values()) |*to, file, is| to.* = .{ .path = file, .is = is };
        const root: Root = .{
            .symbols = .{ .it = front.symbols },
            .global = front.global.?,
            .db = fresh,
            .files = list,
            .base = base,
            .written = try .of(a, own),
        };
        var strange: ?anyerror = null;
        const below = [_]S{
            l.names.?.memory,
            if (l.dependencies) |d| d.names.?.memory else &.{},
            if (l.dependencies) |d| d.image.?.memory else &.{},
        };
        _ = try place.save(Image, library_image.Above{ .bodies = true }, &strange, &below, backing, &root, 0);
    }
};

/// What stands in the three files of a program, and how many functions are edited, or null for one that is read again.
const Step = struct { lib: S, part: S, main: S = "fn main() {}", edited: ?usize, faults: ?bool = null };

/// `own` are the bodies that an edited function has inside it at most.
/// Each step says the same as a check from nothing.
fn compareSteps(own: usize, steps: []const Step) !void {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    for (steps, 0..) |step, n| {
        for ([_][2]S{
            .{ "app/src/lib.rs", step.lib },
            .{ "app/src/part.rs", step.part },
            .{ "app/src/main.rs", step.main },
        }) |f|
            try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
        const whole = try rig.check(a, false);
        const kept_ = try rig.check(a, true);
        errdefer debug.print("step {d}: {?t}, {?d}, {d} bodies\n{s}\n", .{
            n,
            kept_.refused,
            kept_.edited,
            kept_.bodies,
            kept_.text,
        });
        try t.expect(kept_.refused == null);
        try t.expectEqual(step.edited, kept_.edited);
        if (step.faults) |yes| try t.expectEqual(yes, whole.faults);
        // The rest is not asked again.
        if (step.edited) |k| try t.expect(kept_.bodies <= k + own);
        try t.expectEqualStrings(whole.text, kept_.text);
    }
}

/// A program over a small library, checked by all that a command does.
const Rig = struct {
    const t = std.testing;
    const project = @import("package.zig");
    const graph = @import("../rust/package/mod.zig");
    const Uses = @import("replay.zig").Uses;
    const WorkPool = @import("../fast/work_pool.zig").WorkPool;
    const core =
        \\#![feature(no_core,lang_items)] #![no_core] #[prelude_import] use prelude::rust_2021::*; pub mod prelude { pub mod rust_2021 { pub use crate::{Copy,Sized,Fn,FnMut,FnOnce}; } }
        \\#[lang="pointee_sized"] pub trait PointeeSized {} #[lang="meta_sized"] pub trait MetaSized: PointeeSized {} #[lang="sized"] pub trait Sized: MetaSized {}
        \\#[lang="copy"] pub trait Copy {} impl Copy for i32 {} impl Copy for bool {} impl<T> Copy for &T {} #[lang="tuple_trait"] pub trait Tuple {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] pub trait FnOnce<A:Tuple> { #[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self,a:A)->Self::Output; }
        \\#[lang="fn_mut"] #[rustc_paren_sugar] pub trait FnMut<A:Tuple>: FnOnce<A> { extern "rust-call" fn call_mut(&mut self,a:A)->Self::Output; }
        \\#[lang="fn"] #[rustc_paren_sugar] pub trait Fn<A:Tuple>: FnMut<A> { extern "rust-call" fn call(&self,a:A)->Self::Output; } #[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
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

    root: S,
    pool: *WorkPool,
    lanes: u32,

    fn init(a: A, dir: std.Io.Dir, jobs: u16) !Rig {
        for ([_]S{ "core", "app/src", "src/dep-1.0.0/src", "home" }) |name| try dir.createDirPath(t.io, name);
        try dir.writeFile(t.io, .{ .sub_path = "core/lib.rs", .data = core });
        try dir.writeFile(t.io, .{
            .sub_path = "app/Cargo.toml",
            .data = "[workspace]\n[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='../src/dep-1.0.0'}\n",
        });
        try dir.writeFile(t.io, .{
            .sub_path = "src/dep-1.0.0/Cargo.toml",
            .data = "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n",
        });
        // From an image of its own.
        try dir.writeFile(t.io, .{
            .sub_path = "src/dep-1.0.0/src/lib.rs",
            .data = "pub fn one()->i32 {1} pub fn two()->i32 {one()}",
        });
        return .{
            .root = try dir.realPathFileAlloc(t.io, ".", a),
            .pool = try WorkPool.init(t.allocator, t.io, jobs),
            .lanes = jobs,
        };
    }

    /// `edited` is null for a check that did not use the image, and `bodies` is how many it asked for.
    const Said = struct {
        text: S,
        faults: bool = true,
        edited: ?usize = null,
        refused: ?anyerror = null,
        bodies: usize = 0,
        instructions: u64 = 0,
    };

    /// What is left for the next check, and what an earlier one left, only when `keeping`.
    fn check(rig: Rig, a: A, keeping: bool) !Said {
        const meter = @import("../fast/meter.zig").Meter.start(.process);
        var held = heap.ArenaAllocator.init(t.allocator);
        defer held.deinit();
        const mem = held.allocator();
        const dir = try fs.path.join(mem, &.{ rig.root, "core" });
        const place: Place = try .of(mem, t.io, try fs.path.join(mem, &.{ rig.root, "home" }), dir, .own, "");
        var l: Library = try .on(mem, mem, place, Maker{ .dir = dir }, rig.lanes);
        defer l.close();
        var cache: graph.Cache = .{
            .until = null,
            .a = mem,
            .io = t.io,
            .src_dir = try fs.path.join(mem, &.{ rig.root, "src" }),
            .index_dir = rig.root,
        };
        const app = try fs.path.join(mem, &.{ rig.root, "app" });
        var options: project.Options = .{
            .dir = app,
            .goal = .targets,
            .backing = t.allocator,
            .pool = rig.pool,
            .kept = .{ .library = &l, .published = cache.src_dir },
        };
        const ready: project.Ready = try .of(mem, &cache, null, options);
        var witness: files.Witness = .{ .a = mem, .io = t.io };
        var record: Settled = .of(t.io, rig.root, @splat(0), @splat(0), &ready, app, null, "");
        const compared: ?Settled.Compared = if (keeping)
            switch (try record.holds(mem, rig.root, ready.reader(t.io), .{ .pool = rig.pool })) {
                .no, .yes => null,
                .edited => |x| x,
            }
        else
            null;
        var program: Program = .{ .key = record.key, .compared = compared, .witness = &witness };
        defer program.close();
        if (keeping) options.program = &program;
        var p = ready.open(mem, &l, t.io, options, &witness) catch |err|
            return .{ .text = @errorName(err), .refused = program.refused };
        defer p.release();
        const db = program.db orelse blk: {
            const db = try mem.create(session.Database);
            db.* = try p.front.queries(rig.lanes);
            break :blk db;
        };
        // Each can wait for an answer of another.
        try t.expectEqual(rig.lanes, db.memo.waiting.items.len);
        const at: ?verdicts.At = if (keeping)
            .{ .home = rig.root, .base = place.key, .contents = if (l.dependencies) |d| d.contents else &.{} }
        else
            null;
        const report = try verdicts.judge(
            mem,
            t.allocator,
            t.io,
            db,
            try p.crates(mem),
            &p.plan,
            at,
            if (keeping) &program.own else null,
            .{ .pool = rig.pool },
            .flow,
            null,
            null,
        );
        var out: std.Io.Writer.Allocating = .init(a);
        try @import("report.zig").write(mem, &out.writer, rig.root, "app", report);
        const bodies = db.memo.bodies.load(.monotonic);
        if (keeping) {
            if (report.status() == 0) {
                var front = p.front;
                try record.keep(mem, l.uses, &witness, try p.made(mem), null);
                try program.keep(mem, t.allocator, &l, &front, db, &report, rig.lanes);
            }
            _ = try l.keep(t.allocator);
        }
        return .{
            .text = out.written(),
            .faults = report.status() != 0,
            .edited = if (program.own.edit) |e| e.edited.len else null,
            .refused = program.refused,
            .bodies = bodies,
            .instructions = meter.spent(),
        };
    }
};

test "rust.reuse a check of edited bodies in the image of a program says the same as one from nothing" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "mod part; pub trait Of { fn of(&self)->i32; } pub struct One(pub i32); impl Of for One { fn of(&self)->i32 {self.0} }\npub fn with<F:Fn(i32)->i32>(f:F)->i32 {f(1)} pub fn some()->impl Of {";
    const tail =
        "}\npub fn uses()->i32 {some().of()} pub fn takes(x:&'static i32)->&'static i32 {x}\npub fn last()->i32 {";
    const part = "pub fn inner()->i32 {crate::uses()}";
    const same = head ++ "One(1)" ++ tail ++ "3}";
    const main = "use app::Of; fn main() { let _x=app::some().of(); }";
    const Row = struct { lib: S = same, part: S = part, main: S = main, edited: ?usize };
    const rows = [_]Row{
        // The image of the library is written, and then that of the program: a check that knows all crates leaves none.
        .{ .edited = null },
        .{ .edited = null },
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| 2)}", .edited = null },
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| 4)}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "/* moved */ with(|x| x)}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| 2)}", .edited = 0 },
        // Closures and constants more than the image has, and fewer.
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y| x))}", .edited = 1 },
        .{
            .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y| const { 1 })) ; let a=[1; 2]; with(|z| 1)}",
            .edited = 1,
        },
        .{
            .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y| const { true })) ; let a=[1; 2]; with(|z| z.no)}",
            .edited = 1,
        },
        .{ .lib = head ++ "One(1)" ++ tail ++ "3}", .edited = 1 },
        .{
            .lib = head ++ "One(1)" ++ tail ++ "with(|x| 2)}",
            .part = "pub fn inner()->i32 { let f=|x:i32| x; f(crate::with(f))}",
            .edited = 1,
        },
        .{
            .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y| y))}",
            .part = "pub fn inner()->i32 { 7}",
            .edited = 2,
        },
        // Faults, with where they are.
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y|\n  true))}", .edited = 1 },
        // A refusal that names a closure which comes before those of the image: it cannot say the number of a
        // definition.
        .{ .lib = head ++ "let _n: i32 = |z: i32| z; One(1)" ++ tail ++ "with(|x| 2)}", .edited = 1 },
        // A name that is not there.
        .{ .lib = head ++ "One(1)" ++ tail ++ "nothing(); with(|x| with(|y| 1))}", .edited = 1 },
        // And a wrong type in a crate that uses this one, which nobody looks at then.
        .{
            .lib = head ++ "One(1)" ++ tail ++ "nothing(); with(|x| with(|y| 1))}",
            .main = "use app::Of; fn main() { let _x: bool=app::some().of(); }",
            .edited = 2,
        },
        .{
            .lib = head ++ "One(1)" ++ tail ++ "let z=3; let _y=takes(&z); with(|x| with(|y| 1))}",
            .main = "use app::Of; fn main() { let _x: bool=app::some().of(); }",
            .edited = 2,
        },
        // The type behind `impl Of` is what others read of this body.
        .{
            .lib = "pub struct Two; impl Of for Two { fn of(&self)->i32 {2} }" ++ head ++ "One(1)" ++ tail ++ "3}",
            .edited = null,
        },
        .{
            .lib = "pub struct Two; impl Of for Two { fn of(&self)->i32 {2} }" ++ head ++ "Two" ++ tail ++ "3}",
            .edited = 1,
        },
        .{
            .lib = "pub struct Two; impl Of for Two { fn of(&self)->i32 {2} }" ++ head ++ "3" ++ tail ++ "3}",
            .edited = 1,
        },
        // More than bodies.
        .{ .lib = same ++ " pub fn new()->i32 {uses()}", .edited = null },
        .{ .lib = same ++ " pub fn new()->i32 {part::inner()}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "struct In; 3}", .edited = null },
        .{ .lib = head ++ "One(1)" ++ tail ++ "3", .edited = null },
        .{ .edited = 1 },
    };
    var steps: [rows.len]Step = undefined;
    for (&steps, rows) |*to, x| to.* = .{ .lib = x.lib, .part = x.part, .main = x.main, .edited = x.edited };
    try compareSteps(4, &steps);
}

test "rust.reuse a check says the same when the names of the dependencies cannot be written" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() {}" });
    // So that the next check looks for what was edited since.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = "pub fn f()->i32 {dep::one()}" });
    for (0..3) |_| try t.expect(!(try rig.check(a, true)).faults);
    var home = try tmp.dir.openDir(t.io, "home", .{ .iterate = true });
    defer home.close(t.io);
    var file: ?S = null;
    var walker = try home.walk(a);
    while (try walker.next(t.io)) |entry| {
        if (std.mem.endsWith(u8, entry.path, ".below")) {
            file = try a.dupe(u8, entry.path);
        }
    }
    // No file can go where a directory is.
    try home.deleteFile(t.io, file orelse return error.NoNames);
    try home.createDirPath(t.io, file.?);
    for ([_]S{
        "pub fn f()->i32 {dep::two()}",
        "pub fn f()->i32 {true}",
        "pub fn f()->i32 {dep::one()} pub fn g() {}",
    }) |text| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = text });
        const whole = try rig.check(a, false);
        const kept_ = try rig.check(a, true);
        try t.expectEqualStrings(whole.text, kept_.text);
        try t.expectEqual(null, kept_.edited);
    }
}

test "rust.reuse a check of new functions in the image of a program says the same as one from nothing" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "mod part; pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {1} } pub struct One(pub i32);\nmacro_rules! late { ()=>{2} }\npub mod inside { pub fn deep()->i32 {4} }\npub fn first(x:i32)->i32 {";
    const tail = "}\npub fn last()->i32 {3}";
    const lib = head ++ "x" ++ tail;
    const part = "use super::*; pub fn inner()->i32 {last()}";
    const steps = [_]Step{
        .{ .lib = head ++ "1" ++ tail, .part = part, .edited = null },
        .{ .lib = lib, .part = part, .edited = null },
        // At the end, at the start and between, with what a function can have.
        .{ .lib = lib ++ " pub fn more(y:i32)->i32 {y}", .part = part, .edited = 1 },
        .{
            .lib = lib ++ "\n/// Said.\npub(crate) const fn more<'q,T:Of,const N:i32>(_y:&'q T)->i32 {N}",
            .part = part,
            .edited = 1,
        },
        .{ .lib = "fn more(y:impl Of)->impl Of {let k=|z:i32| z; k(y.of())}" ++ lib, .part = part, .edited = 1 },
        .{
            .lib = head ++ "more(x)}\nfn more(y:i32)->i32 {late!()}\nfn fewer()->i32 {more(1)" ++ tail,
            .part = part,
            .edited = 3,
        },
        // Seen through `use super::*`, by a new function of another file.
        .{
            .lib = lib ++ "\nfn more()->i32 {part::again()}",
            .part = part ++ " pub fn again()->i32 {more()}",
            .edited = 2,
        },
        .{ .lib = lib, .part = "use super::*; fn more()->i32 {last()} pub fn inner()->i32 {more()}", .edited = 2 },
        .{
            .lib = "mod part; pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {1} } pub struct One(pub i32);\nmacro_rules! late { ()=>{2} }\npub mod inside { pub fn deep()->i32 {4} fn more()->i32 {late!()} }\npub fn first(x:i32)->i32 {inside::more()" ++ tail,
            .part = part,
            .edited = 2,
        },
        // Faults: a type, a name, a trait that is not there, one that nobody can see, and a macro that comes later.
        .{
            .lib = head ++ "true}\nfn more()->i32 {false" ++ tail,
            .part = "use super::*; pub fn inner()->i32 {One(1)}",
            .edited = 3,
        },
        .{ .lib = head ++ "more()}\nfn more()->Nowhere {nothing()" ++ tail, .part = part, .edited = 2 },
        .{ .lib = head ++ "more(One(1))}\nfn more<T:Of>(y:T)->i32 {y.of()" ++ tail, .part = part, .edited = 2 },
        .{ .lib = head ++ "part::more()" ++ tail, .part = part ++ " fn more()->i32 {1}", .edited = 2 },
        .{ .lib = "fn more()->i32 {late!()} " ++ lib, .part = part, .edited = 1 },
        .{ .lib = lib ++ " fn more()->i32 {1} fn more()->i32 {2}", .part = part, .edited = null },
        // What is no function, or has more than one says of itself.
        .{ .lib = lib ++ " #[inline] fn more()->i32 {1}", .part = part, .edited = null },
        .{ .lib = lib ++ " struct More;", .part = part, .edited = null },
        .{ .lib = lib, .part = part, .edited = null },
        // A name that stands somewhere: here it is a parameter's.
        .{ .lib = lib ++ " fn x()->i32 {1}", .part = part, .edited = null },
        // A crate above takes all names.
        .{ .lib = lib, .part = part, .main = "use app::*; fn main() {}", .edited = null },
        .{ .lib = lib ++ " fn more()->i32 {1}", .part = part, .main = "use app::*; fn main() {}", .edited = 1 },
        .{
            .lib = lib ++ " pub fn more()->i32 {1}",
            .part = part,
            .main = "use app::*; fn main() {let _y=more();}",
            .edited = null,
        },
    };
    try compareSteps(4, &steps);
    // In an impl, with what is around it, called through a pointer and before an impl of a trait.
    const own = "mod part; pub struct One<T>(pub T); impl<T> One<T> { pub const N:i32=1; pub fn get(&self)->i32 {1}";
    const rest =
        " } pub trait Of { fn of(&self)->i32; fn or(&self)->i32 {1} } impl<T> Of for One<T> { fn of(&self)->i32 {1} } macro_rules! late { ()=>{2} } pub struct Two; impl Two { fn two(self)->i32 {";
    try compareSteps(4, &.{
        .{
            .lib = own ++ rest ++ "1} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = null,
        },
        .{
            .lib = own ++ rest ++ "One(1).get()} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = null,
        },
        .{
            .lib = own ++ " fn more(self)->T {self.0}" ++ rest ++ "One(1).more()} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = 2,
        },
        .{
            .lib = own ++
                " pub fn more<'q>(&'q self)->&'q T where T:Of {let k=|| &self.0; k()}" ++
                rest ++
                "Self::later()+*One(1).more()} fn later()->i32 {late!()} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {One(One(3)).more().get()}",
            .edited = 4,
        },
        .{
            .lib = own ++ " fn more(&self)->Self {Self(self.0)}" ++ rest ++ "1} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.more().get()}",
            .edited = 3,
        },
        .{
            .lib = own ++ rest ++ "One(1).more()} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = 1,
        },
        .{
            .lib = own ++ " fn more(&self)->i32 {2} fn more(&self)->i32 {2}" ++ rest ++ "1} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = 3,
        },
        // A method of a trait has the name, and the new one hides it.
        .{
            .lib = own ++ " pub fn or(&self)->i32 {2}" ++ rest ++ "One(1).or()} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = null,
        },
    });
    // Before and after items that are not there for this system, and before and after a macro and a call.
    const off =
        "#[cfg(no)] mod off {} use super::*; pub fn inner()->i32 {last()} macro_rules! own { ()=>{5} } macro_rules! none { ()=>{} } none!{} ";
    try compareSteps(4, &.{
        .{ .lib = lib, .part = "", .edited = null },
        .{ .lib = lib, .part = off ++ "#[cfg(no)] mod tests {}", .edited = null },
        .{
            .lib = lib,
            .part = "fn more()->i32 {late!()} " ++ off ++ "#[cfg(no)] mod tests {}\nfn again()->i32 {more()+own!()}",
            .edited = 2,
        },
        .{ .lib = lib, .part = off ++ "fn more()->i32 {own!()} #[cfg(no)] mod tests {}", .edited = 1 },
        .{ .lib = lib, .part = "fn more()->i32 {own!()} " ++ off ++ "#[cfg(no)] mod tests {}", .edited = 1 },
        .{
            .lib = lib,
            .part = "#[cfg(no)] mod off {} use super::*; pub fn inner()->i32 {last()} fn more()->i32 {own!()} macro_rules! own { ()=>{5} } macro_rules! none { ()=>{} } fn again()->i32 {own!()} none!{} #[cfg(no)] mod tests {}",
            .edited = 2,
        },
    });
}

test "rust.reuse a constant that reads its own line is evaluated again when that line moves" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "#![feature(lang_items,intrinsics)] mod part; #[lang=\"panic_location\"] pub struct Location<'a> {filename:&'a str,pub line:u32,col:u32} #[rustc_intrinsic] pub const fn caller_location()->&'static Location<'static>;\n";
    // Line 2 of the first, and what needs it to be that.
    const line = "pub const LINE:usize=caller_location().line as usize;";
    const own = head ++ line ++ " pub const OWN:[i32;LINE]=[1,2]; pub fn f()->i32 {1}";
    const other = "use app::LINE; const HERE:[i32;LINE]=[1,2]; fn main() {}";
    try compareSteps(4, &.{
        .{ .lib = own, .part = "", .edited = null, .faults = false },
        .{ .lib = own, .part = "", .edited = null, .faults = false },
        .{
            .lib = head ++ "// said\n" ++ line ++ " pub const OWN:[i32;LINE]=[1,2]; pub fn f()->i32 {1}",
            .part = "",
            .edited = null,
            .faults = true,
        },
        .{ .lib = own, .part = "", .edited = null, .faults = false },
        .{ .lib = "// said\n" ++ own, .part = "", .edited = null, .faults = true },
        // Only the crate above is wrong then.
        .{ .lib = head ++ line, .part = "", .main = other, .edited = null, .faults = false },
        .{ .lib = head ++ "\n" ++ line, .part = "", .main = other, .edited = null, .faults = true },
        .{ .lib = head ++ line ++ " // said", .part = "", .main = other, .edited = null, .faults = false },
        .{
            .lib = head ++ line ++ " // said\n\n",
            .part = "pub fn g()->i32 {1}",
            .main = other,
            .edited = null,
            .faults = false,
        },
        .{
            .lib = head ++ "\n" ++ line ++ " // said\n\n",
            .part = "pub fn g()->i32 {2}",
            .main = other,
            .edited = null,
            .faults = true,
        },
    });
}

test "rust.reuse a body is edited too when a line that it names moves" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "#![feature(rustc_attrs)] #[rustc_builtin_macro(line)] macro_rules! at {()=>{}} #[rustc_builtin_macro(column)] macro_rules! across {()=>{}} macro_rules! here {()=>{at!()}} mod part;\n";
    const own = "pub fn before()->i32 {1}\npub fn second()->[i32;3] {[1;here!() as usize]}\npub fn after()->i32 {2}";
    const part = "pub fn wide()->[i32;29] {[1;across!() as usize]} pub fn next()->i32 {3}";
    const same = head ++ own;
    try compareSteps(4, &.{
        .{ .lib = same, .part = "pub fn wide()->i32 {3}", .edited = null, .faults = false },
        .{ .lib = same, .part = part, .edited = null, .faults = false },
        // Nothing moves.
        .{
            .lib = head ++
                "pub fn before()->i32 {5}\npub fn second()->[i32;3] {[1;here!() as usize]}\npub fn after()->i32 {\n6}",
            .part = part,
            .edited = 2,
            .faults = false,
        },
        .{ .lib = same ++ "\n// said", .part = part, .edited = 0, .faults = false },
        // An edit moves it, and so does what is no token.
        .{
            .lib = head ++
                "pub fn before()->i32 {\n5}\npub fn second()->[i32;3] {[1;here!() as usize]}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 2,
            .faults = true,
        },
        .{ .lib = head ++ "// said\n" ++ own, .part = part, .edited = 1, .faults = true },
        .{
            .lib = head ++ "pub fn second()->[i32;3] {[1;here!() as usize]}",
            .part = part,
            .edited = null,
            .faults = true,
        },
        .{ .lib = head ++ "fn new()->i32 {4}\n" ++ own, .part = part, .edited = 2, .faults = true },
        .{ .lib = same, .part = "  " ++ part, .edited = 1, .faults = true },
        // Two moves that say the same in the end.
        .{
            .lib = head ++
                "pub fn before()->i32 {1} pub fn second()->[i32;3] {\n[1;here!() as usize]}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = false,
        },
        // What the record says of an unedited file holds for the next check.
        .{ .lib = head ++ "\n" ++ own, .part = part, .edited = 1, .faults = true },
        // Not in a body.
        .{ .lib = same ++ " pub const C:[i32;4]=[1;here!() as usize];", .part = part, .edited = null },
        .{ .lib = same, .part = part, .edited = null, .faults = false },
    });
}

test "rust.reuse a body with items of its own is edited in the image of a program" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "#![feature(rustc_attrs)] #[rustc_builtin_macro(line)] macro_rules! at {()=>{}} macro_rules! say {($n:expr)=>{{use crate::part::Of as _; static HERE:[i32;3]=[$n;at!() as usize]; const N:i32=$n; fn own<T:crate::part::Of>(t:&T)->i32 {t.of()} own(&N); (|v:i32| v)(N.of())}}} mod part; pub struct One;\n";
    const part =
        "pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {1} } pub mod deep { pub trait More { fn more(&self)->i32; } impl More for i32 { fn more(&self)->i32 {2} } pub fn seven()->i32 {7} }";
    const own = "pub fn before()->i32 {1}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}";
    const same = head ++ own;
    try compareSteps(16, &.{
        .{ .lib = head, .part = part, .edited = null, .faults = false },
        .{ .lib = same, .part = part, .edited = null, .faults = false },
        // Others in place of them, more, and none.
        .{
            .lib = head ++ "pub fn before()->i32 {1}\npub fn said()->i32 {say!(2)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {1}\npub fn said()->i32 {say!(2); let f=|x:i32| {static A:i32=3; x}; f(say!(1))}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = false,
        },
        .{
            .lib = head ++ "pub fn before()->i32 {1}\npub fn said()->i32 {3}\npub fn after()->i32 {const N:i32=2; N}",
            .part = part,
            .edited = 2,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {use part::deep::*; 5.more()}\npub fn said()->i32 {use part::deep::seven; fn own()->i32 {use seven as eight; eight()} own()}\npub fn after()->i32 {macro_rules! two {()=>{2}} two!()}",
            .part = part,
            .edited = 3,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {{const N:i32=1; N}; {const N:i32=2; {const N:i32=3; N}; N}}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = false,
        },
        // A line moves: the function says what it did, and its static does not.
        .{ .lib = head ++ "\n" ++ own, .part = part, .edited = 1, .faults = true },
        .{
            .lib = head ++ "pub fn before()->i32 {\n4}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 2,
            .faults = true,
        },
        // Faults in an item, about its type, in what it imports, and of a name that is there twice.
        .{
            .lib = head ++
                "pub fn before()->i32 {static X:i32=true; 1}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = true,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {static X:bool=true; X}\npub fn said()->i32 {say!(true)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 2,
            .faults = true,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {use part::nothing; 1}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = true,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {5.more()}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {use part::deep::More; 1}",
            .part = part,
            .edited = 2,
            .faults = true,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {const N:i32=1; const N:i32=1; N}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = true,
        },
        // A new function has them too.
        .{ .lib = same ++ "\nfn extra()->i32 {static X:i32=1; before()}", .part = part, .edited = 1, .faults = false },
        .{
            .lib = head ++
                "pub fn before()->i32 {struct Own; impl part::Of for Own {fn of(&self)->i32 {3}} part::Of::of(&Own)}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {struct Own; impl part::Of for Own {fn of(&self)->i32 {4}} part::Of::of(&Own)}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {struct Own; impl part::Of for Own {fn of(&self)->i32 {const N:i32=5; before(); true}} part::Of::of(&Own)}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = true,
        },
        // An item that is left out only has to parse.
        .{
            .lib = same ++ "\n#[cfg(any())] mod off { use super::*; fn one()->i32 {1} }",
            .part = part,
            .edited = null,
            .faults = false,
        },
        .{
            .lib = same ++ "\n#[cfg(any())] mod off { fn one()->i32 {true} fn two() {} }",
            .part = part,
            .edited = 0,
            .faults = false,
        },
        .{
            .lib = same ++ "\n#[cfg(any())] mod off { fn one()->i32 {1 +; } }",
            .part = part,
            .edited = null,
            .faults = true,
        },
    });
}

test "rust.reuse types, traits and impls in an edited body count everywhere" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "macro_rules! pick {($n:expr)=>{{ mod util { pub(super) enum Out<A> {One(A),Off} pub(super) type Mask=u8; } use util::Mask; let m:Mask=1; let f=|x:i32| if m==1 {util::Out::One(x)} else {util::Out::Off}; match f($n) {util::Out::One(x)=>x, util::Out::Off=>0} }}} mod part; pub struct Out; pub struct Two;\n";
    const part =
        "pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {1} } pub trait All { fn all(&self)->i32 {1} } impl<T:Of> All for T {} pub fn needs<T:Of>(_:T)->i32 {1} pub fn far()->i32 {needs(1)}";
    const tail =
        "\npub fn asks()->i32 {part::needs(1)}\npub fn last()->i32 {3}\npub fn hides()->impl part::Of {4}\npub fn user()->i32 {part::All::all(&hides())}";
    const body = "pub fn first()->i32 {";
    // What stands in the first and the last function.
    const at = struct {
        fn at(comptime first: S, comptime asks: S, comptime last: S) S {
            return head ++
                body ++
                first ++
                "}\npub fn asks()->i32 {" ++
                asks ++
                "}\npub fn last()->i32 {" ++
                last ++
                "}\npub fn hides()->impl part::Of {4}\npub fn user()->i32 {part::All::all(&hides())}";
        }
    }.at;
    const of_out = "impl part::Of for Out {fn of(&self)->i32 {1}} ";
    const of_two = "impl part::Of for Two {fn of(&self)->i32 {1}} ";
    const base = at(of_out ++ "pick!(1)", "part::needs(Out)", "3");
    try compareSteps(24, &.{
        .{ .lib = head ++ body ++ "1}" ++ tail, .part = part, .edited = null, .faults = false },
        .{ .lib = base, .part = part, .edited = null, .faults = false },
        // Those of a macro, also with others in it.
        .{ .lib = at(of_out ++ "pick!(2)", "part::needs(Out)", "3"), .part = part, .edited = 1, .faults = false },
        .{
            .lib = at(of_out ++ "pick!(pick!(2))", "part::needs(Out)", "pick!(3)"),
            .part = part,
            .edited = 2,
            .faults = false,
        },
        // The impl is gone: a function that nobody edited is at fault. Then it is back elsewhere.
        .{ .lib = at("pick!(1)", "part::needs(Out)", "3"), .part = part, .edited = 1, .faults = true },
        .{ .lib = at("pick!(1)", "part::needs(Out)", of_out ++ "3"), .part = part, .edited = 2, .faults = false },
        // One more, of which the later is at fault, whichever is edited.
        .{ .lib = at(of_out ++ "1", "part::needs(Out)", of_out ++ "3"), .part = part, .edited = 2, .faults = true },
        .{
            .lib = at(of_out ++ "pick!(1)", "part::needs(Out)", of_out ++ "3"),
            .part = part,
            .edited = 1,
            .faults = true,
        },
        .{ .lib = at(of_out ++ of_out ++ "1", "part::needs(Out)", "3"), .part = part, .edited = 1, .faults = true },
        .{ .lib = at(of_out ++ of_two ++ "1", "part::needs(Two)", "3"), .part = part, .edited = 2, .faults = false },
        // For a type of the crate below and for all types, which overlaps with one outside.
        .{
            .lib = at(of_out ++ "impl part::Of for i64 {fn of(&self)->i32 {1}} 1", "part::needs(1i64)", "3"),
            .part = part,
            .edited = 2,
            .faults = false,
        },
        .{
            .lib = at(of_out ++ "impl<T> part::Of for T {fn of(&self)->i32 {1}} 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = 1,
            .faults = true,
        },
        // Members without a trait, of an outer type too, and twice.
        .{
            .lib = at(of_out ++ "impl Out {pub fn own(&self)->i32 {1}} 1", "Out.own()", "Out.own()"),
            .part = part,
            .edited = 3,
            .faults = false,
        },
        .{
            .lib = at(
                of_out ++ "impl Out {pub fn own(&self)->i32 {1}} 1",
                "Out.own()",
                "impl Out {fn own(&self)->i32 {1}} 1",
            ),
            .part = part,
            .edited = 3,
            .faults = true,
        },
        .{
            .lib = at(
                of_out ++
                    "struct Own<T>(T); impl<T:part::Of> Own<T> {const N:i32=1; fn own(self)->i32 {self.0.of()+Self::N}} use part::Of; Own(1).own()",
                "part::needs(Out)",
                "3",
            ),
            .part = part,
            .edited = 1,
            .faults = false,
        },
        // A trait whose member has the name of another's, and one that an outer type has only here.
        .{
            .lib = at(
                of_out ++
                    "trait More {type O; fn of(&self)->Self::O;} impl More for u8 {type O=i32; fn of(&self)->i32 {2}} 1u8.of()",
                "part::needs(Out)",
                "3",
            ),
            .part = part,
            .edited = 1,
            .faults = false,
        },
        .{
            .lib = at(
                of_out ++ "trait More {fn more(&self)->i32 {1}} impl More for u8 {} 1u8.more()",
                "1u8.more()",
                "3",
            ),
            .part = part,
            .edited = 2,
            .faults = true,
        },
        // Faults in them, about the attribute, the type, the header and what is missing.
        .{
            .lib = at(of_out ++ "#[repr(u8)] struct Own; 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = 1,
            .faults = true,
        },
        .{
            .lib = at(of_out ++ "struct Own(Missing); 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = 1,
            .faults = true,
        },
        .{
            .lib = at(of_out ++ "struct Own(Own); enum Of {A=1,B=1} 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = 1,
            .faults = true,
        },
        .{
            .lib = at(of_out ++ "struct Own; impl part::Of for Own {} 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = 1,
            .faults = true,
        },
        .{
            .lib = at(of_out ++ "impl part::Of for Missing {fn of(&self)->i32 {1}} 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = null,
            .faults = true,
        },
        // The type behind another function, which nobody edited that asks for it.
        .{ .lib = comptime blk: {
            @setEvalBranchQuota(20_000);
            break :blk fmt.comptimePrint(
                "{s}{s}1}}\npub fn asks()->i32 {{1}}\npub fn last()->i32 {{3}}\npub fn hides()->impl part::Of {{struct Own; impl part::Of for Own {{fn of(&self)->i32 {{1}}}} Own}}\npub fn user()->i32 {{part::All::all(&hides())}}",
                .{ head, body },
            );
        }, .part = part, .edited = 3, .faults = false },
        // A method in one of them is edited by itself, and a new function has types but no impls.
        .{
            .lib = at("struct Own; impl part::Of for Own {fn of(&self)->i32 {1}} 1", "1", "3"),
            .part = part,
            .edited = 2,
            .faults = false,
        },
        .{
            .lib = comptime at("1", "1", "3") ++ "\nfn extra()->i32 {pick!(1)}",
            .part = part,
            .edited = 3,
            .faults = false,
        },
        .{
            .lib = comptime at("1", "1", "3") ++
                "\nfn extra()->i32 {struct Own; impl part::Of for Own {fn of(&self)->i32 {1}} 1}",
            .part = part,
            .edited = null,
            .faults = false,
        },
    });
}

test "rust.reuse the overflow lint distinguishes macro text from a caller's literal" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const lib = "#[macro_export] macro_rules! make { () => { type T = S<256>; }; ($n:tt) => { type T = S<$n>; }; }";
    const main = "struct S<const N: u8>; fn main() {} app::make!";
    try compareSteps(4, &.{
        .{ .lib = lib, .part = "", .main = main ++ "();", .edited = null, .faults = false },
        .{ .lib = lib, .part = "", .main = main ++ "(256);", .edited = null, .faults = true },
    });
}

test "rust.reuse a number that its type cannot hold hears the attributes that are there now" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const lint = "#[allow(overflowing_literals)] ";
    const head = "pub fn f(_x:[u8;{let _y:u8=256;1}]) {";
    const allows = head ++ "#![allow(overflowing_literals)]}";
    // The third clean check makes the image. Then the body is all that is edited.
    try compareSteps(4, &.{
        .{ .lib = allows, .part = "", .edited = null, .faults = false },
        .{ .lib = allows, .part = "", .edited = null, .faults = false },
        .{ .lib = head ++ "#![allow(overflowing_literals)] 1;}", .part = "", .edited = null, .faults = false },
        .{ .lib = head ++ "}", .part = "", .edited = 1, .faults = true },
    });
    // Before there is an image, a crate whose parts have the digests that they had is not asked again. The body's
    // attributes speak of the numbers before it too.
    const signature = "pub fn f<T>() where fn([u8;{let _y:u8=256;1}]):Sized {";
    inline for (.{ "", "#![forbid(overflowing_literals)]" }) |after| try compareSteps(4, &.{
        .{ .lib = signature ++ "#![allow(overflowing_literals)]}", .part = "", .edited = null, .faults = false },
        .{ .lib = signature ++ after ++ "}", .part = "", .edited = null, .faults = true },
    });
    // A constant of an item, with nothing but the number in it.
    inline for (.{
        .{ "#[repr(u8)] pub enum E {", "A=256}" },
        .{ "", "#[repr(i32)] pub enum E {A=0x8000_0000}" },
        .{ "#[repr(i8)] pub enum E {", "A=-129}" },
        .{ "pub struct S<const N:u8>; ", "pub type T=S<256>;" },
        .{ "pub struct S<const N:u8>; ", "pub fn f(_:S<256>) {}" },
        .{ "pub struct S<const N:u8>; pub fn f() {", "let _x=S::<256>;}" },
        .{ "pub fn f() {", "{ fn inner() -> u8 { 256 } inner(); } }" },
        .{ "", "pub struct S<const N:u8=256>;" },
    }) |x| {
        errdefer debug.print("{s}{s}\n", .{ x[0], x[1] });
        try compareSteps(4, &.{
            .{ .lib = x[0] ++ lint ++ x[1], .part = "", .edited = null, .faults = false },
            .{ .lib = x[0] ++ x[1], .part = "", .edited = null, .faults = true },
        });
    }
}

test "rust.reuse an item that its attributes left out is read again once it counts, and moves those after it" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head = "#![feature(rustc_attrs)] #[rustc_builtin_macro(line)] macro_rules! at {()=>{}} mod part;\n";
    const off = "#[cfg(any())] mod off {\nfn hidden()->i32 {true}\n}\n#[cfg(any())] fn gone()->i32 {true}\n";
    const own = "pub fn after()->i32 {1}\npub fn placed()->[i32;8] {[1;at!() as usize]}";
    const part = "";
    try compareSteps(4, &.{
        .{ .lib = head, .part = part, .edited = null, .faults = false },
        .{ .lib = head ++ "\n\n" ++ off ++ own, .part = part, .edited = null, .faults = true },
        .{ .lib = head ++ off ++ "\n" ++ own, .part = part, .edited = null, .faults = false },
        // The line of a fault after an edited one, and the line that a constant asks for.
        .{
            .lib = head ++
                "#[cfg(any())] mod off {\nfn hidden()->i32 {\n\ntrue}\n}\n#[cfg(any())] fn gone()->i32 {true}\n\npub fn after()->i32 {true}\npub fn placed()->[i32;8] {[1;at!() as usize]}",
            .part = part,
            .edited = 2,
            .faults = true,
        },
        .{
            .lib = head ++
                "#[cfg(any())] mod off {\nfn hidden()->i32 {true}\n}\n#[cfg(any())] fn gone()->i32 {\ntrue}\n\n" ++
                own,
            .part = part,
            .edited = 1,
            .faults = true,
        },
        // The same lines, so that only the attribute differs: another, none, and one on what had none.
        .{
            .lib = head ++
                "#[cfg(all())] mod off {\nfn hidden()->i32 {true}\n}\n#[cfg(any())] fn gone()->i32 {true}\n\n" ++
                own,
            .part = part,
            .edited = null,
            .faults = true,
        },
        .{
            .lib = head ++ "mod off {\nfn hidden()->i32 {true}\n}\n#[cfg(any())] fn gone()->i32 {true}\n\n" ++ own,
            .part = part,
            .edited = null,
            .faults = true,
        },
        .{
            .lib = head ++ "#[cfg(any())] mod off {\nfn hidden()->i32 {true}\n}\nfn gone()->i32 {true}\n\n" ++ own,
            .part = part,
            .edited = null,
            .faults = true,
        },
        .{
            .lib = head ++ off ++ "\n#[cfg(any())] " ++ own ++ "\nfn use_it()->i32 {after()}",
            .part = part,
            .edited = null,
            .faults = true,
        },
        // A brace that moves takes an item in or out.
        .{
            .lib = head ++
                "#[cfg(any())] mod off {\n}\nfn hidden()->i32 {true}\n#[cfg(any())] fn gone()->i32 {true}\n\n" ++
                own,
            .part = part,
            .edited = null,
            .faults = true,
        },
        .{
            .lib = head ++
                off ++
                "\n#[cfg(any())] mod more { pub fn after()->i32 {1}\n}pub fn placed()->[i32;8] {[after();at!() as usize]}",
            .part = part,
            .edited = null,
            .faults = true,
        },
        .{
            .lib = head ++
                "#[cfg(any())] mod off {\nfn hidden()->i32 {true}\n\n#[cfg(any())] fn gone()->i32 {true}\n" ++
                own ++
                "}",
            .part = part,
            .edited = null,
            .faults = false,
        },
    });
}

test "rust.reuse an edited body needs the features that it uses" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head = "mod part; pub fn before()->i32 {";
    const old = " let box x = 1;";
    try compareSteps(4, &.{
        .{ .lib = head ++ "1}", .part = "", .edited = null, .faults = false },
        .{ .lib = head ++ "2}", .part = "", .edited = null, .faults = false },
        .{ .lib = head ++ "3} fn new() {" ++ old ++ "}", .part = "", .edited = 2, .faults = true },
        .{ .lib = head ++ old ++ "3}", .part = "", .edited = 1, .faults = true },
        .{ .lib = head ++ " super let y=1; #[cfg(any())] {" ++ old ++ "} 3}", .part = "", .edited = 1, .faults = true },
        .{ .lib = head ++ " #[cfg(any())] {" ++ old ++ "} 3}", .part = "", .edited = 1, .faults = false },
    });
}

test "rust.reuse an edit of a method that hides its type leaves the callers of its trait alone" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const callers = comptime out: {
        var out: S = "";
        for (0..10) |i| {
            out = out ++
                fmt.comptimePrint(
                    " pub fn call{d}<T:Op>(t:&T)->i32 {{let f=|v:i32| v; let r=t.op(); f(r.of())}}",
                    .{i},
                );
        }
        break :out out;
    };
    const part =
        "pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {1} } pub trait Op { fn op(&self)->impl Of; }" ++ callers;
    const head = "mod part; use part::{Op,Of}; pub struct One;\nimpl Op for One {fn op(&self)->impl Of {";
    try compareSteps(4, &.{
        .{ .lib = head ++ "1}}", .part = part, .edited = null, .faults = false },
        .{ .lib = head ++ "2}}", .part = part, .edited = null, .faults = false },
        .{ .lib = head ++ "let n=3; n}}", .part = part, .edited = 1, .faults = false },
        .{ .lib = head ++ "let f=|x:i32| x; f(4)}}", .part = part, .edited = 1, .faults = false },
        .{ .lib = head ++ "true}}", .part = part, .edited = 1, .faults = true },
    });
}

// The rig has a miniature core. Supply its slice coercion here and use the
// second fixture file as raw data, without declaring a module for it.
const parseWidth =
    \\#![feature(rustc_attrs,lang_items)]
    \\#[rustc_builtin_macro] macro_rules! include_bytes {()=>{}}
    \\use core::PointeeSized;
    \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized {}
    \\#[lang="coerce_unsized"] trait CoerceUnsized<T:PointeeSized>:Sized {}
    \\impl<'a,'b:'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a U> for &'b T {}
    \\const fn width(pair: &[u8]) -> usize {
    \\    let mut i = 0usize;
    \\    let mut n = 0usize;
    \\    while i < 2 {
    \\        n = n * 10 + (pair[i] - b'0') as usize;
    \\        i = i + 1;
    \\    }
    \\    n
    \\}
    \\const WIDTH: usize = width(include_bytes!("part.rs"));
;

test "rust.reuse a constant parses included digits through a slice for an array bound" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const lib = parseWidth ++ "pub const ROW: [i32; WIDTH] = [0; 23];";
    try compareSteps(0, &.{.{ .lib = lib, .part = "23", .edited = null, .faults = false }});
}

test "rust.reuse an equal length edit of included data changes the computed bound" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const lib = parseWidth ++ "pub const ROW: [i32; WIDTH] = [0; 14];";
    try compareSteps(0, &.{
        .{ .lib = lib, .part = "14", .edited = null, .faults = false },
        .{ .lib = lib, .part = "15", .edited = null, .faults = true },
    });
}

test "rust.reuse an edit of a file elsewhere in the workspace checks again the function that includes it alone" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.createDirPath(t.io, "assets");
    for ([_][2]S{
        .{ "Cargo.toml", "[workspace]\nmembers=['app']\nexclude=['src']\n" },
        .{
            "app/Cargo.toml",
            "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='../src/dep-1.0.0'}\n",
        },
        .{ "app/src/main.rs", "fn main() {}" },
        .{
            "app/src/lib.rs",
            "#![feature(rustc_attrs)] #[rustc_builtin_macro(include_str)] macro_rules! text {()=>{}} #[rustc_builtin_macro] macro_rules! include {()=>{}} include!(\"../../assets/part.rs\");\npub fn said()->&'static str {text!(\"../../assets/a.txt\")} pub fn other()->i32 {dep::one()} pub fn last()->i32 {3}",
        },
        .{ "assets/a.txt", "one" },
        .{ "assets/part.rs", "pub fn part()->i32 {4}" },
    }) |x| try tmp.dir.writeFile(t.io, .{ .sub_path = x[0], .data = x[1] });
    const all = try rig.check(a, true);
    try t.expect(!all.faults);
    for ([_]struct { S, S, usize }{
        .{ "assets/unused.txt", "", 0 },
        .{ "assets/a.txt", "two", 1 },
        .{ "assets/part.rs", "pub fn part()->i32 {5}", 1 },
        .{ "assets/part.rs", "pub fn part()->i32 {true}", 1 },
    }) |edit| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = edit[0], .data = edit[1] });
        const whole = try rig.check(a, false);
        const said = try rig.check(a, true);
        errdefer debug.print("{s}: {d} bodies of {d}\n{s}\n", .{ edit[0], said.bodies, all.bodies, said.text });
        try t.expectEqualStrings(whole.text, said.text);
        try t.expectEqual(edit[2], said.bodies);
    }
}

test "rust.reuse permanent: a fault is told while a file that is not plain source changed too" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const lib =
        "#![feature(rustc_attrs)] #[rustc_builtin_macro(include_str)] macro_rules! text {()=>{}} mod part; pub fn said()->&'static str {text!(\"said.txt\")} pub fn last()->i32 {";
    // One that the check looked for and did not find, one that a macro read, and one that is gone.
    for ([_]struct { S, ?S }{
        .{ "app/src/part/mod.rs", "" },
        .{ "app/src/said.txt", "other" },
        .{ "app/src/said.txt", null },
    }) |change| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const rig: Rig = try .init(a, tmp.dir, 2);
        defer rig.pool.deinit();
        try tmp.dir.createDirPath(t.io, "app/src/part");
        for ([_][2]S{
            .{ "app/src/main.rs", "fn main() {}" }, .{ "app/src/part.rs", "" },
            .{ "app/src/said.txt", "said" },
        }) |x|
            try tmp.dir.writeFile(t.io, .{ .sub_path = x[0], .data = x[1] });
        // The library's image, the program's, and one use of it.
        for ([_]S{ "1}", "2}", "3}" }, 0..) |body, i| {
            try tmp.dir.writeFile(t.io, .{
                .sub_path = "app/src/lib.rs",
                .data = try std.mem.concat(a, u8, &.{ lib, body }),
            });
            const said = try rig.check(a, true);
            errdefer debug.print("{s}\n", .{said.text});
            try t.expect(!said.faults);
            try t.expectEqual(if (i < 2) null else @as(?usize, 1), said.edited);
        }
        if (change[1]) |text| {
            try tmp.dir.writeFile(t.io, .{ .sub_path = change[0], .data = text });
        } else {
            try tmp.dir.deleteFile(t.io, change[0]);
        }
        for ([_]S{ "true}", "&1}" }) |body| {
            try tmp.dir.writeFile(t.io, .{
                .sub_path = "app/src/lib.rs",
                .data = try std.mem.concat(a, u8, &.{ lib, body }),
            });
            const whole = try rig.check(a, false);
            const said = try rig.check(a, true);
            errdefer debug.print("{s}: {s}\n", .{ change[0], said.text });
            try t.expect(whole.faults and said.faults);
            try t.expectEqual(null, said.edited);
            try t.expectEqualStrings(whole.text, said.text);
        }
    }
}

test "rust.reuse permanent: 18 jobs wait for each other's answers in the image of a program" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 18);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() {}" });
    // Each body needs the types behind all others, which only those bodies tell.
    for (0..12) |i| {
        var lib: ArrayList(u8) = .empty;
        try lib.appendSlice(a, "pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {*self} }\n");
        for (0..24) |f| {
            try lib.print(a, "pub fn f{d}()->impl Of {{", .{f});
            for (f + 1..24) |g| try lib.print(a, "f{d}().of();", .{g});
            try lib.print(a, "{d}}}\n", .{i});
        }
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib.items });
        const said = try rig.check(a, true);
        errdefer debug.print("check {d}: {?t}\n{s}\n", .{ i, said.refused, said.text });
        try t.expect(!said.faults);
        try t.expectEqual(if (i < 2) null else @as(?usize, 24), said.edited);
    }
}

test "rust.reuse an image serves until a quarter of its bodies are edited" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() {}" });
    // The library's image, the program's, and then so many edited functions of 200. The new image has the last ones.
    for ([_]usize{ 1, 0, 48, 60, 61, 20 }, [_]?usize{ null, null, 48, null, 1, 40 }) |edited, expected| {
        var lib: ArrayList(u8) = .empty;
        for (0..200) |i| try lib.print(a, "pub fn f{d}()->i32 {{{d}}}\n", .{ i, @intFromBool(i < edited) });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib.items });
        const said = try rig.check(a, true);
        errdefer debug.print("{d} edited: {?t}\n{s}\n", .{ edited, said.refused, said.text });
        try t.expect(!said.faults);
        try t.expectEqual(expected, said.edited);
    }
}

test "rust.reuse an edit costs the same in a program ten times as large" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    // Functions and files. The last has ten times the files, each of which is a name to compare.
    const sizes = [_][2]usize{ .{ 2_000, 20 }, .{ 20_000, 20 }, .{ 2_000, 200 } };
    // Of an edited body, and of a new function.
    var spent: [sizes.len][2]u64 = @splat(@splat(std.math.maxInt(u64)));
    for (sizes, &spent) |size, *least| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const rig: Rig = try .init(a, tmp.dir, 2);
        defer rig.pool.deinit();
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() {}" });
        var lib: ArrayList(u8) = .empty;
        for (0..size[1]) |m| {
            var text: ArrayList(u8) = .empty;
            for (0..size[0] / size[1]) |f| try text.print(a, "pub fn f{d}(x:&i32)->&i32 {{x}}\n", .{f});
            try tmp.dir.writeFile(t.io, .{
                .sub_path = try fmt.allocPrint(a, "app/src/m{d}.rs", .{m}),
                .data = text.items,
            });
            try lib.print(a, "pub mod m{d};\n", .{m});
        }
        try lib.appendSlice(a, "pub fn edited()->i32 {");
        // The library's image, the program's, and then the least of two edits of each kind.
        for (0..6) |i| {
            const text = if (i == 0)
                ""
            else
                try fmt.allocPrint(a, "{s}{d}}}{s}", .{
                    lib.items,
                    if (i < 4) i else 1,
                    if (i < 4) "" else ([_]S{ " fn new()->i32 {1}", " fn newer()->i32 {1}" })[i - 4],
                });
            try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = text });
            const said = try rig.check(a, true);
            errdefer debug.print("{any}, check {d}: {?t}\n{s}\n", .{ size, i, said.refused, said.text });
            try t.expect(!said.faults);
            try t.expectEqual(if (i < 2) null else @as(?usize, 1), said.edited);
            if (i >= 2) least[i / 2 - 1] = @min(least[i / 2 - 1], said.instructions);
        }
        // A virtual Mac counts none.
        if (least[0] == 0) return error.SkipZigTest;
    }
    errdefer debug.print("instructions of an edit: {any}\n", .{spent});
    try t.expect(spent[1][0] * 10 <= spent[0][0] * 12);
    // A new function needs a longer copy of the tables that have a row for each. This build also writes over the old
    // ones, which makes it eight times the instructions of a release: there it is 51 M against 55 M.
    try t.expect(spent[1][1] -| spent[0][1] <= 18_000 * 2_500);
    // For each of 180 more files: its name in one directory, a row to compare and a name in the image. This build takes
    // ten to twenty times the instructions of a release, where it is 40,000, and the most beside other work.
    try t.expect(spent[2][0] -| spent[0][0] <= 180 * 1_000_000);
}

test "rust.reuse built settled record splices via ProgramImage and matches fresh Facts for Kept" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    const lib_v1 = "pub fn a(x: i32) -> i32 { let f = |y: i32| y + 1; f(x) }\npub fn b(x: i32) -> i32 { x + 2 }";
    // Remove closure from `a` (creates `gone` def) and add a closure in `b` (creates `added` def).
    const lib_v2 = "pub fn a(x: i32) -> i32 { x + 3 }\npub fn b(x: i32) -> i32 { let g = |y: i32| y + 4; g(x) }";
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib_v1 });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() { let _ = app::a(1) + app::b(2); }",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/out_bin", .data = "bin" });
    const out_bin = try fs.path.join(a, &.{ rig.root, "app", "out_bin" });

    const BuiltRun = struct {
        fn checkFacts(m: A, r: Rig, db: *session.Database, own: *const verdicts.Own) !void {
            try t.expect(own.past != null);
            try t.expect(own.past.?.facts != null);
            const fresh = try @import("../rust/facts.zig").Facts.read(m, t.allocator, db, .{ .pool = r.pool });
            const edited_facts = own.past.?.facts.?;
            try t.expectEqualSlices(u128, fresh.names, edited_facts.names);
            try t.expectEqualSlices(u128, fresh.digests, edited_facts.digests);
            try t.expectEqual(r.lanes, own.past.?.lanes.len);
        }

        fn go(r: Rig, bin_path: S, verify_facts: bool) !?usize {
            var held = heap.ArenaAllocator.init(t.allocator);
            defer held.deinit();
            const m = held.allocator();
            const dir = try fs.path.join(m, &.{ r.root, "core" });
            const place: Place = try .of(m, t.io, try fs.path.join(m, &.{ r.root, "home" }), dir, .own, "");
            var l: Library = try .on(m, m, place, Rig.Maker{ .dir = dir }, r.lanes);
            defer l.close();
            var cache: Rig.graph.Cache = .{
                .until = null,
                .a = m,
                .io = t.io,
                .src_dir = try fs.path.join(m, &.{ r.root, "src" }),
                .index_dir = r.root,
            };
            const app = try fs.path.join(m, &.{ r.root, "app" });
            var options: Rig.project.Options = .{
                .dir = app,
                .goal = .targets,
                .backing = t.allocator,
                .pool = r.pool,
                .kept = .{ .library = &l, .published = cache.src_dir },
            };
            const ready: Rig.project.Ready = try .of(m, &cache, null, options);
            var witness: files.Witness = .{ .a = m, .io = t.io };
            var record: Settled = .of(t.io, r.root, @splat(0), @splat(0), &ready, app, null, "build-test");
            const compared: ?Settled.Compared = switch (try record.holds(m, r.root, ready.reader(t.io), .{
                .pool = r.pool,
            })) {
                .no, .yes => null,
                .edited => |x| x,
            };
            var program: Program = .{ .key = record.key, .compared = compared, .witness = &witness };
            defer program.close();
            options.program = &program;
            var p = try ready.open(m, &l, t.io, options, &witness);
            defer p.release();
            const db = program.db orelse blk: {
                const db = try m.create(session.Database);
                db.* = try p.front.queries(r.lanes);
                break :blk db;
            };
            const at: verdicts.At = .{
                .home = r.root,
                .base = place.key,
                .contents = if (l.dependencies) |d| d.contents else &.{},
            };
            const report = try verdicts.judge(
                m,
                t.allocator,
                t.io,
                db,
                try p.crates(m),
                &p.plan,
                at,
                &program.own,
                .{ .pool = r.pool },
                .graph,
                null,
                null,
            );
            try t.expectEqual(0, report.status());
            try t.expect(program.own.place != null);
            if (verify_facts) try checkFacts(m, r, db, &program.own);
            var front = p.front;
            try program.keep(m, t.allocator, &l, &front, db, &report, r.lanes);
            try record.keep(m, l.uses, &witness, try p.made(m), .{ .made = &.{bin_path} });
            _ = try l.keep(t.allocator);
            return if (program.own.edit) |e| e.edited.len else null;
        }
    };

    // Run 1 warms Library image, Run 2 (distinct source) writes ProgramImage + built Settled record,
    // Run 3 splices the edit removing a closure from `a` and adding a closure in `b`.
    try t.expectEqual(@as(?usize, null), try BuiltRun.go(rig, out_bin, false));
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/lib.rs",
        .data = "pub fn a(x: i32) -> i32 { let f = |y: i32| y + 10; f(x) }\npub fn b(x: i32) -> i32 { x + 2 }",
    });
    try t.expectEqual(@as(?usize, null), try BuiltRun.go(rig, out_bin, false));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib_v2 });
    try t.expectEqual(@as(?usize, 2), try BuiltRun.go(rig, out_bin, true));
}

test "rust.reuse generic associated type binding in a spliced body and new function" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "mod part; pub trait Plain { type Out; } pub trait Map { type Item<T>; } pub struct Unit; impl Plain for Unit { type Out = i32; } impl Map for Unit { type Item<T> = T; }\n";
    const base = head ++ "pub fn run() -> i32 { 1 }";
    try compareSteps(4, &.{
        .{ .lib = head ++ "pub fn run() -> i32 { 0 }", .part = "", .edited = null, .faults = false },
        .{ .lib = base, .part = "", .edited = null, .faults = false },
        .{
            .lib = head ++
                "pub fn run() -> i32 { fn take<M: Plain<Out = i32> + Map<Item<i32> = i32>>(_: M) -> i32 { 2 } take(Unit) }",
            .part = "",
            .edited = 1,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn run() -> i32 { fn bound<M: Map<Item<i32>: Copy>>(_: M) -> i32 { 3 } bound(Unit) }",
            .part = "",
            .edited = 1,
            .faults = false,
        },
        .{
            .lib = base ++ "\npub fn added<M: Map<Item<i32> = i32>>(_: M) -> i32 { 4 }",
            .part = "",
            .edited = 1,
            .faults = false,
        },
    });
}

test "rust.reuse outer local lookup in a spliced body stays inside that body and its parameters" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "mod part;\npub fn earlier(stale: i32) -> i32 { stale }\npub fn target(param: i32, #[cfg(any())] off: i32) -> i32 {";
    const tail = "}\npub fn later(other: i32) -> i32 { other }";
    try compareSteps(4, &.{
        .{ .lib = head ++ " let gone = 1; gone + param " ++ tail, .part = "", .edited = null, .faults = false },
        .{ .lib = head ++ " let gone = 2; gone + param " ++ tail, .part = "", .edited = null, .faults = false },
        // Unrelated bindings in other functions (including parameters after target, before eof) and cfg-disabled
        // parameters must not report outer_local.
        .{
            .lib = head ++ " fn inner() { stale; gone; other; off; } 1 " ++ tail,
            .part = "",
            .edited = 1,
            .faults = true,
        },
        // A live binding in the same spliced body reports outer_local; one in a closed block does not.
        .{
            .lib = head ++ " let live = 1; { let closed = 2; } fn inner() { live; closed; } 1 " ++ tail,
            .part = "",
            .edited = 1,
            .faults = true,
        },
        // A parameter of the spliced function still reports outer_local.
        .{
            .lib = head ++ " fn inner() { param; } 1 " ++ tail,
            .part = "",
            .edited = 1,
            .faults = true,
        },
        // A binding declared after the local item does not report outer_local.
        .{
            .lib = head ++ " fn inner() { after; } let after = 1; after " ++ tail,
            .part = "",
            .edited = 1,
            .faults = true,
        },
    });
}

test "rust.reuse edition 2015 splice classifies leading contextual keywords as identifiers" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    const core_2015 =
        \\#![feature(no_core,lang_items)] #![no_core] #[prelude_import] use prelude::rust_2021::*; pub mod prelude { pub mod rust_2015 { pub use crate::{Copy,Sized,Fn,FnMut,FnOnce}; } pub mod rust_2021 { pub use crate::{Copy,Sized,Fn,FnMut,FnOnce}; } }
        \\#[lang="pointee_sized"] pub trait PointeeSized {} #[lang="meta_sized"] pub trait MetaSized: PointeeSized {} #[lang="sized"] pub trait Sized: MetaSized {}
        \\#[lang="copy"] pub trait Copy {} impl Copy for i32 {} impl Copy for bool {} impl<T> Copy for &T {} #[lang="tuple_trait"] pub trait Tuple {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] pub trait FnOnce<A:Tuple> { #[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self,a:A)->Self::Output; }
        \\#[lang="fn_mut"] #[rustc_paren_sugar] pub trait FnMut<A:Tuple>: FnOnce<A> { extern "rust-call" fn call_mut(&mut self,a:A)->Self::Output; }
        \\#[lang="fn"] #[rustc_paren_sugar] pub trait Fn<A:Tuple>: FnMut<A> { extern "rust-call" fn call(&self,a:A)->Self::Output; } #[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "core/lib.rs", .data = core_2015 });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/Cargo.toml",
        .data = "[workspace]\n[package]\nname='app'\nversion='1.0.0'\nedition='2015'\n[dependencies]\ndep={path='../src/dep-1.0.0'}\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() {}" });
    for ([_]S{
        "pub fn first() -> i32 { 1 }",
        "pub fn first() -> i32 { 2 }",
    }) |lib| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib });
        const said = try rig.check(a, true);
        errdefer debug.print("{s}\n", .{said.text});
        try t.expect(!said.faults);
        try t.expectEqual(null, said.edited);
    }
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/lib.rs",
        .data = "pub fn first() -> i32 { 2 }\nasync fn added() {}",
    });
    const whole = try rig.check(a, false);
    const kept_ = try rig.check(a, true);
    errdefer debug.print("whole:\n{s}\nkept ({?d}):\n{s}\n", .{ whole.text, kept_.edited, kept_.text });
    try t.expect(whole.faults);
    try t.expect(kept_.faults);
    try t.expectEqual(null, kept_.edited);
    try t.expectEqualStrings(whole.text, kept_.text);
}

test "rust.reuse test harness crate splices body edits and falls back when test positions shift" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    const core_with_test_attr =
        \\#![feature(no_core,lang_items,rustc_attrs,decl_macro)] #![no_core] #[prelude_import] use prelude::rust_2021::*; pub mod prelude { pub mod rust_2021 { pub use crate::{Copy,Sized,Fn,FnMut,FnOnce,test}; } }
        \\#[lang="pointee_sized"] pub trait PointeeSized {} #[lang="meta_sized"] pub trait MetaSized: PointeeSized {} #[lang="sized"] pub trait Sized: MetaSized {}
        \\#[lang="copy"] pub trait Copy {} impl Copy for i32 {} impl Copy for bool {} impl<T> Copy for &T {} #[lang="tuple_trait"] pub trait Tuple {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] pub trait FnOnce<A:Tuple> { #[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self,a:A)->Self::Output; }
        \\#[lang="fn_mut"] #[rustc_paren_sugar] pub trait FnMut<A:Tuple>: FnOnce<A> { extern "rust-call" fn call_mut(&mut self,a:A)->Self::Output; }
        \\#[lang="fn"] #[rustc_paren_sugar] pub trait Fn<A:Tuple>: FnMut<A> { extern "rust-call" fn call(&self,a:A)->Self::Output; } #[lang="drop"] pub trait Drop { fn drop(&mut self); }
        \\#[rustc_builtin_macro(test)] pub macro test($t:item){}
    ;
    const test_lib =
        \\#![no_core]
        \\pub struct ExitCode;
        \\pub struct TestDescAndFn { pub desc: TestDesc, pub testfn: StaticTestFn }
        \\pub struct TestDesc {
        \\    pub name: StaticTestName,
        \\    pub ignore: bool,
        \\    pub ignore_message: Opt,
        \\    pub source_file: &'static str,
        \\    pub start_line: usize,
        \\    pub start_col: usize,
        \\    pub end_line: usize,
        \\    pub end_col: usize,
        \\    pub should_panic: ShouldPanic,
        \\    pub compile_fail: bool,
        \\    pub no_run: bool,
        \\    pub test_type: TestType,
        \\}
        \\pub struct StaticTestName(pub &'static str);
        \\pub struct StaticTestFn(pub fn() -> ());
        \\pub struct StaticBenchFn(pub fn(&mut ()) -> ());
        \\pub enum TestType { Unknown }
        \\pub enum ShouldPanic { No, Yes, YesWithMessage(&'static str) }
        \\pub enum Opt { None, Some(&'static str) }
        \\pub use Opt::*;
        \\pub fn assert_test_result(_: ()) {}
        \\pub fn test_main_env_args(_: &[&TestDescAndFn]) -> ExitCode { ExitCode }
    ;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "core/lib.rs", .data = core_with_test_attr });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "core/test.rs", .data = test_lib });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/out_test", .data = "test-bin" });
    const out_bin = try fs.path.join(a, &.{ rig.root, "app", "out_test" });
    const lib_rs = try fs.path.join(a, &.{ rig.root, "app", "src", "lib.rs" });

    const HarnessMaker = struct {
        dir: S,

        pub fn read(m: @This(), memory: A) !library_names.Read {
            var made = try @import("../rust/front.zig").Names.init(memory, &.{});
            const before = files.enter(.{ .io = t.io, .roots = &.{m.dir} });
            defer _ = files.enter(before);
            const core_crate = try made.add(.{
                .id = @fromBackingInt(0),
                .symbols = made.symbols,
                .edition = .rust2021,
                .name = "core",
                .file = try fs.path.join(memory, &.{ m.dir, "lib.rs" }),
                .read = files.Reader.read,
            });
            const core_libs = try memory.dupe(*const names.Crate, &.{core_crate});
            _ = try made.add(.{
                .id = @fromBackingInt(1),
                .symbols = made.symbols,
                .edition = .rust2021,
                .name = "test",
                .file = try fs.path.join(memory, &.{ m.dir, "test.rs" }),
                .read = files.Reader.read,
                .libraries = core_libs,
            });
            return .{ .front = made, .plan = null };
        }

        pub fn current(_: @This(), _: Rig.Uses) !bool {
            return true;
        }
    };

    const RunResult = struct { edited: ?usize, harness_nums: S };
    const HarnessRun = struct {
        fn go(alloc: A, r: Rig, bin_path: S, checked_lib_path: S) !RunResult {
            var held = heap.ArenaAllocator.init(t.allocator);
            defer held.deinit();
            const m = held.allocator();
            const dir = try fs.path.join(m, &.{ r.root, "core" });
            const place: Place = try .of(m, t.io, try fs.path.join(m, &.{ r.root, "home" }), dir, .own, "");
            var l: Library = try .on(m, m, place, HarnessMaker{ .dir = dir }, r.lanes);
            defer l.close();
            var cache: Rig.graph.Cache = .{
                .until = null,
                .a = m,
                .io = t.io,
                .src_dir = try fs.path.join(m, &.{ r.root, "src" }),
                .index_dir = r.root,
            };
            const app = try fs.path.join(m, &.{ r.root, "app" });
            var options: Rig.project.Options = .{
                .dir = app,
                .goal = .targets,
                .graph = .{ .host = Rig.graph.machine, .target = Rig.graph.machine, .testing = true },
                .backing = t.allocator,
                .pool = r.pool,
                .kept = .{ .library = &l, .published = cache.src_dir },
            };
            const ready: Rig.project.Ready = try .of(m, &cache, null, options);
            var witness: files.Witness = .{ .a = m, .io = t.io };
            var record: Settled = .of(t.io, r.root, @splat(0), @splat(0), &ready, app, null, "harness-build");
            const compared: ?Settled.Compared = switch (try record.holds(m, r.root, ready.reader(t.io), .{
                .pool = r.pool,
            })) {
                .no, .yes => null,
                .edited => |x| blk: {
                    try t.expect(x.files.get(checked_lib_path).?.kind.editable());
                    break :blk x;
                },
            };
            var program: Program = .{ .key = record.key, .compared = compared, .witness = &witness };
            defer program.close();
            options.program = &program;
            var p = try ready.open(m, &l, t.io, options, &witness);
            defer p.release();
            const db = program.db orelse blk: {
                const db = try m.create(session.Database);
                db.* = try p.front.queries(r.lanes);
                break :blk db;
            };
            const at: verdicts.At = .{
                .home = r.root,
                .base = place.key,
                .contents = if (l.dependencies) |d| d.contents else &.{},
            };
            const report = try verdicts.judge(
                m,
                t.allocator,
                t.io,
                db,
                try p.crates(m),
                &p.plan,
                at,
                &program.own,
                .{ .pool = r.pool },
                .graph,
                null,
                null,
            );
            try t.expectEqual(0, report.status());
            var nums: ArrayList(u8) = .empty;
            for (p.plan.units, p.plan.built) |unit, built| {
                if (!unit.harness or unit.target.kind != .lib) continue;
                const c = built.?;
                const v = c.view(c.column(c.harness, .place).buffer);
                for (v.tokens.tags, 0..) |tag, i| {
                    if (tag == .int_lit) try nums.print(alloc, "{s} ", .{v.word(@intCast(i))});
                }
            }
            const made_crates = try p.made(m);
            try record.noteSources(m, made_crates);
            var front = p.front;
            try program.keep(m, t.allocator, &l, &front, db, &report, r.lanes);
            try record.keep(m, l.uses, &witness, made_crates, .{ .made = &.{bin_path} });
            _ = try l.keep(t.allocator);
            return .{
                .edited = if (program.own.edit) |e| e.edited.len else null,
                .harness_nums = nums.items,
            };
        }
    };

    const head = "pub fn helper() -> i32 { 1 }\n";
    const v1 = head ++ "#[test] fn first() { let _x = 1; }\n#[test] fn second() { let _y = 2; }\n";
    const v2 = head ++ "#[test] fn first() { let _x = 2; }\n#[test] fn second() { let _y = 2; }\n";
    const v3_same_lines = head ++ "#[test] fn first() { let _x = 3; }\n#[test] fn second() { let _y = 2; }\n";
    const v4_last_multiline = head ++ "#[test] fn first() { let _x = 3; }\n#[test] fn second() {\n    let _y = 4;\n}\n";
    const v5_shifted = head ++ "#[test] fn first() {\n    let _x = 5;\n}\n#[test] fn second() { let _y = 2; }\n";
    const v6_nested = head ++ "#[test] fn first() { #[test] fn inner() {} }\n#[test] fn second() { let _y = 2; }\n";

    // Run 1 warms Library image; Run 2 writes ProgramImage + built Settled record.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = v1 });
    try t.expectEqual(@as(?usize, null), (try HarnessRun.go(a, rig, out_bin, lib_rs)).edited);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = v2 });
    const baseline = try HarnessRun.go(a, rig, out_bin, lib_rs);
    try t.expectEqual(@as(?usize, null), baseline.edited);
    // `first` is line 2 cols 12..17; `second` is line 3 cols 12..18.
    try t.expectEqualStrings("2 12 2 17 3 12 3 18 ", baseline.harness_nums);

    // Editing `first` without moving `second` splices cleanly (both lib and harness crate share lib.rs, so 1 body in
    // each or 1 in harness: lib has no #[test] active, harness has `first`).
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = v3_same_lines });
    const spliced = try HarnessRun.go(a, rig, out_bin, lib_rs);
    try t.expectEqual(@as(?usize, 1), spliced.edited);
    try t.expectEqualStrings("2 12 2 17 3 12 3 18 ", spliced.harness_nums);

    // Adding newlines inside the last `#[test]` body does not move any test's name span, so it also splices cleanly.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = v4_last_multiline });
    const last_multiline = try HarnessRun.go(a, rig, out_bin, lib_rs);
    try t.expectEqual(@as(?usize, 2), last_multiline.edited);
    try t.expectEqualStrings("2 12 2 17 3 12 3 18 ", last_multiline.harness_nums);

    // Adding newlines inside `first` shifts `second` to line 5 -> must reject splice and regenerate `__test_main`.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = v5_shifted });
    const shifted = try HarnessRun.go(a, rig, out_bin, lib_rs);
    try t.expectEqual(@as(?usize, null), shifted.edited);
    try t.expectEqualStrings("2 12 2 17 5 12 5 18 ", shifted.harness_nums);

    // Re-establish baseline ProgramImage at v2, then add a nested `#[test]` inside `first`'s body -> must reject
    // splice.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = v2 });
    try t.expectEqual(@as(?usize, null), (try HarnessRun.go(a, rig, out_bin, lib_rs)).edited);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = v6_nested });
    const nested = try HarnessRun.go(a, rig, out_bin, lib_rs);
    try t.expectEqual(@as(?usize, null), nested.edited);
    try t.expectEqualStrings("2 12 2 17 3 12 3 18 ", nested.harness_nums);
}

test "rust.reuse zero-edit compared reuses ProgramImage for unread test builds" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    const lib_v1 = "pub fn a(x: i32) -> i32 { x + 1 }\npub fn b(x: i32) -> i32 { x + 2 }";
    const lib_v2 = "pub fn a(x: i32) -> i32 { x + 10 }\npub fn b(x: i32) -> i32 { x + 20 }";
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib_v1 });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() { let _ = app::a(1) + app::b(2); }",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/out_bin", .data = "bin" });
    const out_bin = try fs.path.join(a, &.{ rig.root, "app", "out_bin" });

    const Out = struct { edited: ?usize, bodies: usize };
    const Rerun = struct {
        fn go(r: Rig, bin_path: S, reuse_on_yes: bool, verify_facts: bool) !Out {
            var held = heap.ArenaAllocator.init(t.allocator);
            defer held.deinit();
            const m = held.allocator();
            const dir = try fs.path.join(m, &.{ r.root, "core" });
            const place: Place = try .of(m, t.io, try fs.path.join(m, &.{ r.root, "home" }), dir, .own, "");
            var l: Library = try .on(m, m, place, Rig.Maker{ .dir = dir }, r.lanes);
            defer l.close();
            var cache: Rig.graph.Cache = .{
                .until = null,
                .a = m,
                .io = t.io,
                .src_dir = try fs.path.join(m, &.{ r.root, "src" }),
                .index_dir = r.root,
            };
            const app = try fs.path.join(m, &.{ r.root, "app" });
            var options: Rig.project.Options = .{
                .dir = app,
                .goal = .targets,
                .backing = t.allocator,
                .pool = r.pool,
                .kept = .{ .library = &l, .published = cache.src_dir },
            };
            const ready: Rig.project.Ready = try .of(m, &cache, null, options);
            var witness: files.Witness = .{ .a = m, .io = t.io };
            var record: Settled = .of(t.io, r.root, @splat(0), @splat(0), &ready, app, null, "rerun-test");
            const compared: ?Settled.Compared = switch (try record.holds(m, r.root, ready.reader(t.io), .{
                .pool = r.pool,
            })) {
                .no => null,
                .yes => if (reuse_on_yes) .{ .files = record.known, .edited = .empty } else null,
                .edited => |x| x,
            };
            var program: Program = .{ .key = record.key, .compared = compared, .witness = &witness };
            defer program.close();
            options.program = &program;
            var p = try ready.open(m, &l, t.io, options, &witness);
            defer p.release();
            const db = program.db orelse blk: {
                const db = try m.create(session.Database);
                db.* = try p.front.queries(r.lanes);
                break :blk db;
            };
            const at: verdicts.At = .{
                .home = r.root,
                .base = place.key,
                .contents = if (l.dependencies) |d| d.contents else &.{},
            };
            const report = try verdicts.judge(
                m,
                t.allocator,
                t.io,
                db,
                try p.crates(m),
                &p.plan,
                at,
                &program.own,
                .{ .pool = r.pool },
                .graph,
                null,
                null,
            );
            try t.expectEqual(0, report.status());
            try t.expect(program.own.place != null);
            if (verify_facts) {
                try t.expect(program.own.past != null);
                try t.expect(program.own.past.?.facts != null);
                const fresh = try @import("../rust/facts.zig").Facts.read(m, t.allocator, db, .{ .pool = r.pool });
                const edited_facts = program.own.past.?.facts.?;
                try t.expectEqualSlices(u128, fresh.names, edited_facts.names);
                try t.expectEqualSlices(u128, fresh.digests, edited_facts.digests);
                try t.expectEqual(r.lanes, program.own.past.?.lanes.len);
            }
            const made_crates = try p.made(m);
            try record.noteSources(m, made_crates);
            var front = p.front;
            try program.keep(m, t.allocator, &l, &front, db, &report, r.lanes);
            try record.keep(m, l.uses, &witness, made_crates, .{ .made = &.{bin_path} });
            _ = try l.keep(t.allocator);
            return .{
                .edited = if (program.own.edit) |e| e.edited.len else null,
                .bodies = db.memo.bodies.load(.monotonic),
            };
        }
    };

    // Run 1 warms Library image; Run 2 writes ProgramImage + built Settled record.
    try t.expectEqual(@as(?usize, null), (try Rerun.go(rig, out_bin, false, false)).edited);
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/lib.rs",
        .data = "pub fn a(x: i32) -> i32 { x + 3 }\npub fn b(x: i32) -> i32 { x + 2 }",
    });
    try t.expectEqual(@as(?usize, null), (try Rerun.go(rig, out_bin, false, false)).edited);

    // Run 3: zero source edits (`.yes`), reusing ProgramImage for an unread/rerun test build -> 0 edited, 0 bodies!
    const zero_edit = try Rerun.go(rig, out_bin, true, true);
    try t.expectEqual(@as(?usize, 0), zero_edit.edited);
    try t.expectEqual(@as(usize, 0), zero_edit.bodies);

    // Run 4: spliced edit updates Settled on disk to lib_v2 while ProgramImage still holds Run 2's snapshot.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib_v2 });
    const spliced = try Rerun.go(rig, out_bin, true, true);
    try t.expectEqual(@as(?usize, 2), spliced.edited);

    // Run 5: zero source edits since Run 4 (`.yes`) still reuses ProgramImage by splicing the diff from Run 2 -> v2.
    const rerun_after_splice = try Rerun.go(rig, out_bin, true, true);
    try t.expectEqual(@as(?usize, 2), rerun_after_splice.edited);
}
