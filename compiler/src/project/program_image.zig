//! The crates of the program itself, as the last whole check without a fault read them, in one file that the next check
//! maps. An edit of a body goes into them (`names/splice.zig`), and nothing else of theirs is read again. After any
//! other edit they are read from their sources as if this file was not there.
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

/// A file that the check read, or did not find.
const File = struct { path: S, is: ?files.Witness.Identity };

pub const Root = struct {
    symbols: heap_image.Grown(names.Symbols),
    global: *Global,
    /// Nobody asked it anything. It knows where impls are.
    db: *session.Database,
    files: []const File,
    base: reuse.Base,
};
pub const Image = heap_image.Image(Root, sources.library_errors || library_names.usual_errors, 3);
/// So many bodies that differ from the image cost more than a new one.
const most = 32;
/// One package needs one.
const kept = 8;

pub const Program = struct {
    /// Which files changed since the last check without a fault.
    record: *const Settled,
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
        h.update(&p.record.key);
        h.update(dense.one(&lower.identity()));
        const above: u64 = if (l.dependencies) |d| (d.image orelse return null).identity() else 0;
        h.update(dense.one(&above));
        h.update(dense.one(&@as(u64, lanes)));
        h.final(&place.key);
        place.kind = .program;
        return place;
    }

    /// Gives `plan` and `front` all crates that they still lack. False where those have to be read.
    pub fn put(p: *Program, a: A, backing: A, l: *const Library, plan: *session.Plan, front: *session.Session, reader: files.Reader, lanes: usize) !bool {
        if (p.record.before.count() == 0) return false;
        const place = p.placeOf(l, lanes) orelse return false;
        const dir = try place.open();
        defer dir.close(place.io);
        var buf: Place.Name = .{};
        const image = Image.open(place.io, dir, place.name(&buf), place.key, a) catch |err| {
            p.refused = err;
            return false;
        } orelse return false;
        const symbols = front.symbols;
        const before = symbols.*;
        symbols.* = image.root.symbols.it.*;
        p.edit(a, backing, image.root, plan, front, reader) catch |err| {
            symbols.* = before;
            image.close();
            if (err != error.NotSpliced) return err;
            return false;
        };
        p.image = image;
        p.db = image.root.db;
        return true;
    }

    fn edit(p: *Program, a: A, backing: A, root: *Root, plan: *session.Plan, front: *session.Session, reader: files.Reader) !void {
        const db = root.db;
        const lower = front.base.?;
        const own = db.crates[lower.crates.len..];
        if (root.files.len != p.record.before.count()) return error.NotSpliced;
        var texts: std.StringHashMapUnmanaged(S) = .empty;
        var witness: files.Witness = .{ .a = a, .io = reader.io };
        var again = reader;
        again.witness = &witness;
        for (root.files) |file| {
            const row = p.record.before.get(file.path) orelse return error.NotSpliced;
            const is: ?files.Witness.Identity = if (row.kind == 0) null else row.is;
            if (!p.record.edited.contains(file.path) and std.meta.eql(is, file.is)) continue;
            if (row.kind != 2) return error.NotSpliced;
            // Whoever checks it reads it again and says why it cannot be read.
            const text = again.bytes(a, file.path) catch |err| return if (err == error.OutOfMemory) err else error.NotSpliced;
            try texts.put(a, file.path, text);
        }
        var scratch: Scratch = .init(backing);
        defer scratch.deinit();
        db.scratch = backing;
        db.base = lower;
        db.index.base = &lower.index;
        db.above = &@import("../rust/mono/mod.zig").above;
        root.global.mount(lower.types.global);
        var edited: std.ArrayList(session.Def) = .empty;
        var found: usize = 0;
        if (texts.count() != 0) for (own) |c| {
            const crate = @constCast(c);
            var all: std.ArrayList(@import("../rust/ids.zig").Buffer) = .empty;
            var it = crate.texts.iterator();
            while (it.next()) |e| if (texts.contains(e.value_ptr.file)) try all.append(a, e.key_ptr.*);
            for (all.items) |b| {
                const out = try splice.into(a, &scratch, crate, b, texts.get(crate.texts.get(b).?.file).?);
                found += 1;
                try edited.appendSlice(a, out.functions);
                if (edited.items.len > most) return error.NotSpliced;
                for (out.nested) |d| _ = try db.places.getOrPutValue(a, .{ .crate = d.crate, .place = c.row(d).place }, d);
            }
        };
        if (texts.count() != 0 and found == 0) return error.NotSpliced;
        // Nothing fails from here on but for memory.
        for (root.files) |file| if (!texts.contains(file.path)) {
            const row = p.record.before.get(file.path).?;
            try p.witness.files.put(p.witness.a, file.path, if (row.kind == 0) null else row.is);
        };
        for (witness.files.keys(), witness.files.values()) |file, is| try p.witness.files.put(p.witness.a, file, is);
        var at: usize = 0;
        for (plan.built, plan.needed) |*built, needed| if (needed and built.* == null) {
            if (at == own.len) return error.InvalidCrateOrder;
            built.* = own[at];
            at += 1;
        };
        if (at != own.len) return error.InvalidCrateOrder;
        try front.crates.appendSlice(front.a, own);
        front.global = root.global;
        p.own.edit = .{ .base = &root.base, .edited = edited.items };
    }

    /// Whether the next check gets more from a new image. Not while those below it are about to change.
    fn wanted(p: *const Program, l: *const Library) bool {
        if (p.image != null or l.image == null or l.db.?.memo.bodies.load(.monotonic) != 0) return false;
        return if (l.dependencies) |d| !d.grown() else true;
    }

    /// After a check that found and skipped nothing. `db` is what it asked.
    pub fn keep(p: *const Program, a: A, backing: A, l: *const Library, front: *session.Session, db: *const session.Database, lanes: usize) !void {
        if (!p.wanted(l) or p.witness.unsure) return;
        const place = p.placeOf(l, lanes) orelse return;
        const base = try check.base(a, backing, db, &(p.own.past orelse return)) orelse return;
        const own = db.crates[front.base.?.crates.len..];
        var raw: std.StringHashMapUnmanaged(void) = .empty;
        for (own) |c| for (c.raw.items) |file| try raw.put(a, file, {});
        for (own) |c| try splice.prepare(backing, @constCast(c), &raw);
        // One that has no answers and no terms.
        front.global = null;
        const fresh = try a.create(session.Database);
        fresh.* = try front.queries(@intCast(lanes));
        fresh.index = db.index;
        // They come from terms.
        for (fresh.index.shapes) |*shape| shape.store(0, .monotonic);
        fresh.indexed = true;
        // An edited closure stands elsewhere, and growing copies all.
        try fresh.places.ensureUnusedCapacity(a, 1024);
        const list = try a.alloc(File, p.witness.files.count());
        for (list, p.witness.files.keys(), p.witness.files.values()) |*to, file, is| to.* = .{ .path = file, .is = is };
        const dir = try place.open();
        defer dir.close(place.io);
        var buf: Place.Name = .{};
        const root: Root = .{ .symbols = .{ .it = front.symbols }, .global = front.global.?, .db = fresh, .files = list, .base = base };
        var strange: ?anyerror = null;
        const below = [_][]const u8{ l.names.?.memory, if (l.dependencies) |d| d.image.?.memory else &.{} };
        _ = try Image.save(library_image.Above{}, &strange, &below, backing, place.io, dir, place.name(&buf), place.key, &root, 0);
        try library_names.prune(place.io, dir, ".program", kept);
    }
};

test "rust.reuse a check of edited bodies in the image of a program says the same as one from nothing" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const project = @import("package.zig");
    const graph = @import("../rust/package/mod.zig");
    const Uses = @import("replay.zig").Uses;
    const WorkPool = @import("../fast/work_pool.zig").WorkPool;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const core =
        \\#![feature(no_core,lang_items)] #![no_core] #[prelude_import] use prelude::rust_2021::*; pub mod prelude { pub mod rust_2021 { pub use crate::{Copy,Sized,Fn,FnMut,FnOnce}; } }
        \\#[lang="pointee_sized"] pub trait PointeeSized {} #[lang="meta_sized"] pub trait MetaSized: PointeeSized {} #[lang="sized"] pub trait Sized: MetaSized {}
        \\#[lang="copy"] pub trait Copy {} impl Copy for i32 {} impl Copy for bool {} impl<T> Copy for &T {} #[lang="tuple_trait"] pub trait Tuple {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] pub trait FnOnce<A:Tuple> { #[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self,a:A)->Self::Output; }
        \\#[lang="fn_mut"] #[rustc_paren_sugar] pub trait FnMut<A:Tuple>: FnOnce<A> { extern "rust-call" fn call_mut(&mut self,a:A)->Self::Output; }
        \\#[lang="fn"] #[rustc_paren_sugar] pub trait Fn<A:Tuple>: FnMut<A> { extern "rust-call" fn call(&self,a:A)->Self::Output; } #[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const head = "mod part; pub trait Of { fn of(&self)->i32; } pub struct One(pub i32); impl Of for One { fn of(&self)->i32 {self.0} }\npub fn with<F:Fn(i32)->i32>(f:F)->i32 {f(1)} pub fn some()->impl Of {";
    const tail = "}\npub fn uses()->i32 {some().of()} pub fn takes(x:&'static i32)->&'static i32 {x}\npub fn last()->i32 {";
    const part = "pub fn inner()->i32 {crate::uses()}";
    const same = head ++ "One(1)" ++ tail ++ "3}";
    const main = "use app::Of; fn main() { let _x=app::some().of(); }";
    const Step = struct { lib: S = same, part: S = part, main: S = main, edited: ?usize };
    const steps = [_]Step{
        // The image of the library is written, and then that of the program: a check that knows all crates leaves none.
        .{ .edited = null },
        .{ .edited = null },
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| 2)}", .edited = null },
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| 4)}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "/* moved */ with(|x| x)}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| 2)}", .edited = 0 },
        // One more closure is a definition that the image lacks.
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y| x))}", .edited = null },
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y| y))}", .part = "pub fn inner()->i32 { 7}", .edited = 2 },
        // Faults, with where they are.
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y|\n  true))}", .edited = 1 },
        // A name that is not there.
        .{ .lib = head ++ "One(1)" ++ tail ++ "nothing(); with(|x| with(|y| 1))}", .edited = null },
        .{ .lib = head ++ "One(1)" ++ tail ++ "let z=3; let _y=takes(&z); with(|x| with(|y| 1))}", .main = "use app::Of; fn main() { let _x: bool=app::some().of(); }", .edited = 2 },
        // The type behind `impl Of` is what others read of this body.
        .{ .lib = "pub struct Two; impl Of for Two { fn of(&self)->i32 {2} }" ++ head ++ "One(1)" ++ tail ++ "3}", .edited = null },
        .{ .lib = "pub struct Two; impl Of for Two { fn of(&self)->i32 {2} }" ++ head ++ "Two" ++ tail ++ "3}", .edited = 1 },
        .{ .lib = "pub struct Two; impl Of for Two { fn of(&self)->i32 {2} }" ++ head ++ "3" ++ tail ++ "3}", .edited = 1 },
        // More than bodies.
        .{ .lib = same ++ " pub fn new()->i32 {uses()}", .edited = null },
        .{ .lib = same ++ " pub fn new()->i32 {part::inner()}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "struct In; 3}", .edited = null },
        .{ .lib = head ++ "One(1)" ++ tail ++ "3", .edited = null },
        .{ .edited = null },
    };
    const Maker = struct {
        dir: S,
        pub fn read(m: @This(), memory: A) !library_names.Read {
            var made = try @import("../rust/front.zig").Names.init(memory, &.{});
            const before = files.enter(.{ .io = t.io, .roots = &.{m.dir} });
            defer _ = files.enter(before);
            _ = try made.add(.{ .id = @fromBackingInt(0), .symbols = made.symbols, .edition = .rust2021, .name = "core", .file = try std.fs.path.join(memory, &.{ m.dir, "lib.rs" }), .read = files.Reader.read });
            return .{ .front = made, .plan = null };
        }
        pub fn current(_: @This(), _: Uses) !bool {
            return true;
        }
    };
    for ([_]S{ "core", "app/src", "src", "home" }) |dir| try tmp.dir.createDirPath(t.io, dir);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "core/lib.rs", .data = core });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data = "[workspace]\n[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n" });
    const pool = try WorkPool.initWithArena(t.allocator, t.io, 2, 0);
    defer pool.deinit();
    for (steps, 0..) |step, n| {
        for ([_][2]S{ .{ "app/src/lib.rs", step.lib }, .{ "app/src/part.rs", step.part }, .{ "app/src/main.rs", step.main } }) |f|
            try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
        var said: [2]S = undefined;
        for (&said, [_]bool{ false, true }) |*to, keeping| {
            var held = std.heap.ArenaAllocator.init(t.allocator);
            defer held.deinit();
            const mem = held.allocator();
            const dir = try std.fs.path.join(mem, &.{ root, "core" });
            const place: Place = try .of(mem, t.io, try std.fs.path.join(mem, &.{ root, "home" }), dir, .{}, "");
            var l: Library = try .on(mem, mem, place, Maker{ .dir = dir }, 2);
            defer l.close();
            var cache: graph.Cache = .{ .a = mem, .io = t.io, .src_dir = try std.fs.path.join(mem, &.{ root, "src" }), .index_dir = root };
            const app = try std.fs.path.join(mem, &.{ root, "app" });
            var options: project.Options = .{ .dir = app, .goal = .targets, .backing = t.allocator, .pool = pool, .kept = .{ .library = &l, .published = cache.src_dir } };
            const ready: project.Ready = try .of(mem, &cache, null, options);
            var witness: files.Witness = .{ .a = mem, .io = t.io };
            var record: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, app, null);
            var program: Program = .{ .record = &record, .witness = &witness };
            defer program.close();
            if (keeping) {
                _ = try record.holds(mem, root, ready.sources, .{ .pool = pool });
                options.program = &program;
            }
            var p = ready.open(mem, &l, t.io, options, &witness) catch |err| {
                to.* = @errorName(err);
                continue;
            };
            defer p.release();
            var db = program.db orelse blk: {
                const db = try mem.create(session.Database);
                db.* = try p.front.queries(2);
                break :blk db;
            };
            const at: ?verdicts.At = if (keeping) .{ .home = root, .base = place.key } else null;
            const report = try verdicts.judge(mem, t.allocator, t.io, db, try p.crates(mem), &p.plan, p.keys, at, if (keeping) &program.own else null, .{ .pool = pool });
            var out: std.Io.Writer.Allocating = .init(a);
            try @import("report.zig").write(mem, &out.writer, root, "app", report);
            to.* = out.written();
            if (keeping) {
                errdefer std.debug.print("step {d}: {?t}\n{s}\n", .{ n, program.refused, to.* });
                try t.expect(program.refused == null);
                try t.expectEqual(step.edited, if (program.own.edit) |e| e.edited.len else null);
                // The rest is not asked again.
                if (step.edited) |k| try t.expect(db.memo.bodies.load(.monotonic) <= k + 4);
                if (report.status() == 0) {
                    var front = p.front;
                    try record.keep(mem, l.uses, &witness, try p.made(mem));
                    try program.keep(mem, t.allocator, &l, &front, db, 2);
                }
                _ = try l.keep(t.allocator);
            }
        }
        errdefer std.debug.print("step {d}\n", .{n});
        try t.expectEqualStrings(said[0], said[1]);
    }
}
