//! The whole library as an earlier build left it: names, item answers, checked bodies and graphs with their drops, in
//! one file that a build maps and uses in place. Ids, terms and symbols keep their values, so nothing is remapped.
//! One file for everything, and not a record for each body: reading the names again would cost a build as much as all
//! the bodies that it needs, and records would leave that.
const std = @import("std");
const dense = @import("../store/dense.zig");
const builtin = @import("builtin");
const heap_image = @import("../store/heap_image.zig");
const session = @import("../rust/session.zig");
const names = @import("../rust/names/crate.zig");
const query = @import("../rust/types/query.zig");
const Global = @import("../rust/types/ty.zig").Global;
const Options = @import("../rust/package/mod.zig").Options;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

/// Newest first. More than one compiler and target share a home, and each image is large.
const kept = 2;

pub const Root = struct {
    global: *Global,
    db: *session.Database,
    uses: @import("replay.zig").Uses = .{},
    // The last one is copied first: the others point to parts of crates.
    crates: []const *const names.Crate,
};
const sources = @import("sources");
/// What the library's answers can hold: every error that their makers name, and those of the standard library's
/// numbers and memory.
const Errors = sources.library_errors || A.Error || std.fmt.ParseIntError || error{ Overflow, Underflow, DivisionByZero, NegativeDenominator, UnexpectedRemainder };
pub const Image = heap_image.Image(Root, Errors);

const Above = struct {
    pub fn instances(_: Above, w: anytype, from: *const anyopaque) !usize {
        const Store = @import("../rust/mono/record.zig").Store;
        return w.place(Store, @as([*]const Store, @ptrCast(@alignCast(from)))[0..1]);
    }

    pub fn stored(_: Above, w: anytype, kind: query.Stored.Kind, from: *const anyopaque) !usize {
        return switch (kind) {
            inline else => |k| w.place(switch (k) {
                .checked => @import("../rust/body/stored.zig").Checked,
                .graph => @import("../rust/flow/stored.zig").Graph,
            }, @as([*]const switch (k) {
                .checked => @import("../rust/body/stored.zig").Checked,
                .graph => @import("../rust/flow/stored.zig").Graph,
            }, @ptrCast(@alignCast(from)))[0..1]),
        };
    }
};

/// Where the image of one library lies.
pub const Place = struct {
    io: Io,
    home: S,
    key: heap_image.Key,

    /// `scripts` names what makes the outputs of the library's scripts; which there are is in `Root.uses`. Taken before the library is read, so what
    /// changes meanwhile has another key at the next build.
    pub fn of(a: A, io: Io, home: S, dir: S, o: Options, scripts: S) !Place {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("library image 5");
        // Not the program: another one with the same sources writes the same image.
        h.update(&sources.library);
        text(&h, heap_image.layout_rules);
        for ([_]S{ dir, o.host, o.target, scripts }) |s| text(&h, s);
        for (o.features) |s| text(&h, s);
        h.update(&.{ @intFromBool(o.default_features), @intFromBool(o.testing), @intFromBool(o.use_lock) });
        h.update(dense.one(&try tree(a, io, dir)));
        var key: heap_image.Key = undefined;
        h.final(&key);
        return .{ .io = io, .home = home, .key = key };
    }

    fn text(h: *std.crypto.hash.Blake3, s: S) void {
        h.update(dense.one(&@as(u64, s.len)));
        h.update(s);
    }

    fn name(p: Place) [72]u8 {
        return std.fmt.bytesToHex(p.key, .lower) ++ ".library".*;
    }

    fn open(p: Place) !Io.Dir {
        const parent = try Io.Dir.openDirAbsolute(p.io, p.home, .{});
        defer parent.close(p.io);
        return parent.createDirPathOpen(p.io, ".blaze/store/library", .{ .open_options = .{ .iterate = true } });
    }

    /// `backing` serves short-lived memory, `a` all that the library learns from now on.
    pub fn load(p: Place, a: A, backing: A) !?Image {
        const dir = try p.open();
        defer dir.close(p.io);
        const image = try Image.open(p.io, dir, &p.name(), p.key, a) orelse return null;
        const root = image.root;
        root.global.library = &root.global.words;
        root.db.scratch = backing;
        root.db.above = &@import("../rust/mono/mod.zig").above;
        return image;
    }

    /// Nobody may ask the library anything meanwhile.
    /// `strange` gets the error that an answer holds and `Errors` does not have.
    pub fn save(p: Place, strange: *?anyerror, backing: A, root: Root, expected: usize) !usize {
        // `load` refuses there too, so that nothing below is part of that compiler.
        if (builtin.os.tag == .windows) return error.GapImageMapping;
        const dir = try p.open();
        defer dir.close(p.io);
        const size = try Image.save(Above{}, strange, backing, p.io, dir, &p.name(), p.key, &root, expected);
        try prune(p.io, dir);
        return size;
    }
};

/// Every name, size and time below `dir`. A file cannot change and keep its `ctime`.
fn tree(a: A, io: Io, dir: S) !u128 {
    const root = try Io.Dir.openDirAbsolute(io, dir, .{ .iterate = true });
    defer root.close(io);
    var walk = try root.walk(a);
    defer walk.deinit();
    // The order of a directory is the system's.
    var sum: u128 = 0;
    while (try walk.next(io)) |entry| {
        if (entry.kind == .directory) continue;
        const stat = try entry.dir.statFile(io, entry.basename, .{ .follow_symlinks = false });
        if (stat.kind == .sym_link) return error.LibraryHasLink;
        var h = std.crypto.hash.Blake3.init(.{});
        h.update(entry.path);
        for ([_]i128{ stat.size, stat.inode, stat.mtime.nanoseconds, stat.ctime.nanoseconds }) |n| h.update(dense.one(&n));
        var out: [16]u8 = undefined;
        h.final(&out);
        sum +%= @bitCast(out);
    }
    return sum;
}

/// The name that `Io.File.Atomic` gives a file until it is whole. A build that is killed leaves it.
fn temporary(name: S) bool {
    if (name.len != 16) return false;
    for (name) |c| if (!std.ascii.isDigit(c) and (c < 'a' or c > 'f')) return false;
    return true;
}

/// Keeps the newest images, and removes the files that killed builds left.
fn prune(io: Io, dir: Io.Dir) !void {
    const now = Io.Clock.real.now(io).nanoseconds;
    var times: [kept]i96 = @splat(std.math.minInt(i96));
    for (0..2) |round| {
        var it = dir.iterate();
        while (try it.next(io)) |entry| {
            const left = round == 0 and temporary(entry.name);
            if (!left and !std.mem.endsWith(u8, entry.name, ".library")) continue;
            // Another build can remove it first.
            const stat = dir.statFile(io, entry.name, .{}) catch |err| if (err == error.FileNotFound) continue else return err;
            const time = stat.mtime.nanoseconds;
            if (left) {
                // A younger one can belong to a build that still writes it.
                if (now - time > std.time.ns_per_hour) dir.deleteFile(io, entry.name) catch |err| if (err != error.FileNotFound) return err;
            } else if (round == 0) {
                const oldest = std.mem.findMin(i96, &times);
                times[oldest] = @max(times[oldest], time);
            } else if (time < std.mem.min(i96, &times)) {
                var seal: [256]u8 = undefined;
                for ([_]S{ entry.name, try std.fmt.bufPrint(&seal, "{s}.seal", .{entry.name}) }) |old| dir.deleteFile(io, old) catch |err| if (err != error.FileNotFound) return err;
            }
        }
    }
}

test "rust.mono an image of the library gives later sessions the same programs" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const io = t.io;
    const files = @import("files.zig");
    const Library = @import("library.zig").Library;
    const compile = @import("../rust/compile.zig");
    const mono = @import("../rust/mono/mod.zig");
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDirPath(io, "lib");
    try tmp.dir.createDirPath(io, "home");
    const home = try tmp.dir.realPathFileAlloc(io, "home", a);
    const dir = try tmp.dir.realPathFileAlloc(io, "lib", a);
    const source =
        \\#![feature(no_core,lang_items)] #![no_core]
        \\#[lang="pointee_sized"] pub trait PointeeSized {} #[lang="meta_sized"] pub trait MetaSized: PointeeSized {} #[lang="sized"] pub trait Sized: MetaSized {}
        \\#[lang="copy"] pub trait Copy {} impl Copy for i32 {} impl<T> Copy for &T {}
        \\#[lang="freeze"] pub unsafe auto trait Freeze {} #[lang="sync"] pub unsafe auto trait Sync {}
        \\#[lang="drop"] pub trait Drop { fn drop(&mut self); } #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
        \\pub struct Guard<'a>(pub &'a mut i32); impl<'a> Drop for Guard<'a> { fn drop(&mut self) { *self.0 = 40; } }
        \\pub trait Shape { fn area(&self) -> i32; } pub struct Square(pub i32); impl Shape for Square { fn area(&self) -> i32 { self.0 * self.0 } }
        \\pub fn guarded(n: i32) -> i32 { let mut x = n; { let _g = Guard(&mut x); } x + STEP }
        \\pub fn twice<T: Shape>(s: &T) -> i32 { s.area() + s.area() }
        \\pub const STEP: i32 = 2;
        \\pub static WORD: &str = "a word of the library";
        \\
    ;
    const programs = [_]S{ "base::guarded(1)", "base::twice(&base::Square(base::STEP))", "{ let s = base::Square(3); let _w = base::WORD; base::Shape::area(&s) + base::guarded(5) }" };
    const Run = struct { code: S, mapped: bool, bodies: u32, instances: usize, refused: ?anyerror };
    const run = struct {
        fn run(mem: A, root: S, lib: S, program: S) !Run {
            const place: Place = try .of(mem, t.io, root, lib, .{}, "");
            var out: Run = .{ .code = "", .mapped = true, .bodies = 0, .instances = 0, .refused = null };
            const image = place.load(mem, mem) catch |err| refused: {
                out.refused = err;
                break :refused null;
            };
            var l: Library = if (image) |x| try .mapped(mem, mem, place, x) else cold: {
                out.mapped = false;
                var front = try session.Session.init(mem, &.{});
                const before = files.enter(.{ .io = t.io, .roots = &.{lib} });
                defer _ = files.enter(before);
                _ = try front.add(.{ .id = @fromBackingInt(0), .symbols = front.symbols, .edition = .rust2024, .name = "base", .file = try std.fs.path.join(mem, &.{ lib, "lib.rs" }), .read = files.Reader.read });
                var l: Library = .{ .front = front, .plan = null, .place = place, .graph_ns = 0, .graph_instructions = 0, .names_instructions = 0 };
                _ = try l.index(mem, mem, 1);
                break :cold l;
            };
            defer l.close();
            var front = try l.program(mem, std.testing.allocator);
            defer front.lane.deinit();
            var product: mono.Product = .{ .target = @import("../codegen/executable.zig").Target.aarch64_macos.convention() };
            errdefer std.debug.print("{s}: {?s}\n", .{ program, product.fault });
            const text = try std.mem.concat(mem, u8, &.{ "#![feature(no_core)] #![no_core] #![no_main] #[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { ", program, " }" });
            try compile.onTop(mem, &front, text, null, &product, .rust2024, &.{.{ .name = "base", .crate = l.front.crates.items[0] }});
            var hits: usize = 0;
            const made = try @import("../rust/mono/native.zig").compile(mem, t.io, root, .aarch64_macos, &product.module, &hits);
            const file = try std.fs.path.join(mem, &.{ root, "program" });
            try made.write(mem, t.io, file, product.entry, "program");
            out.code = try Io.Dir.cwd().readFileAlloc(t.io, file, mem, .unlimited);
            out.bodies = l.db.?.memo.bodies.load(.monotonic);
            out.instances = mono.record.Store.fresh(l.db.?);
            _ = try l.keep(t.allocator);
            return out;
        }
    }.run;
    try tmp.dir.writeFile(io, .{ .sub_path = "lib/lib.rs", .data = source });
    var cold: [programs.len]Run = undefined;
    for (programs, &cold) |p, *c| {
        try tmp.dir.deleteTree(io, "home/.blaze");
        c.* = try run(a, home, dir, p);
        try t.expect(!c.mapped and c.bodies != 0 and c.instances != 0);
    }
    // The image of the last one lacks bodies that the others need. After each its image has them.
    for (0..2) |round| for (programs, cold, 0..) |p, c, i| {
        const again = try run(a, home, dir, p);
        try t.expect(again.mapped);
        if (round == 1 or i == 2) try t.expectEqual(0, again.instances);
        if (round == 1 or i == 2) try t.expectEqual(0, again.bodies);
        try t.expectEqualSlices(u8, c.code, again.code);
    };
    // A torn image is named, and the next one is whole.
    const place: Place = try .of(a, io, home, dir, .{}, "");
    const name = try std.fs.path.join(a, &.{ "home/.blaze/store/library", &place.name() });
    const whole = try tmp.dir.readFileAlloc(io, name, a, .unlimited);
    try tmp.dir.writeFile(io, .{ .sub_path = name, .data = whole[0 .. whole.len / 2] });
    const torn = try run(a, home, dir, programs[0]);
    try t.expectEqual(error.TornImage, torn.refused.?);
    try t.expectEqualSlices(u8, cold[0].code, torn.code);
    try t.expect((try run(a, home, dir, programs[0])).mapped);
    // An item of the same length changes.
    try tmp.dir.writeFile(io, .{ .sub_path = "lib/lib.rs", .data = try std.mem.replaceOwned(u8, a, source, "STEP: i32 = 2", "STEP: i32 = 3") });
    const changed = try run(a, home, dir, programs[0]);
    try t.expect(!changed.mapped and changed.refused == null);
    try t.expect(!std.mem.eql(u8, cold[0].code, changed.code));
}

test "rust.mono old images of the library are removed" {
    if (builtin.os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    for (0..7) |i| {
        var name: [16]u8 = undefined;
        const file = try std.fmt.bufPrint(&name, "{d}.library", .{i});
        try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = "" });
        try tmp.dir.setTimestamps(t.io, file, .{ .modify_timestamp = .{ .new = .{ .nanoseconds = @as(i96, @intCast((i * 5) % 7)) * std.time.ns_per_s } } });
    }
    const now = Io.Clock.real.now(t.io).nanoseconds;
    const rest = [_]struct { S, i96, bool }{
        .{ "0123456789abcdef", 61, false }, .{ "0123456789abcde0", 59, true },
        .{ "0123456789abcdeg", 61, true },  .{ "0123456789ABCDEF.old", 61, true },
        .{ "other", 61, true },
    };
    for (rest) |x| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = x[0], .data = "" });
        try tmp.dir.setTimestamps(t.io, x[0], .{ .modify_timestamp = .{ .new = .{ .nanoseconds = now - x[1] * std.time.ns_per_min } } });
    }
    try prune(t.io, tmp.dir);
    for (rest) |x| if (x[2]) try tmp.dir.access(t.io, x[0], .{}) else try t.expectError(error.FileNotFound, tmp.dir.access(t.io, x[0], .{}));
    // The times of the images are 0 5 3 1 6 4 2.
    for (0..7) |i| {
        var name: [16]u8 = undefined;
        const file = try std.fmt.bufPrint(&name, "{d}.library", .{i});
        if (i == 1 or i == 4) try tmp.dir.access(t.io, file, .{}) else try t.expectError(error.FileNotFound, tmp.dir.access(t.io, file, .{}));
    }
}
