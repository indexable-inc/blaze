//! What earlier builds found out about the library: item answers, checked bodies and graphs with their drops, in one
//! file that a build maps and uses in place. It lies on the image of the names (library_names.zig) and points into it.
//! Ids, terms and symbols keep their values, so nothing is remapped. One file for everything, and not a record for each
//! body, because a build needs answers of many items before the first body.
const std = @import("std");
const dense = @import("../store/dense.zig");
const builtin = @import("builtin");
const heap_image = @import("../store/heap_image.zig");
const session = @import("../rust/session.zig");
const names = @import("../rust/names/crate.zig");
const library_names = @import("library_names.zig");
pub const Place = library_names.Place;
const query = @import("../rust/types/query.zig");
const Global = @import("../rust/types/ty.zig").Global;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

pub const Root = struct {
    global: *Global,
    db: *session.Database,
    /// Every name that a program adds goes there too.
    symbols: heap_image.Grown(names.Symbols),
    /// One number for each image in the row that led to this one. The library only grows in such a row, so what lies on
    /// one of them lies on this one too; see dependencies.zig.
    row: []const u64,
};
const sources = @import("sources");
pub const Image = heap_image.Image(Root, sources.library_errors || library_names.usual_errors, 1);

pub const Above = struct {
    /// The library's own are here. Those of other crates have a file for each crate: see bodies.zig.
    bodies: bool,

    pub fn keeps(above: Above, kind: query.Stored.Kind, from: *const anyopaque) bool {
        return above.bodies or switch (kind) {
            .checked => @as(*const bodies.Checked, @ptrCast(@alignCast(from))).* != .body,
            .contracts => false,
            .graph => @as(*const graphs.Graph, @ptrCast(@alignCast(from))).* != .family,
        };
    }

    pub fn instances(_: Above, w: anytype, from: *const anyopaque) !usize {
        const Store = @import("../rust/mono/record.zig").Store;
        return w.place(Store, @as([*]const Store, @ptrCast(@alignCast(from)))[0..1]);
    }

    pub fn stored(_: Above, w: anytype, kind: query.Stored.Kind, from: *const anyopaque) !usize {
        return switch (kind) {
            inline else => |k| w.place(switch (k) {
                .checked => bodies.Checked,
                .contracts => @import("../rust/flow/contracts.zig").Answer,
                .graph => graphs.Graph,
            }, @as([*]const switch (k) {
                .checked => bodies.Checked,
                .contracts => @import("../rust/flow/contracts.zig").Answer,
                .graph => graphs.Graph,
            }, @ptrCast(@alignCast(from)))[0..1]),
        };
    }
};

/// `Above` finds these behind `*anyopaque`, and they hold squeezed bytes.
const bodies = @import("../rust/body/stored.zig");
const graphs = @import("../rust/flow/stored.zig");
pub const shaped: u64 = @import("../fast/shape.zig").all(&(bodies.Checked.Kept.squeezed ++
    graphs.Family.squeezed ++
    .{ Root, bodies.Checked, graphs.Graph, @import("../rust/mono/record.zig").Store }));

/// Where the answers on `below` lie. They point into it, so its bytes are part of their key.
pub fn placeOf(names_place: Place, below: library_names.Image) Place {
    var h = std.crypto.hash.Blake3.init(.{});
    h.update("library answers 2");
    h.update(&sources.library);
    h.update(&names_place.key);
    h.update(dense.one(&shaped));
    h.update(dense.one(&below.identity()));
    var p = names_place;
    p.kind = .library;
    h.final(&p.key);
    return p;
}

/// `backing` serves short-lived memory, `a` all that the library learns from now on.
pub fn load(p: Place, below: library_names.Image, a: A, backing: A) !?Image {
    const image = try p.map(Image, a) orelse return null;
    const root = image.root;
    below.root.symbols.* = root.symbols.it.*;
    root.global.mount(null);
    root.db.scratch = backing;
    root.db.above = &@import("../rust/mono/mod.zig").above;
    return image;
}

/// Nobody may ask the library anything meanwhile. `strange` gets the error that an answer holds and no source names.
pub fn save(p: Place, below: library_names.Image, strange: *?anyerror, backing: A, root: Root, expected: usize) !usize {
    return p.save(Image, Above{ .bodies = true }, strange, &.{below.memory}, backing, &root, expected);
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
    const programs = [_]S{
        "base::guarded(1)",
        "base::twice(&base::Square(base::STEP))",
        "{ let s = base::Square(3); let _w = base::WORD; base::Shape::area(&s) + base::guarded(5) }",
    };
    const Run = struct { code: S, mapped: bool, bodies: u32, instances: usize, refused: ?anyerror };
    const run = struct {
        fn run(mem: A, root: S, lib: S, program: S) !Run {
            const place: Place = try .of(mem, t.io, root, lib, .own, "");
            const Maker = struct {
                a: A,
                lib: S,

                pub fn read(m: @This(), memory: A) !library_names.Read {
                    var made = try @import("../rust/front.zig").Names.init(memory, &.{});
                    const before = files.enter(.{ .io = t.io, .roots = &.{m.lib} });
                    defer _ = files.enter(before);
                    _ = try made.add(.{
                        .id = @fromBackingInt(0),
                        .symbols = made.symbols,
                        .edition = .rust2024,
                        .name = "base",
                        .file = try std.fs.path.join(memory, &.{ m.lib, "lib.rs" }),
                        .read = files.Reader.read,
                    });
                    return .{ .front = made, .plan = null };
                }

                pub fn current(_: @This(), _: @import("replay.zig").Uses) !bool {
                    return true;
                }
            };
            var l: Library = try .on(mem, mem, place, Maker{ .a = mem, .lib = lib }, 1);
            var out: Run = .{
                .code = "",
                .mapped = l.image != null,
                .bodies = 0,
                .instances = 0,
                .refused = l.refused,
            };
            defer l.close();
            var front = try l.program(mem, std.testing.allocator);
            defer front.lane.deinit();
            var product: mono.Product = .{
                .target = @import("../codegen/executable.zig").Target.aarch64_macos.convention(),
            };
            errdefer std.debug.print("{s}: {?s}\n", .{ program, product.said.fault });
            const text = try std.mem.concat(
                mem,
                u8,
                &.{
                    "#![feature(no_core)] #![no_core] #![no_main] #[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { ",
                    program,
                    " }",
                },
            );
            try compile.onTop(
                mem,
                &front,
                text,
                null,
                &product,
                .rust2024,
                &.{.{ .name = "base", .crate = l.front.crates.items[0] }},
            );
            var hits: usize = 0;
            const made = try @import("../codegen/native.zig").compile(
                mem,
                t.io,
                root,
                .aarch64_macos,
                &product.module,
                &hits,
            );
            const file = try std.fs.path.join(mem, &.{ root, "program" });
            try made.write(mem, t.io, file, product.entry, "program");
            out.code = try Io.Dir.cwd().readFileAlloc(t.io, file, mem, .unlimited);
            out.bodies = l.db.?.memo.bodies.load(.monotonic);
            out.instances = mono.record.Store.fresh(l.db.?);
            // Nothing but the symbols changes in the layer below, or the one on it would point to something else.
            const lower = l.names.?;
            const file_name = blk: {
                var buf: Place.Name = .{};
                break :blk try std.fs.path.join(mem, &.{ root, @import("image_room.zig").place, place.name(&buf) });
            };
            const saved = try Io.Dir.cwd().readFileAlloc(t.io, file_name, mem, .unlimited);
            try t.expectEqual(0, try lower.changed(t.allocator, saved, &lower.root.symbols.table));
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
    for (0..2) |round| {
        for (programs, cold, 0..) |p, c, i| {
            const again = try run(a, home, dir, p);
            try t.expect(again.mapped);
            if (round == 1 or i == 2) try t.expectEqual(0, again.instances);
            if (round == 1 or i == 2) try t.expectEqual(0, again.bodies);
            try t.expectEqualSlices(u8, c.code, again.code);
        }
    }
    // An image that is cut short or has a wrong byte is named, and the next one is whole.
    const place: Place = try .of(a, io, home, dir, .own, "");
    for ([_]@FieldType(Place, "kind"){ .names, .library }) |kind| {
        for ([_]enum { half, page, byte }{ .half, .page, .byte }) |damage| {
            const store = try place.open();
            defer store.close(io);
            const lower = (try place.map(library_names.Image, a)).?;
            const at = switch (kind) {
                .names => place,
                .library => placeOf(place, lower),
                .below, .dependencies, .program => unreachable,
            };
            const lower_sum = lower.identity();
            lower.close();
            var buf: Place.Name = .{};
            const name = at.name(&buf);
            const whole = try store.readFileAlloc(io, name, a, .unlimited);
            if (damage == .byte) whole[whole.len / 2] ^= 1;
            try store.writeFile(io, .{ .sub_path = name, .data = whole[0..switch (damage) {
                .half => whole.len / 2,
                .page => whole.len - std.heap.page_size_max,
                .byte => whole.len,
            }] });
            const torn = try run(a, home, dir, programs[0]);
            try t.expectEqual(error.TornImage, torn.refused.?);
            try t.expectEqualSlices(u8, cold[0].code, torn.code);
            // Answers point into the file of names. They serve again if it was made again with the same bytes, and only
            // then.
            const other = kind == .library or lower_sum != blk: {
                const now = (try place.map(library_names.Image, a)).?;
                defer now.close();
                break :blk now.identity();
            };
            try t.expectEqual(other, !torn.mapped);
            try t.expect((try run(a, home, dir, programs[0])).mapped);
        }
    }
    // An item of the same length changes.
    try tmp.dir.writeFile(io, .{
        .sub_path = "lib/lib.rs",
        .data = try std.mem.replaceOwned(u8, a, source, "STEP: i32 = 2", "STEP: i32 = 3"),
    });
    const changed = try run(a, home, dir, programs[0]);
    try t.expect(!changed.mapped and changed.refused == null);
    try t.expect(!std.mem.eql(u8, cold[0].code, changed.code));
    // Only a name changes, and a program finds the new one.
    try tmp.dir.writeFile(io, .{
        .sub_path = "lib/lib.rs",
        .data = try std.mem.replaceOwned(u8, a, source, "guarded", "watched"),
    });
    const renamed = try run(a, home, dir, "base::watched(1)");
    try t.expect(!renamed.mapped and renamed.refused == null);
}
