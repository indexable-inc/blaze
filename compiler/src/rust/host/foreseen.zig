//! The files outside a package that its sources name, for a program that the build runs: a build script, a macro crate
//! and what they use. Such a program is named by the content of all that it is compiled from, and the name is needed
//! before the compiler reads anything. So the sources are searched for plain text such as `"../../assets/a.txt"`, for
//! the modules of a file found that way, and for links. Finding too much costs a hash. What is not found stays out of
//! the reader's reach (`package/reach.zig`), so it is refused with its place and never missed by the key.
const std = @import("std");
const Unit = @import("../package/units.zig").Unit;
const paths = @import("../paths.zig");
const reach = @import("../package/reach.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const path = std.fs.path;
const mem = std.mem;

/// Canonical, each once. None for a package that may name nothing outside itself.
pub fn files(a: A, io: Io, unit: Unit) ![]const S {
    const root = unit.package.workspace orelse return &.{};
    const own = try Io.Dir.cwd().realPathFileAlloc(io, unit.package.dir, a);
    // Then all of it is in the package.
    if (mem.eql(u8, own, root)) return &.{};
    // A script has its own files, and must not run again for one that only the library names.
    var w: Search = .{ .a = a, .io = io, .root = root, .own = own, .follows = unit.target.kind == .build };
    if (w.follows) {
        if (try w.real(unit.root)) |file| try w.add(file);
    } else try w.package();
    var out: std.ArrayList(S) = .empty;
    var next: usize = 0;
    while (next < w.found.count()) : (next += 1) {
        const file = w.found.keys()[next];
        const outside = w.found.values()[next];
        if (paths.isSource(file)) try w.search(file, w.follows or outside);
        if (outside) try out.append(a, file);
    }
    return out.items;
}

const Search = struct {
    a: A,
    io: Io,
    root: S,
    own: S,
    follows: bool,
    /// Whether each lies outside the package.
    found: std.StringArrayHashMapUnmanaged(bool) = .empty,

    /// All sources of the package.
    fn package(w: *Search) !void {
        var dir = try Io.Dir.cwd().openDir(w.io, w.own, .{ .iterate = true });
        defer dir.close(w.io);
        var walk = try dir.walk(w.a);
        defer walk.deinit();
        while (try walk.next(w.io)) |item| switch (item.kind) {
            // Outputs and what tools keep.
            .directory => if (item.basename[0] == '.' or mem.eql(u8, item.path, "target")) walk.leave(w.io),
            .file => if (paths.isSource(item.basename))
                try w.found.put(w.a, try path.join(w.a, &.{ w.own, item.path }), false),
            .sym_link => if (try w.real(try path.join(w.a, &.{ w.own, item.path }))) |to| try w.add(to),
            else => {},
        };
    }

    fn search(w: *Search, file: S, modules: bool) !void {
        const text = try Io.Dir.cwd().readFileAlloc(w.io, file, w.a, .limited(64 << 20));
        const here = path.dirname(file).?;
        var rest: S = text;
        while (mem.find(u8, rest, "../")) |at| {
            defer rest = rest[at + 3 ..];
            // The text can go on from the directory of the package: `concat!(env!("CARGO_MANIFEST_DIR"), "/../a.txt")`.
            const from = if (at != 0 and rest[at - 1] == '/') at - 1 else at;
            if (from != 0 and rest[from - 1] == '"') try w.quoted(if (from == at) here else w.own, rest[at..]);
        }
        if (!modules) return;
        for ([_]S{ "include!(", "include_str!(", "include_bytes!(", "path = " }) |start| {
            rest = text;
            while (mem.find(u8, rest, start)) |at| {
                rest = mem.trimStart(u8, rest[at + start.len ..], " \t\r\n");
                if (rest.len != 0 and rest[0] == '"') try w.quoted(here, rest[1..]);
            }
        }
        // A file that a path named has its modules beside it, and any other one below its name.
        const stem = file[0 .. file.len - path.extension(file).len];
        var words = mem.tokenizeAny(u8, text, " \t\r\n");
        while (words.next()) |word| {
            if (mem.eql(u8, word, "mod")) {
                const said = words.peek() orelse break;
                const name = said[0 .. mem.findScalar(u8, said, ';') orelse continue];
                for ([_]S{ here, stem }) |dir| {
                    for (paths.extensions) |ext| {
                        for ([_]S{ "", "/mod" }) |middle| {
                            try w.named(dir, try mem.concat(w.a, u8, &.{ name, middle, ext }));
                        }
                    }
                }
            }
        }
    }

    fn quoted(w: *Search, from: S, text: S) !void {
        const end = mem.findAny(u8, text, "\"\n") orelse return;
        if (text[end] == '"') try w.named(from, text[0..end]);
    }

    fn named(w: *Search, from: S, name: S) !void {
        if (name.len == 0 or name.len > Io.Dir.max_path_bytes or mem.findScalar(u8, name, 0) != null) return;
        const file = try path.resolve(w.a, &.{ from, name });
        const at = try w.real(file) orelse return;
        // A name outside the package that goes through a link stays unfound: the key would not say where the link
        // leads.
        if (mem.eql(u8, at, file) or paths.below(w.own, file) != null) try w.add(at);
    }

    fn real(w: *Search, file: S) !?S {
        return Io.Dir.cwd().realPathFileAlloc(w.io, file, w.a) catch |err| switch (err) {
            error.OutOfMemory => err,
            // Nothing is there. If the compiler needs it, it says so.
            else => null,
        };
    }

    fn add(w: *Search, file: S) !void {
        const inside = paths.below(w.own, file) != null;
        if (inside and !(w.follows and paths.isSource(file))) return;
        if (!inside and reach.hidden(paths.below(w.root, file) orelse return)) return;
        if ((try Io.Dir.cwd().statFile(w.io, file, .{ .follow_symlinks = false })).kind != .file) return;
        const slot = try w.found.getOrPut(w.a, file);
        if (!slot.found_existing) slot.value_ptr.* = !inside;
    }
};
