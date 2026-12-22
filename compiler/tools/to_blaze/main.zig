//! Converts Zig source to Blaze source.
const std = @import("std");
const program = @import("program.zig");
const Converter = @import("convert.zig");
const names = @import("names.zig");

const usage =
    \\to_blaze count PATH [--top=N]              constructs used, most used first
    \\to_blaze convert PATH [--out=DIR] [--released] [--top=N] [--places]
    \\    writes DIR/src/*.rs, then the gaps by construct and the share converted
    \\to_blaze compare CASES --out=DIR --blaze=PROGRAM
    \\    runs every case built by Zig and, converted, by a released Blaze
    \\Run it as `zig build to-blaze -- ...`, which adds --zig=PROGRAM.
    \\
;

pub fn main(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    var buffer: [8192]u8 = undefined;
    var file = std.Io.File.stdout().writerStreaming(init.io, &buffer);
    const out = &file.interface;
    var top: usize = 40;
    var lib: []const u8 = "";
    var zig: []const u8 = "zig";
    var blaze: []const u8 = "blaze";
    var dir: []const u8 = "";
    var released = false;
    var places = false;
    var words: std.ArrayList([]const u8) = .empty;
    for (args[1..]) |arg| {
        if (std.mem.startsWith(u8, arg, "--top=")) {
            top = try std.fmt.parseInt(usize, arg[6..], 10);
        } else if (std.mem.startsWith(u8, arg, "--lib=")) {
            lib = arg[6..];
        } else if (std.mem.startsWith(u8, arg, "--zig=")) {
            zig = arg[6..];
        } else if (std.mem.startsWith(u8, arg, "--blaze=")) {
            blaze = arg[8..];
        } else if (std.mem.startsWith(u8, arg, "--out=")) {
            dir = arg[6..];
        } else if (std.mem.eql(u8, arg, "--released")) {
            released = true;
        } else if (std.mem.eql(u8, arg, "--places")) {
            places = true;
        } else try words.append(a, arg);
    }
    if (words.items.len != 2) {
        try out.writeAll(usage);
        try out.flush();
        return 2;
    }
    if (lib.len == 0) lib = try libraryOf(a, init.io, zig);
    var p = try program.Program.open(a, init.io, words.items[1], lib);
    if (std.mem.eql(u8, words.items[0], "count")) {
        try @import("census.zig").run(a, &p, out, top);
    } else if (std.mem.eql(u8, words.items[0], "convert")) {
        _ = try convert(a, &p, out, .{ .dir = dir, .released = released, .top = top, .places = places });
    } else if (std.mem.eql(u8, words.items[0], "compare") and dir.len != 0) {
        const code = try @import("compare.zig").run(a, &p, out, dir, zig, blaze);
        try out.flush();
        return code;
    } else {
        try out.writeAll(usage);
        try out.flush();
        return 2;
    }
    try out.flush();
    return 0;
}

pub const Convert = struct {
    dir: []const u8 = "",
    released: bool = false,
    top: usize = 40,
    places: bool = false,
    /// Takes in every byte written.
    hash: ?*std.hash.Wyhash = null,
};

/// Returns the number of gaps.
pub fn convert(a: std.mem.Allocator, p: *program.Program, out: *std.Io.Writer, options: Convert) !usize {
    var types: @import("types.zig").Types = .{ .a = a, .program = p };
    var c: Converter.Converter = .{ .a = a, .types = &types, .options = .{ .released = options.released } };
    for (p.files.items) |file| try c.nameFile(try types.root(file));
    // Rust paths of the files to write, and the modules each declares.
    var texts: std.array_hash_map.String([]const u8) = .empty;
    var children: std.array_hash_map.String(std.array_hash_map.String(void)) = .empty;
    try children.put(a, "", .empty);
    // What `anytype` parameters are given shows only at the calls, and those may sit in
    // functions that take `anytype` themselves: each pass before the last carries them one call deeper.
    for ([_]bool{ false, false, false, false, false, true }) |final| {
        c.restart(final);
        for (p.files.items) |file| {
            const text = try c.convertFile(file);
            if (final) try texts.put(a, try c.modulePath(file), text);
        }
    }
    const gaps = c.gap_count;
    if (options.dir.len != 0) {
        try texts.put(a, "errors", try c.errorsFile());
        if (c.support.count() != 0) try texts.put(a, "zig", try c.supportFile());
        for (texts.keys()) |path| {
            var rest = path;
            while (rest.len != 0) {
                const parent = std.fs.path.dirnamePosix(rest) orelse "";
                const slot = try children.getOrPut(a, parent);
                if (!slot.found_existing) slot.value_ptr.* = .empty;
                try slot.value_ptr.put(a, std.fs.path.basenamePosix(rest), {});
                rest = parent;
            }
        }
        for (children.keys()) |path| if (path.len != 0 and !texts.contains(path)) try texts.put(a, path, "");
        try texts.put(a, "", "");
        for (texts.keys(), texts.values()) |path, text| {
            var whole: std.ArrayList(u8) = .empty;
            try whole.appendSlice(a, text);
            if (children.get(path)) |list| for (list.keys()) |name| try whole.print(a, "pub mod {s};\n", .{name});
            if (options.hash) |h| h.update(whole.items);
            // `r#type` is the module, `type.rs` its file.
            const file = try std.mem.replaceOwned(u8, a, if (path.len == 0) "lib" else path, "r#", "");
            try write(p.io, try std.fmt.allocPrint(a, "{s}/src/{s}.rs", .{ options.dir, file }), whole.items);
        }
    }
    try c.report(out, p, options.top);
    if (options.places) try out.writeAll(c.places.items);
    return gaps;
}

pub fn write(io: std.Io, path: []const u8, text: []const u8) !void {
    const cwd = std.Io.Dir.cwd();
    try cwd.createDirPath(io, std.fs.path.dirname(path).?);
    try cwd.writeFile(io, .{ .sub_path = path, .data = text });
}

/// The library directory of a Zig, as it says itself.
fn libraryOf(a: std.mem.Allocator, io: std.Io, zig: []const u8) ![]const u8 {
    const env = try std.process.run(a, io, .{ .argv = &.{ zig, "env" } });
    const key = ".lib_dir = \"";
    const at = std.mem.find(u8, env.stdout, key) orelse return error.NoLibraryDirectory;
    const rest = env.stdout[at + key.len ..];
    return rest[0 .. std.mem.findScalar(u8, rest, '"') orelse return error.NoLibraryDirectory];
}

test {
    _ = names;
}
