//! What build scripts ask a program to link: the archives that they made, and the system's libraries.
const std = @import("std");
const names = @import("../rust/names/crate.zig");
const links = @import("../rust/mono/linked.zig");
const Archive = @import("../rust/mono/mod.zig").Archive;
const Import = @import("../ir/ssa/mod.zig").Import;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;

/// `[KIND[:MODIFIERS]=]NAME[:RENAME]`, as rustc reads it.
const Wanted = struct {
    name: S,
    /// `any`: an archive, or else a library of the system.
    kind: enum { any, static, dylib, framework } = .any,
    whole: bool = false,
    /// `+verbatim`: the name is that of the file, as `libonig.so.5`.
    verbatim: bool = false,

    fn parse(text: S) ?Wanted {
        var w: Wanted = .{ .name = text };
        if (mem.findScalar(u8, text, '=')) |eq| {
            w.name = text[eq + 1 ..];
            var parts = mem.splitScalar(u8, text[0..eq], ':');
            // A `raw-dylib` is only for Windows.
            w.kind = std.meta.stringToEnum(@TypeOf(w.kind), parts.first()) orelse return null;
            if (parts.next()) |all| {
                var each = mem.splitScalar(u8, all, ',');
                while (each.next()) |m| {
                    if (mem.eql(u8, m, "+whole-archive")) {
                        w.whole = true;
                    } else if (mem.eql(u8, m, "+verbatim")) {
                        w.verbatim = true;
                    }
                }
            }
        }
        if (mem.findScalar(u8, w.name, ':')) |colon| w.name = w.name[colon + 1 ..];
        return if (w.name.len == 0) null else w;
    }

    /// Returns the target library name for a Windows `raw-dylib[:modifiers]=NAME[:RENAME]` link spec.
    fn rawDylib(text: S) ?S {
        const eq = mem.findScalar(u8, text, '=') orelse return null;
        var parts = mem.splitScalar(u8, text[0..eq], ':');
        if (!mem.eql(u8, parts.first(), "raw-dylib")) return null;
        var name = text[eq + 1 ..];
        if (mem.findScalar(u8, name, ':')) |colon| name = name[colon + 1 ..];
        return if (name.len == 0) null else name;
    }
};

pub const Missing = struct { crate: S, library: S, static: bool };
pub const Found = struct {
    archives: []const Archive,
    libraries: *std.StringArrayHashMapUnmanaged(void),
    crates: []const *const names.Crate,
    /// Of an ELF image: the shared libraries by the name that a script or `#[link]` gives, in the order found.
    needed: *ArrayList(Needed),
    /// Every `rustc-link-search` of the scripts, where `#[link]` names are looked for too.
    dirs: []const S,
    /// `raw-dylib` library names declared by build scripts, kept for whole-program openness checks.
    raw_dylibs: []const S = &.{},
};
pub const Needed = @import("../codegen/common.zig").Needed;

/// Those of `root` and of all that it depends on, each before what it depends on. `missing` is set where a script
/// asks for a library that is not there.
pub fn find(a: A, io: Io, root: *const names.Crate, target: links.Target, missing: *?Missing) !Found {
    var walk: Walk = .{
        .a = a,
        .io = io,
        .target = target,
        .libraries = try a.create(std.StringArrayHashMapUnmanaged(void)),
        .needed = try a.create(ArrayList(Needed)),
    };
    walk.libraries.* = .empty;
    walk.needed.* = .empty;
    try walk.visit(root, missing);
    return .{
        .archives = walk.found.items,
        .libraries = walk.libraries,
        .crates = walk.seen.keys(),
        .needed = walk.needed,
        .dirs = walk.dirs.items,
        .raw_dylibs = walk.raw_dylibs.items,
    };
}

/// The first import whose library is found nowhere. Where the program is for this Linux, a bare `#[link]` name is
/// looked for as a script's is, and joins `found.needed`.
pub fn unresolved(
    a: A,
    io: Io,
    module: *const @import("../ir/ssa/mod.zig").Module,
    found: Found,
    target: links.Target,
) !?Import {
    each: for (module.extern_syms.items, 0..) |symbol, i| {
        const import = try Import.parse(symbol);
        if (import.found()) continue;
        // An archive gave it.
        for (module.definitions.items) |d| if (d.sym == i) continue :each;
        const name = import.library.?;
        for (found.needed.items) |n| if (mem.eql(u8, n.name, name)) continue :each;
        if (sonames.here(target)) {
            if (try sonames.find(a, io, name, false, found.dirs)) |soname| {
                try found.needed.append(a, .{ .name = name, .soname = soname });
                continue;
            }
        }
        return import;
    }
    return null;
}

const sonames = @import("sonames.zig");

test {
    _ = sonames;
}

fn archiveNames(a: A, target: links.Target, name: S) ![]const S {
    const gnu = try std.fmt.allocPrint(a, "lib{s}.a", .{name});
    const files = try a.alloc(S, if (target == .win64) 2 else 1);
    files[files.len - 1] = gnu;
    if (target == .win64) files[0] = try mem.concat(a, u8, &.{ name, ".lib" });
    return files;
}

const Walk = struct {
    a: A,
    io: Io,
    seen: std.AutoArrayHashMapUnmanaged(*const names.Crate, void) = .empty,
    paths: std.StringHashMapUnmanaged(void) = .empty,
    found: ArrayList(Archive) = .empty,
    target: links.Target,
    libraries: *std.StringArrayHashMapUnmanaged(void),
    needed: *ArrayList(Needed),
    dirs: ArrayList(S) = .empty,
    raw_dylibs: ArrayList(S) = .empty,

    fn visit(w: *Walk, c: *const names.Crate, missing: *?Missing) !void {
        if ((try w.seen.getOrPut(w.a, c)).found_existing) return;
        for (c.outside_body_key.link_dirs) |dir| try w.dirs.append(w.a, place(dir) orelse continue);
        each: for (c.outside_body_key.links) |text| {
            if (Wanted.rawDylib(text)) |raw_name| {
                try w.raw_dylibs.append(w.a, raw_name);
                continue;
            }
            const wanted = Wanted.parse(text) orelse continue;
            const files = try archiveNames(w.a, w.target, wanted.name);
            if (wanted.kind == .any or wanted.kind == .static) {
                for (c.outside_body_key.link_dirs) |dir| {
                    for (files) |file| {
                        const path = try std.fs.path.join(w.a, &.{ place(dir) orelse continue, file });
                        if ((try w.paths.getOrPut(w.a, path)).found_existing) continue :each;
                        const bytes = Io.Dir.cwd().readFileAlloc(
                            w.io,
                            path,
                            w.a,
                            .limited(1 << 30),
                        ) catch |err| switch (err) {
                            error.FileNotFound, error.NotDir => {
                                _ = w.paths.remove(path);
                                continue;
                            },
                            else => return err,
                        };
                        try w.found.append(w.a, .{
                            .name = wanted.name,
                            .bytes = bytes,
                            .whole = wanted.whole,
                            .crate = @backingInt(c.options.id),
                        });
                        continue :each;
                    }
                }
            }
            if (wanted.kind != .static) {
                const path = try links.installed(w.a, wanted.name, wanted.kind == .framework, w.target) orelse continue;
                if ((Import{ .library = path, .name = "" }).found()) {
                    try w.libraries.put(w.a, path, {});
                    continue;
                }
                // The loader of Linux opens a library by the name that its file gives itself.
                if (sonames.here(w.target)) {
                    if (try sonames.find(w.a, w.io, wanted.name, wanted.verbatim, w.dirs.items)) |soname| {
                        try w.needed.append(w.a, .{ .name = wanted.name, .soname = soname });
                        continue;
                    }
                }
            }
            if (missing.* == null) {
                missing.* = .{ .crate = c.options.name, .library = wanted.name, .static = wanted.kind == .static };
            }
        }
        for (c.options.deps) |dep| try w.visit(dep.crate, missing);
    }
};

/// What stops the image on this macOS: a library that is not here, or a name that none has. The loader would say
/// it only when the program starts.
pub fn absent(a: A, imports: []const []u8, libraries: []const S) !?struct { library: S = "", name: ?S = null } {
    const system: @import("../fast/system_exports.zig").Exports = try .open(a);
    for (libraries) |path| if (!system.has(path)) return .{ .library = path };
    const own = [_]S{"/usr/lib/libSystem.B.dylib"};
    each: for (imports) |symbol| {
        const import = try Import.parse(symbol);
        if (import.weak or import.fromHost()) continue;
        const name = import.literal() orelse try mem.concat(a, u8, &.{ "_", import.name });
        if (import.library) |path| {
            if (!system.has(path)) return .{ .library = path };
            if (try system.exports(path, name)) continue;
        } else for ([_][]const S{ &own, libraries }) |paths| {
            for (paths) |path| if (try system.exports(path, name)) continue :each;
        }
        return .{ .name = import.name };
    }
    return null;
}

/// Null for a directory that holds other things.
fn place(text: S) ?S {
    const eq = mem.findScalar(u8, text, '=') orelse return text;
    const kind = std.meta.stringToEnum(enum { native, all, dependency, crate, framework }, text[0..eq]) orelse
        return text;
    return switch (kind) {
        .native, .all => text[eq + 1 ..],
        .dependency, .crate, .framework => null,
    };
}

test "project.archives lines that ask for a library" {
    const t = std.testing;
    for ([_]struct { S, ?Wanted }{
        .{ "static=x", .{ .name = "x", .kind = .static } },
        .{ "static:+whole-archive,-bundle=x", .{ .name = "x", .kind = .static, .whole = true } },
        .{ "static=x:y", .{ .name = "y", .kind = .static } },
        .{ "x", .{ .name = "x" } },
        .{ "dylib=x", .{ .name = "x", .kind = .dylib } },
        .{ "framework=Security", .{ .name = "Security", .kind = .framework } },
        .{ "raw-dylib=x", null },
        .{ "static=", null },
    }) |case| try t.expectEqualDeep(case[1], Wanted.parse(case[0]));
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    try t.expectEqualDeep(
        @as([]const S, &.{ "answer.lib", "libanswer.a" }),
        try archiveNames(arena.allocator(), .win64, "answer"),
    );
    try t.expectEqualDeep(@as([]const S, &.{"libanswer.a"}), try archiveNames(arena.allocator(), .sysv, "answer"));
    try t.expectEqualStrings("/a=b", place("/a=b").?);
    try t.expectEqualStrings("/a", place("native=/a").?);
    try t.expectEqual(null, place("dependency=/a"));
    try t.expectEqualStrings("x", Wanted.rawDylib("raw-dylib=x").?);
    try t.expectEqualStrings("y", Wanted.rawDylib("raw-dylib:+verbatim=x:y").?);
    try t.expectEqual(null, Wanted.rawDylib("raw-dylib="));
    try t.expectEqual(null, Wanted.rawDylib("dylib=x"));
}

test "project.archives a bare name is found in the libraries that a program loads" {
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    const t = std.testing;
    const mono = @import("../rust/mono/mod.zig");
    const compile = @import("../rust/compile.zig");
    const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    // Of libobjc, of CoreFoundation, and of libSystem.
    const source = start ++
        \\unsafe extern "C" { fn sel_registerName(x: *const u8) -> usize; fn CFAbsoluteTimeGetCurrent() -> f64; fn abs(x: i32) -> i32; }
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
        \\    unsafe { if sel_registerName(&97u8 as *const u8) != 0 && CFAbsoluteTimeGetCurrent() > 1.0 { abs(-37) } else { 1 } }
        \\}
    ;
    const objc = "/usr/lib/libobjc.A.dylib";
    const foundation = "/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation";
    for ([_]struct { []const []const u8, ?[]const u8 }{
        .{ &.{ objc, foundation }, null },
        .{ &.{ objc, foundation, "/usr/lib/libnone.dylib" }, "/usr/lib/libnone.dylib" },
        .{ &.{objc}, "CFAbsoluteTimeGetCurrent" },
        .{ &.{}, "sel_registerName" },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        try compile.single(a, source, null, &out);
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
        const file = try std.fs.path.join(a, &.{ home, "program" });
        var hits: usize = 0;
        var image = try @import("../codegen/native.zig").compile(a, t.io, home, .aarch64_macos, &out.module, &hits);
        const machine = &image.aarch64_macos;
        machine.libraries = case[0];
        const missing = try absent(a, machine.extern_syms.items, case[0]);
        if (case[1]) |what| {
            try t.expectEqualStrings(what, missing.?.name orelse missing.?.library);
        } else {
            try t.expectEqual(null, missing);
        }
        try image.write(a, t.io, file, out.entry, "program");
        const got = try std.process.run(a, t.io, .{ .argv = &.{file} });
        // The loader runs what the check accepts and never starts without a library. A name that no library of the
        // program has it may still find: in one that another library loaded, which differs between versions of macOS.
        if (case[1]) |what| {
            if (what[0] == '/') try t.expect(got.term == .signal);
        } else try t.expectEqual(37, got.term.exited);
    }
}

test "project.archives only the declared host symbol can link without a definition" {
    const t = std.testing;
    const mono = @import("../rust/mono/mod.zig");
    const compile = @import("../rust/compile.zig");
    const start = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    const source = start ++
        \\#[link(kind = "host")]
        \\unsafe extern "C" { #[link_name = "provided_by_loader"] fn callback() -> i32; }
        \\unsafe extern "C" { fn unrelated_missing_symbol(); }
    ;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var unsupported: mono.Product = .{ .cfg = &.{.{ .key = "target_os", .value = "windows" }} };
    try t.expectError(error.NameFault, compile.single(a, source ++ "fn main() {}", null, &unsupported));
    try t.expectEqualStrings("invalid_attribute", unsupported.fault.?);
    if (@import("builtin").os.tag != .macos or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    inline for (.{ false, true }) |extra| {
        var out: mono.Product = .{ .cfg = &.{.{ .key = "target_os", .value = "macos" }} };
        const call = if (extra) "unrelated_missing_symbol();" else "";
        try compile.single(
            a,
            source ++ "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { unsafe {" ++ call ++ "callback() } }",
            null,
            &out,
        );
        const machine = try @import("../codegen/aarch64.zig").compileForTest(a, &out.module);
        const missing = try absent(a, machine.extern_syms.items, &.{});
        if (extra) {
            try t.expectEqualStrings("unrelated_missing_symbol", missing.?.name.?);
        } else {
            try t.expectEqual(null, missing);
            try t.expectEqualStrings("/@host!provided_by_loader", machine.extern_syms.items[0]);
            _ = try @import("../codegen/macho.zig").emitLibrary(
                a,
                &machine,
                .{ .functions = &.{.{ .name = "entry", .id = out.entry }}, .slots = &.{} },
                "plugin",
            );
        }
    }
}
