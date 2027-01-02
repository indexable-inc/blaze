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
const StringArrayHashMapUnmanaged = std.StringArrayHashMapUnmanaged;
const fmt = std.fmt;
const heap = std.heap;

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
    libraries: *StringArrayHashMapUnmanaged(void),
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
        .libraries = try a.create(StringArrayHashMapUnmanaged(void)),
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

/// The first import that is found nowhere. On Linux, bare `#[link]` names are searched like script libraries and
/// join `found.needed`. On Windows, COFF short import libraries (`*.lib`) are resolved into `DLL!symbol` imports.
pub fn unresolved(
    a: A,
    io: Io,
    module: *@import("../ir/ssa/mod.zig").Module,
    found: Found,
    target: links.Target,
) !?Import {
    var import_libs: std.StringHashMapUnmanaged(?S) = .empty;
    each: for (module.extern_syms.items, 0..) |symbol, i| {
        const import = try Import.parse(symbol);
        if (import.found()) continue;
        // An archive gave it.
        for (module.definitions.items) |d| if (d.sym == i) continue :each;
        const name = import.library.?;
        for (found.needed.items) |n| if (mem.eql(u8, n.name, name)) continue :each;
        if (target == .win64) {
            const bytes = try loadImportLib(a, io, &import_libs, found.dirs, name);
            if (bytes) |lib_bytes| {
                const clean = mem.cutPrefix(u8, import.name, "\x01") orelse import.name;
                if (lookupImportLib(lib_bytes, clean)) |hit| {
                    const rewritten = try fmt.allocPrint(a, "{s}!{s}{s}", .{
                        hit.dll,
                        hit.name,
                        if (import.weak) "?" else "",
                    });
                    _ = module.extern_sym_map.remove(symbol);
                    module.extern_syms.items[i] = rewritten;
                    try module.extern_sym_map.put(a, rewritten, @intCast(i));
                    continue :each;
                }
            }
        }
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

const ar_magic = "!<arch>\n";
const ar_hdr_len = 60;
const coff_import_hdr_len = 20;
const coff_machine_amd64 = 0x8664;
const max_dll_len = 260;

fn loadImportLib(
    a: A,
    io: Io,
    cache: *std.StringHashMapUnmanaged(?S),
    dirs: []const S,
    name: S,
) !?S {
    if (cache.get(name)) |hit| return hit;
    const filename = try mem.concat(a, u8, &.{ name, ".lib" });
    var found_bytes: ?S = null;
    for (dirs) |dir| {
        const path = try std.fs.path.join(a, &.{ dir, filename });
        found_bytes = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(1 << 30)) catch |err| switch (err) {
            error.FileNotFound, error.NotDir => continue,
            else => return err,
        };
        break;
    }
    try cache.put(a, name, found_bytes);
    return found_bytes;
}

const ShortImport = struct { dll: S, name: S };

fn parseShortImport(bytes: S, moff: usize) ?ShortImport {
    if (moff > bytes.len or bytes.len - moff < ar_hdr_len) return null;
    const mhdr = bytes[moff..][0..ar_hdr_len];
    if (mhdr[58] != 0x60 or mhdr[59] != 0x0A) return null;
    const msize = fmt.parseUnsigned(usize, mem.trim(u8, mhdr[48..58], " "), 10) catch return null;
    if (msize < coff_import_hdr_len or msize > bytes.len - moff - ar_hdr_len) return null;
    const mbody = bytes[moff + ar_hdr_len ..][0..msize];
    const sig1 = mem.readInt(u16, mbody[0..2], .little);
    const sig2 = mem.readInt(u16, mbody[2..4], .little);
    const ver = mem.readInt(u16, mbody[4..6], .little);
    const machine = mem.readInt(u16, mbody[6..8], .little);
    if (sig1 != 0x0000 or sig2 != 0xFFFF or ver != 0 or machine != coff_machine_amd64) return null;
    const type_flags = mem.readInt(u16, mbody[18..20], .little);
    const import_type = type_flags & 0x3;
    const name_type = (type_flags >> 2) & 0x7;
    if (import_type != 0) return null;
    const sym_end = mem.findScalarPos(u8, mbody, coff_import_hdr_len, 0) orelse return null;
    const raw_sym = mbody[coff_import_hdr_len..sym_end];
    const dll_start = sym_end + 1;
    const dll_end = mem.findScalarPos(u8, mbody, dll_start, 0) orelse return null;
    const dll = mbody[dll_start..dll_end];
    if (dll.len == 0 or dll.len > max_dll_len or mem.findAny(u8, dll, "/\\!\x00") != null) return null;
    if (!std.ascii.endsWithIgnoreCase(dll, ".dll") and !std.ascii.endsWithIgnoreCase(dll, ".drv")) return null;
    const stripped = if (raw_sym.len != 0 and (raw_sym[0] == '?' or raw_sym[0] == '@' or raw_sym[0] == '_'))
        raw_sym[1..]
    else
        raw_sym;
    const final_name = switch (name_type) {
        1 => raw_sym,
        2 => stripped,
        3 => if (mem.findScalar(u8, stripped, '@')) |at| stripped[0..at] else stripped,
        else => return null,
    };
    if (final_name.len == 0 or mem.findAny(u8, final_name, "!?\x00") != null) return null;
    return .{ .dll = dll, .name = final_name };
}

fn lookupImportLib(bytes: S, symbol: S) ?ShortImport {
    if (bytes.len < ar_magic.len + ar_hdr_len or !mem.eql(u8, bytes[0..ar_magic.len], ar_magic)) return null;
    const first_hdr = bytes[ar_magic.len..][0..ar_hdr_len];
    if (first_hdr[58] != 0x60 or first_hdr[59] != 0x0A) return null;
    if (!mem.eql(u8, mem.trimEnd(u8, first_hdr[0..16], " "), "/")) return null;
    const first_size = fmt.parseUnsigned(usize, mem.trim(u8, first_hdr[48..58], " "), 10) catch return null;
    const body_start = ar_magic.len + ar_hdr_len;
    if (first_size < 4 or first_size > bytes.len - body_start) return null;
    const body = bytes[body_start..][0..first_size];
    const count = mem.readInt(u32, body[0..4], .big);
    if (count > (body.len - 4) / 4) return null;
    var spos: usize = 4 + 4 * @as(usize, count);
    for (0..count) |k| {
        const end = mem.findScalarPos(u8, body, spos, 0) orelse return null;
        const sym = body[spos..end];
        spos = end + 1;
        if (mem.eql(u8, sym, symbol) or
            (mem.startsWith(u8, sym, "__imp_") and mem.eql(u8, sym["__imp_".len..], symbol)))
        {
            const moff = mem.readInt(u32, body[4 + 4 * k ..][0..4], .big);
            if (parseShortImport(bytes, moff)) |hit| return hit;
        }
    }
    return null;
}

const sonames = @import("sonames.zig");

test {
    _ = sonames;
}

fn archiveNames(a: A, target: links.Target, name: S) ![]const S {
    const gnu = try fmt.allocPrint(a, "lib{s}.a", .{name});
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
    libraries: *StringArrayHashMapUnmanaged(void),
    needed: *ArrayList(Needed),
    dirs: ArrayList(S) = .empty,
    raw_dylibs: ArrayList(S) = .empty,

    fn visit(w: *Walk, c: *const names.Crate, missing: *?Missing) !void {
        if ((try w.seen.getOrPut(w.a, c)).found_existing) return;
        for (c.unkeyed.link_dirs) |dir| try w.dirs.append(w.a, place(dir) orelse continue);
        each: for (c.unkeyed.links) |text| {
            if (Wanted.rawDylib(text)) |raw_name| {
                try w.raw_dylibs.append(w.a, raw_name);
                continue;
            }
            const wanted = Wanted.parse(text) orelse continue;
            const files = try archiveNames(w.a, w.target, wanted.name);
            if (wanted.kind == .any or wanted.kind == .static) {
                for (c.unkeyed.link_dirs) |dir| {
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
    var arena = heap.ArenaAllocator.init(t.allocator);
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
        var arena = heap.ArenaAllocator.init(t.allocator);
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
    var arena = heap.ArenaAllocator.init(t.allocator);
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

fn appendArHeader(out: *ArrayList(u8), a: A, name: S, size: usize) !void {
    var hdr: [ar_hdr_len]u8 = @splat(' ');
    @memcpy(hdr[0..name.len], name);
    const size_text = try fmt.allocPrint(a, "{d}", .{size});
    @memcpy(hdr[48 .. 48 + size_text.len], size_text);
    hdr[58] = 0x60;
    hdr[59] = 0x0A;
    try out.appendSlice(a, &hdr);
}

fn shortImportMember(a: A, sym: S, dll: S, type_flags: u16) !S {
    var out: ArrayList(u8) = .empty;
    var hdr: [coff_import_hdr_len]u8 = @splat(0);
    mem.writeInt(u16, hdr[2..4], 0xFFFF, .little);
    mem.writeInt(u16, hdr[6..8], coff_machine_amd64, .little);
    mem.writeInt(u16, hdr[18..20], type_flags, .little);
    try out.appendSlice(a, &hdr);
    try out.appendSlice(a, sym);
    try out.append(a, 0);
    try out.appendSlice(a, dll);
    try out.append(a, 0);
    return out.items;
}

test "project.archives resolves Windows COFF short import libraries to DLL imports" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const entries = [_]struct { sym: S, body: S }{
        .{ .sym = "GetFileInformationByHandle", .body = "not-short-import-member" },
        .{
            .sym = "GetFileInformationByHandle",
            .body = try shortImportMember(a, "GetFileInformationByHandle", "kernel32.dll", 0x4),
        },
        .{ .sym = "_Foo", .body = try shortImportMember(a, "_Foo", "user32.dll", 0x8) },
        .{ .sym = "ByOrd", .body = try shortImportMember(a, "ByOrd", "kernel32.dll", 0x0) },
        .{ .sym = "Bad!Name", .body = try shortImportMember(a, "Bad!Name", "kernel32.dll", 0x4) },
        .{ .sym = "Bad?Name", .body = try shortImportMember(a, "Bad?Name", "kernel32.dll", 0x4) },
    };
    var sym_table_len: usize = 4 + 4 * entries.len;
    for (entries) |e| sym_table_len += e.sym.len + 1;
    var member_offsets: [entries.len]u32 = undefined;
    var cur: usize = ar_magic.len + ar_hdr_len + sym_table_len + (sym_table_len & 1);
    for (entries, &member_offsets) |e, *off| {
        off.* = @intCast(cur);
        cur += ar_hdr_len + e.body.len + (e.body.len & 1);
    }
    var lib: ArrayList(u8) = .empty;
    try lib.appendSlice(a, ar_magic);
    try appendArHeader(&lib, a, "/", sym_table_len);
    var count_buf: [4]u8 = undefined;
    mem.writeInt(u32, &count_buf, entries.len, .big);
    try lib.appendSlice(a, &count_buf);
    for (member_offsets) |off| {
        mem.writeInt(u32, &count_buf, off, .big);
        try lib.appendSlice(a, &count_buf);
    }
    for (entries) |e| {
        try lib.appendSlice(a, e.sym);
        try lib.append(a, 0);
    }
    if ((sym_table_len & 1) != 0) try lib.append(a, '\n');
    for (entries) |e| {
        try appendArHeader(&lib, a, "imp/", e.body.len);
        try lib.appendSlice(a, e.body);
        if ((e.body.len & 1) != 0) try lib.append(a, '\n');
    }
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "windows.0.52.0.lib", .data = lib.items });
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    var module: @import("../ir/ssa/mod.zig").Module = .{};
    _ = try module.internExternSym(a, "windows.0.52.0!GetFileInformationByHandle");
    _ = try module.internExternSym(a, "windows.0.52.0!_Foo");
    _ = try module.internExternSym(a, "windows.0.52.0!ByOrd");
    var libs: StringArrayHashMapUnmanaged(void) = .empty;
    var needed: ArrayList(Needed) = .empty;
    const found: Found = .{
        .archives = &.{},
        .libraries = &libs,
        .crates = &.{},
        .needed = &needed,
        .dirs = &.{dir},
    };
    const miss = (try unresolved(a, t.io, &module, found, .win64)).?;
    try t.expectEqualStrings("ByOrd", miss.name);
    try t.expectEqualStrings("kernel32.dll!GetFileInformationByHandle", module.extern_syms.items[0]);
    try t.expectEqual(@as(?u32, 0), module.extern_sym_map.get("kernel32.dll!GetFileInformationByHandle"));
    try t.expectEqualStrings("user32.dll!Foo", module.extern_syms.items[1]);
    try t.expectEqual(@as(?u32, 1), module.extern_sym_map.get("user32.dll!Foo"));
    try t.expectEqualStrings("windows.0.52.0!ByOrd", module.extern_syms.items[2]);
    try t.expect(lookupImportLib(lib.items, "GetFileInformationByHandle") != null);
    try t.expectEqual(null, lookupImportLib(lib.items, "Bad!Name"));
    try t.expectEqual(null, lookupImportLib(lib.items, "Bad?Name"));
    const bad_hdr = try a.dupe(u8, lib.items);
    bad_hdr[ar_magic.len + 58] = 'X';
    try t.expectEqual(null, lookupImportLib(bad_hdr, "GetFileInformationByHandle"));
}
