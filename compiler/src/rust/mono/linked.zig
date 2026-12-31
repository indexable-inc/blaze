//! The library that a `#[link]` attribute names, as the image must spell it. Nothing here reads the
//! system: a program for macOS is made on any machine. Code that calls a library which is not known here is
//! still made, and the library's bare name stands for it: only the link, `unlinked`, refuses it.
const std = @import("std");
const items = @import("../items/mod.zig");
const ids = @import("../ids.zig");
const builtin = @import("../names/builtin.zig");
const cfg = @import("../names/cfg.zig");
pub const Target = ssa.convention.Target;
const Import = ssa.Import;
const system = @import("../../fast/system_libraries.zig");
const Worker = items.CrateDatabase.Worker;
const S = []const u8;
const ssa = @import("../../ir/ssa/mod.zig");
const StaticStringMap = std.StaticStringMap;
const fmt = std.fmt;
const mem = std.mem;
const Allocator = std.mem.Allocator;

/// What macOS has besides its frameworks: the name to link by, and the file that it stands for.
const apple = StaticStringMap(S).initComptime(.{
    .{ "objc", "libobjc.A" },
    .{ "c++", "libc++.1" },
    .{ "c++abi", "libc++abi" },
    .{ "iconv", "libiconv.2" },
    .{ "charset", "libcharset.1" },
    .{ "z", "libz.1" },
    .{ "bz2", "libbz2.1.0" },
    .{ "compression", "libcompression" },
    .{ "sqlite3", "libsqlite3" },
    .{ "xml2", "libxml2.2" },
    .{ "xslt", "libxslt.1" },
    .{ "exslt", "libexslt.0" },
    .{ "expat", "libexpat.1" },
    .{ "curl", "libcurl.4" },
    .{ "resolv", "libresolv.9" },
    .{ "bsm", "libbsm.0" },
    .{ "pam", "libpam.2" },
    .{ "cups", "libcups.2" },
    .{ "pcap", "libpcap.A" },
    .{ "sandbox", "libsandbox.1" },
    .{ "edit", "libedit.3" },
    .{ "ncurses", "libncurses.5.4" },
    .{ "curses", "libncurses.5.4" },
    .{ "ffi", "libffi" },
});
/// These are parts of the platform's own C library, whose names need no library.
const own = StaticStringMap(void).initComptime(.{
    .{"c"},    .{"m"}, .{"pthread"}, .{"dl"}, .{"util"}, .{"rt"}, .{"System"}, .{"proc"},
    .{"info"},
});

/// The first import that names a library which is not known here, as one of `kind = "static"`, for which the build
/// script makes an archive. No image can hold it.
pub fn unlinked(module: *const ssa.Module) !?Import {
    for (module.extern_syms.items, 0..) |symbol, i| {
        const import = try Import.parse(symbol);
        if (import.found()) continue;
        // An archive gave it.
        for (module.definitions.items) |d| {
            if (d.sym == i) break;
        } else return import;
    }
    return null;
}

/// The paths that the `#[link]` attributes of a crate name, used or not: on macOS a class is found by its name at run
/// time only if its framework is loaded. Archives are left out, and so is what is not known here.
pub fn named(
    a: Allocator,
    q: *Worker,
    crate: usize,
    target: Target,
    out: *std.StringArrayHashMapUnmanaged(void),
) !void {
    for (q.db.crates.unkept[crate].rows.items(.kind), 0..) |kind, i| {
        if (kind == .foreign_mod) {
            var links: std.ArrayList(Link) = .empty;
            try read(a, q, .{ .crate = @intCast(crate), .index = @intCast(i) }, &links);
            for (links.items) |link| {
                if (link.shared()) {
                    const path = try installed(a, link.name, link.kind == .framework, target) orelse continue;
                    if ((Import{ .library = path, .name = "" }).found()) try out.put(a, path, {});
                }
            }
        }
    }
}

pub fn library(a: Allocator, q: *Worker, block: ids.Def, target: ?Target) !?S {
    var links: std.ArrayList(Link) = .empty;
    try read(a, q, block, &links);
    var result: ?S = null;
    // A name that says no library finds the right one of these by itself (`named`).
    if (links.items.len > 1 and (target == .sysv or target == .aapcs64)) for (links.items) |link| {
        const path = if (link.shared())
            try installed(a, link.name, link.kind == .framework, target.?) orelse continue
        else
            break;
        if (system.ofFile(path) == null) break;
    } else return null;
    for (links.items) |link| {
        if (link.kind == .host) {
            if (links.items.len != 1 or (target != null and target.? != .apple_arm64)) return error.GapLinkedLibrary;
            return Import.host_path;
        }
        const path = if (link.shared())
            try installed(a, link.name, link.kind == .framework, target orelse .apple_arm64) orelse continue
        else if (link.kind == .@"raw-dylib" and !link.verbatim)
            try mem.concat(a, u8, &.{ link.name, ".dll" })
        else
            link.name;
        // Which of two libraries has a name is known only by reading them.
        result = if (result) |other|
            try mem.join(a, " or ", &.{ std.fs.path.basename(other), std.fs.path.basename(path) })
        else
            path;
    }
    return result;
}

const Link = struct {
    name: S,
    kind: enum { dylib, framework, static, @"raw-dylib", host } = .dylib,
    /// The link decides what modifiers mean for the library that it finds.
    plain: bool = true,
    /// The name is that of the file.
    verbatim: bool = false,

    fn shared(l: Link) bool {
        return l.plain and switch (l.kind) {
            .dylib, .framework => true,
            .static, .@"raw-dylib", .host => false,
        };
    }
};

/// Names for the C library of Windows, whose parts are all in `ucrtbase.dll`.
const static_c = StaticStringMap(void).initComptime(.{
    .{"msvcrt"},                   .{"libcmt"},    .{"ucrt"},
    .{"libucrt"},                  .{"vcruntime"}, .{"libvcruntime"},
    .{"legacy_stdio_definitions"},
});
/// Parts of every Windows whose import library has the name of its one file.
const win32 = StaticStringMap(void).initComptime(.{
    .{"kernel32"}, .{"user32"},   .{"gdi32"},    .{"advapi32"}, .{"shell32"}, .{"ole32"},    .{"oleaut32"},
    .{"ntdll"},    .{"ws2_32"},   .{"bcrypt"},   .{"ncrypt"},   .{"crypt32"}, .{"secur32"},  .{"userenv"},
    .{"dbghelp"},  .{"iphlpapi"}, .{"psapi"},    .{"version"},  .{"winmm"},   .{"comctl32"}, .{"comdlg32"},
    .{"shlwapi"},  .{"setupapi"}, .{"netapi32"}, .{"powrprof"}, .{"rpcrt4"},  .{"imm32"},    .{"uxtheme"},
    .{"dwmapi"},   .{"opengl32"}, .{"winhttp"},  .{"wininet"},  .{"pdh"},     .{"mswsock"},  .{"propsys"},
    .{"cfgmgr32"},
});

fn read(a: Allocator, q: *Worker, block: ids.Def, out: *std.ArrayList(Link)) !void {
    for (q.attrs(block)) |place| {
        const home = q.fact(block, .shell);
        const tree = &q.src(block, place).tree;
        if (tree.tag(place.node) != .attr) continue;
        const attr = tree.as(.attr, place.node);
        const segments = tree.list(tree.as(.path, attr.path).segments);
        if (segments.len != 1) continue;
        const v = home.view(place.buffer);
        if (!mem.eql(u8, v.word(@backingInt(tree.token(segments[0]))), "link")) continue;
        var i = @backingInt(attr.args.start);
        const end = @backingInt(attr.args.end);
        if (end - i < 2 or v.tokens.tags[i] != .l_paren or v.mate(i) + 1 != end) return error.GapLinkedLibrary;
        i += 1;
        var name: ?S = null;
        var link: Link = .{ .name = "" };
        var host = false;
        while (i + 1 < end) : (i += 4) {
            // It holds: `names/attrs.zig` leaves out an attribute whose condition does not.
            if (i + 3 < end and v.tokens.tags[i + 1] == .l_paren and mem.eql(u8, v.word(i), "cfg")) {
                const close = v.mate(i + 1);
                if (close + 2 < end and v.tokens.tags[close + 1] != .comma) return error.GapLinkedLibrary;
                // To where a value would have ended.
                i = close - 2;
                continue;
            }
            if (i + 3 >= end or v.tokens.tags[i + 1] != .eq) return error.GapLinkedLibrary;
            // What a macro takes as `$name:expr` stands in delimiters without a sign.
            const last = if (v.tokens.tags[i + 2] == .open_none) v.mate(i + 2) else i + 2;
            const literal = (cfg.Range{ .start = i + 2, .end = last + 1 }).ungroup(v);
            if (literal.end - literal.start != 1) return error.GapLinkedLibrary;
            const value = try builtin.decode(a, v, literal.start);
            const key = v.word(i);
            if (mem.eql(u8, key, "name")) {
                name = value;
            } else if (mem.eql(u8, key, "kind")) {
                link.kind = std.meta.stringToEnum(@TypeOf(link.kind), value) orelse return error.GapLinkedLibrary;
            } else if (mem.eql(u8, key, "modifiers") or mem.eql(u8, key, "import_name_type")) {
                link.plain = false;
                if (key[0] == 'm') link.verbatim = mem.find(u8, value, "+verbatim") != null;
            } else if (mem.eql(u8, key, "wasm_import_module")) {
                host = true;
            } else return error.GapLinkedLibrary;
            if (last + 2 < end and v.tokens.tags[last + 1] != .comma) return error.GapLinkedLibrary;
            i = last - 2;
        }
        if (link.kind == .host) {
            if (name != null or !link.plain or host) return error.GapLinkedLibrary;
            try out.append(a, link);
            continue;
        }
        // Its module is the host's, and it means nothing to a machine.
        if (host and name == null) continue;
        const word = name orelse return error.GapLinkedLibrary;
        if (word.len == 0 or mem.findAny(u8, word, "/!\x00") != null) return error.GapLinkedLibrary;
        link.name = word;
        try out.append(a, link);
    }
}

/// Whether `name` (raw link name, SONAME, macOS dylib path, or Windows DLL name) is a known platform
/// system library rather than a user-built dynamic library.
pub fn isSystem(name: S) bool {
    if (own.has(name) or apple.has(name) or static_c.has(name) or win32.has(name)) return true;
    if (mem.eql(u8, name, "gcc_s") or mem.eql(u8, name, "unwind") or mem.eql(u8, name, "synchronization")) return true;
    if (mem.startsWith(u8, name, "/usr/lib/") or mem.startsWith(u8, name, "/System/Library/")) return true;
    if (system.ofFile(name) != null or system.linked(name) != null) return true;
    if (name.len > 4 and std.ascii.endsWithIgnoreCase(name, ".dll")) {
        var lower: [64]u8 = undefined;
        const stem = name[0 .. name.len - 4];
        if (stem.len <= lower.len) {
            const s = std.ascii.lowerString(&lower, stem);
            if (win32.has(s) or static_c.has(s) or mem.eql(u8, s, "ucrtbase") or mem.startsWith(u8, s, "api-ms-win-")) {
                return true;
            }
        }
    }
    return false;
}

/// Where the library is on the system that runs the program. Null: it is the platform's own.
pub fn installed(a: Allocator, name: S, framework: bool, target: Target) !?S {
    switch (target) {
        .apple_arm64 => {
            if (framework) return try fmt.allocPrint(a, "/System/Library/Frameworks/{0s}.framework/{0s}", .{name});
            if (own.has(name)) return null;
            return try fmt.allocPrint(a, "/usr/lib/{s}.dylib", .{apple.get(name) orelse return name});
        },
        .aapcs64, .sysv => {
            if (framework) return name;
            if (own.has(name)) return null;
            return if (system.linked(name)) |l| l.file else name;
        },
        .win64 => {
            if (framework) return name;
            if (static_c.has(name)) return null;
            if (mem.eql(u8, name, "synchronization")) return "api-ms-win-core-synch-l1-2-0.dll";
            return if (win32.has(name)) try fmt.allocPrint(a, "{s}.dll", .{name}) else name;
        },
        // It has no system. What code needs from a library there stays without one, and the build names it.
        .wasm32 => return null,
    }
}

test "rust.mono every library in the table is one that macOS has" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const has = @extern(*const fn ([*:0]const u8) callconv(.c) bool, .{ .name = "_dyld_shared_cache_contains_path" });
    for (apple.values()) |file| {
        const path = try fmt.allocPrintSentinel(std.testing.allocator, "/usr/lib/{s}.dylib", .{file}, 0);
        defer std.testing.allocator.free(path);
        errdefer std.debug.print("{s}\n", .{path});
        try std.testing.expect(has(path));
    }
}
