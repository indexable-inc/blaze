//! Compiled build scripts on disk, one directory per module id:
//!   HOME/tools                    compiler digest and tool digest, in hex
//!   HOME/tools-<tools>/{worker,rustc}
//!   HOME/library                  pinned library path and outputs digest
//!   HOME/library-<outputs>/<unit> stdout of each library script
//!   HOME/<module id>/program
//!   HOME/<module id>/out-<tools and script environment>/
//!   HOME/records/<transcript key>
//! A reader never compiles or runs anything. Only the holder of HOME/lock writes.
const std = @import("std");
const host = @import("mod.zig");
const cache = @import("cache.zig");
const Unit = @import("../package/units.zig").Unit;
const S = []const u8;
const A = std.mem.Allocator;
const Digest = [32]u8;
const Dir = std.Io.Dir;
const Library = @import("environment.zig").Library;
const join = std.fs.path.join;

fn hex(a: A, digest: Digest) !S {
    return a.dupe(u8, &std.fmt.bytesToHex(digest, .lower));
}

fn exists(io: std.Io, path: S) !bool {
    Dir.cwd().access(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}

pub const Store = struct {
    io: std.Io,
    home: S,
    compiler: Digest,
    tools: S,
    /// Set for scripts outside the library. A library script runs before the
    /// library can be checked, so its compile probes have no answer.
    library: ?Library = null,

    /// Null when nothing was ever built under this home.
    pub fn open(a: A, io: std.Io, home: S) !?Store {
        const raw = Dir.cwd().readFileAlloc(io, try join(a, &.{ home, "tools" }), a, .limited(256)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        if (raw.len != 130 or raw[64] != '\n' or raw[129] != '\n') return error.CorruptHostStore;
        var compiler: Digest = undefined;
        _ = std.fmt.hexToBytes(&compiler, raw[0..64]) catch return error.CorruptHostStore;
        return .{ .io = io, .home = try Dir.cwd().realPathFileAlloc(io, home, a), .compiler = compiler, .tools = raw[65..129] };
    }

    /// The library that scripts outside it may probe, once published.
    pub fn published(self: Store, a: A) !?Library {
        const raw = Dir.cwd().readFileAlloc(self.io, try join(a, &.{ self.home, "library" }), a, .limited(8192)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        var lines = std.mem.splitScalar(u8, raw, '\n');
        const root = lines.next() orelse return error.CorruptHostStore;
        const digest = lines.next() orelse return error.CorruptHostStore;
        if (digest.len != 64 or !std.fs.path.isAbsolute(root)) return error.CorruptHostStore;
        return .{ .root = root, .outputs = try join(a, &.{ self.home, try std.mem.concat(a, u8, &.{ "library-", digest }) }) };
    }

    pub fn tool(self: Store, a: A, name: S) !S {
        return join(a, &.{ self.home, try std.mem.concat(a, u8, &.{ "tools-", self.tools }), name });
    }

    pub fn program(self: Store, a: A, id: Digest) !S {
        return join(a, &.{ self.home, try hex(a, id), "program" });
    }

    fn scratch(self: Store, a: A, id: Digest) !S {
        return join(a, &.{ self.home, try hex(a, id), "work" });
    }

    /// Opens a cache over the records. Closing `store` is the caller's.
    pub fn cached(self: Store, a: A, replay: bool) !cache.Cache {
        return .{
            .arena = a,
            .runner = .{ .io = self.io, .worker = try self.tool(a, "worker") },
            .store = try Dir.cwd().openDir(self.io, try join(a, &.{ self.home, "records" }), .{}),
            .replay = replay,
            .immutable = replay,
        };
    }

    pub fn image(self: Store, a: A, units: []const Unit, index: usize, id: Digest) !cache.Image {
        const unit = units[index];
        var h = std.crypto.hash.Blake3.init(.{});
        cache.add(&h, self.tools);
        for (unit.run_env) |v| {
            cache.add(&h, v.name);
            cache.add(&h, v.value);
        }
        if (self.library) |library| {
            cache.add(&h, library.root);
            cache.add(&h, library.outputs);
        }
        const out = try std.mem.concat(a, u8, &.{ "out-", (try hex(a, cache.finish(&h)))[0..16] });
        const rustc = try self.tool(a, "rustc");
        var reads: std.ArrayList(S) = .empty;
        try reads.appendSlice(a, try host.modules.siblings(a, self.io, unit));
        if (self.library) |library| try reads.appendSlice(a, &.{ library.root, library.outputs });
        for (try closure(a, units, index), 0..) |used, i| {
            if (!used or i == index or std.mem.eql(u8, units[i].package.dir, unit.package.dir)) continue;
            for (reads.items) |dir| {
                if (std.mem.eql(u8, dir, units[i].package.dir)) break;
            } else try reads.append(a, units[i].package.dir);
        }
        return .{
            .module_id = id,
            .library = try self.program(a, id),
            .reads = reads.items,
            .source = unit.package.dir,
            .program = .{ .rustc = rustc },
            // Only `rustc` exists. The sandbox lets the script start nothing else.
            .runtime = .{ .library = self.library, .out_dir = try join(a, &.{ self.home, try hex(a, id), out }), .cargo = try self.tool(a, "cargo"), .rustc_probe = rustc, .rustdoc = try self.tool(a, "rustdoc"), .jobs = 1, .debug_info = true, .opt_level = .@"0", .profile = .debug, .rustflags = &.{} },
        };
    }
};

/// The script and every library it links, by unit number.
fn closure(a: A, units: []const Unit, index: usize) ![]const bool {
    const used = try a.alloc(bool, index + 1);
    @memset(used, false);
    used[index] = true;
    var i = index + 1;
    while (i != 0) {
        i -= 1;
        if (used[i]) for (units[i].dependencies) |dep| {
            if (dep.unit >= i) return error.InvalidBuildOrder;
            used[dep.unit] = true;
        };
    }
    return used;
}

/// Until the native back end compiles std programs, the installed older
/// compiler links a script from a package written here. That package has no
/// macro crate, and its only build scripts are written here too: each prints
/// what the confined run of a library's own script gave. So compiling it runs
/// no code of a package. A script that needs more is refused by name.
pub const Builder = struct {
    store: Store,
    blaze: S,
    diagnostic: S = "",

    /// Publishes the compiler and tool digests. The caller holds HOME/lock.
    pub fn install(a: A, io: std.Io, home: S, blaze: S, worker: S, rustc: S) !Builder {
        const cwd = Dir.cwd();
        const compiler = try cwd.realPathFileAlloc(io, blaze, a);
        var h = std.crypto.hash.Blake3.init(.{});
        for ([_]S{ worker, rustc }) |path| cache.add(&h, &try cache.fileHash(io, cwd, path));
        const tools = try hex(a, cache.finish(&h));
        const store = Store{ .io = io, .home = try cwd.realPathFileAlloc(io, home, a), .compiler = try cache.fileHash(io, cwd, compiler), .tools = tools };
        try cwd.createDirPath(io, try join(a, &.{ store.home, "records" }));
        for ([_]S{ worker, rustc }, [_]S{ "worker", "rustc" }) |from, name| {
            _ = try cwd.updateFile(io, from, cwd, try store.tool(a, name), .{});
        }
        const text = try std.fmt.allocPrint(a, "{s}\n{s}\n", .{ try hex(a, store.compiler), tools });
        try replace(io, try join(a, &.{ store.home, "tools" }), text);
        return .{ .store = store, .blaze = compiler };
    }

    /// Publishes the library that later scripts may probe. A script that wrote
    /// files is refused: the probe reads only what the script printed.
    pub fn publish(self: *Builder, a: A, root: S, units: []const Unit, needed: []const bool, outputs: []const ?host.Output) !void {
        const io = self.store.io;
        const cwd = Dir.cwd();
        const marker = try join(a, &.{ self.store.home, "library" });
        self.store.library = null;
        try cwd.deleteTree(io, marker);
        const wanted = try cache.Cache.required(a, units, needed);
        var h = std.crypto.hash.Blake3.init(.{});
        for (units, wanted, outputs, 0..) |unit, want, output, i| {
            if (!want or unit.target.kind != .build) continue;
            self.diagnostic = unit.package.name;
            const o = output orelse return error.MissingBuildScriptOutput;
            var dir = try cwd.openDir(io, o.out_dir, .{ .iterate = true });
            defer dir.close(io);
            var it = dir.iterate();
            if (try it.next(io) != null) return error.LibraryScriptWroteFiles;
            cache.add(&h, try std.fmt.allocPrint(a, "{d}", .{i}));
            cache.add(&h, o.stdout);
        }
        const digest = try hex(a, cache.finish(&h));
        const text = try std.fmt.allocPrint(a, "{s}\n{s}\n", .{ try cwd.realPathFileAlloc(io, root, a), digest });
        const dir = try join(a, &.{ self.store.home, try std.mem.concat(a, u8, &.{ "library-", digest }) });
        try cwd.createDirPath(io, dir);
        for (units, wanted, outputs, 0..) |unit, want, output, i| {
            if (!want or unit.target.kind != .build) continue;
            try replace(io, try std.fmt.allocPrint(a, "{s}/{d}", .{ dir, i }), output.?.stdout);
        }
        try replace(io, marker, text);
        self.store.library = try self.store.published(a);
    }

    /// The stored image with its output directory. Null when nothing compiled it yet.
    pub fn image(self: *Builder, a: A, units: []const Unit, index: usize, id: Digest) !?cache.Image {
        self.diagnostic = "";
        const result = try self.store.image(a, units, index, id);
        if (!try exists(self.store.io, result.library)) return null;
        try Dir.cwd().createDirPath(self.store.io, result.runtime.out_dir);
        return result;
    }

    /// Writes the package that `compile` reads. Later calls need no unit graph.
    pub fn prepare(self: *Builder, a: A, units: []const Unit, index: usize, id: Digest, outputs: []const ?host.Output) !void {
        const work = try self.store.scratch(a, id);
        try Dir.cwd().deleteTree(self.store.io, work);
        errdefer Dir.cwd().deleteTree(self.store.io, work) catch |err| std.debug.print("{s}: {t}\n", .{ work, err });
        try self.materialize(a, units, index, work, outputs);
    }

    /// Compiles one prepared package. The answer is null, or why the script does
    /// not compile. Calls for different ids may run at the same time.
    pub fn compile(self: *const Builder, a: A, id: Digest) !?S {
        const io = self.store.io;
        const cwd = Dir.cwd();
        const work = try self.store.scratch(a, id);
        defer cwd.deleteTree(io, work) catch |err| std.debug.print("{s}: {t}\n", .{ work, err });
        // Builds share one store and one set of CPU slots, and give up when
        // either stays busy. That says nothing about the script: ask again.
        for (0..300) |_| {
            const run = try std.process.run(a, io, .{
                .argv = &.{ self.blaze, "build", ".", "--aot-experimental", "--offline", "--workers", "2", "-o", "program" },
                .cwd = .{ .path = work },
                .stdout_limit = .limited(16 << 20),
                .stderr_limit = .limited(16 << 20),
                .timeout = .{ .duration = .{ .raw = .fromSeconds(300), .clock = .awake } },
            });
            const built = try join(a, &.{ work, "program" });
            if (run.term == .exited and run.term.exited == 0 and try exists(io, built)) {
                try cwd.rename(built, cwd, try self.store.program(a, id), io);
                return null;
            }
            const busy = for ([_]S{ "could not reserve CPU slots", "the plain store stopped while committing", "the code store failed" }) |text| {
                if (std.mem.find(u8, run.stderr, text) != null) break true;
            } else false;
            if (!busy) return reason(run.stderr) orelse reason(run.stdout) orelse "no error line";
            try std.Io.sleep(io, .fromSeconds(2), .awake);
        }
        return error.HostCompilerBusy;
    }

    /// The next attempt needs a fresh directory.
    pub fn discard(self: *Builder, out_dir: S) !void {
        try Dir.cwd().deleteTree(self.store.io, out_dir);
    }

    fn materialize(self: *Builder, a: A, units: []const Unit, index: usize, work: S, outputs: []const ?host.Output) !void {
        const io = self.store.io;
        const used = try closure(a, units, index);
        var identity: Identity = .{};
        for (used, 0..) |u, i| {
            if (!u) continue;
            const unit = units[i];
            if (unit.target.kind == .proc_macro) return error.BuildScriptUsesMacroCrate;
            const dir = if (i == index) try join(a, &.{ work, "script" }) else try std.fmt.allocPrint(a, "{s}/unit{d}", .{ work, i });
            try copy(a, io, unit.package.dir, try join(a, &.{ dir, "package" }));
            for (try host.modules.siblings(a, io, unit)) |from| {
                try copy(a, io, from, try join(a, &.{ dir, std.fs.path.basename(from) }));
            }
            const source = try Dir.cwd().readFileAlloc(io, unit.root, a, .limited(16 << 20));
            const text = if (i == index) try splice(a, io, unit, source) else source;
            if (text.ptr != source.ptr) {
                if (!std.mem.startsWith(u8, unit.root, unit.package.dir)) return error.OutsideSourceRoot;
                try Dir.cwd().writeFile(io, .{ .sub_path = try std.mem.concat(a, u8, &.{ dir, "/package", unit.root[unit.package.dir.len..] }), .data = text });
            }
            // The written manifest holds only the name and the version.
            var rest = text;
            while (std.mem.find(u8, rest, "env!(\"CARGO_PKG_")) |at| {
                rest = rest[at + "env!(\"CARGO_PKG_".len ..];
                if (!std.mem.startsWith(u8, rest, "NAME\"") and !std.mem.startsWith(u8, rest, "VERSION")) return error.UnsupportedScriptVariable;
            }
            if (i == index) identity = .of(text, unit);
            if (unit.build_script) |script| {
                self.diagnostic = unit.package.name;
                const output = outputs[script] orelse return error.MissingBuildScriptOutput;
                try Dir.cwd().writeFile(io, .{ .sub_path = try join(a, &.{ dir, "outputs.rs" }), .data = try repeat(a, io, output) });
            }
            try Dir.cwd().writeFile(io, .{ .sub_path = try join(a, &.{ dir, "Cargo.toml" }), .data = try manifest(a, units, i, null) });
        }
        // The program itself is the root package, whose sources sit beside its manifest.
        try Dir.cwd().writeFile(io, .{ .sub_path = try join(a, &.{ work, "Cargo.toml" }), .data = try manifest(a, units, index, identity) });
    }
};

/// A build script that prints the flags and variables of `output` again. The
/// written package has another OUT_DIR and links nothing, so files and linker
/// directives are refused.
fn repeat(a: A, io: std.Io, output: host.Output) !S {
    var dir = try Dir.cwd().openDir(io, output.out_dir, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    if (try it.next(io) != null) return error.BuildScriptDependencyWroteFiles;
    var out = std.Io.Writer.Allocating.init(a);
    const w = &out.writer;
    try w.writeAll("fn main() {\n");
    for (output.ordered) |item| {
        const line = switch (item) {
            .cfg => |flag| try std.mem.concat(a, u8, &.{ "cargo:rustc-cfg=", flag }),
            .env => |v| try std.mem.concat(a, u8, &.{ "cargo:rustc-env=", v.name, "=", v.value }),
            .err => return error.BuildScriptDiagnostic,
            .link_arg, .link_lib, .link_search => return error.BuildScriptDependencyLinks,
            .metadata, .rerun_path, .rerun_env, .warning, .check_cfg => continue,
        };
        if (!std.unicode.utf8ValidateSlice(line)) return error.InvalidUtf8;
        try w.writeAll("    println!(\"{}\", \"");
        for (line) |c| switch (c) {
            '"', '\\' => try w.print("\\{c}", .{c}),
            0...0x1f, 0x7f => try w.print("\\x{x:0>2}", .{c}),
            else => try w.writeByte(c),
        };
        try w.writeAll("\");\n");
    }
    try w.writeAll("}\n");
    return out.written();
}

/// What the source of a script can observe of its package at compile time. The
/// compiler keeps what it proved about the library per identity of the program,
/// and proves it again, for 30 s, under a new one. So scripts that cannot tell
/// share one identity.
const Identity = struct {
    named: bool = true,
    features: bool = true,

    fn of(text: S, unit: Unit) Identity {
        // Other files and macros of a library can hold what this text does not.
        const alone = unit.dependencies.len == 0 and std.mem.find(u8, text, "mod ") == null and std.mem.find(u8, text, "include!") == null;
        return .{
            .named = !alone or std.mem.find(u8, text, "CARGO_") != null and std.mem.find(u8, text, "env!") != null,
            .features = !alone or std.mem.find(u8, text, "feature") != null,
        };
    }
};

/// The older compiler loses the bodies of functions that `include!` brings in,
/// so write the included items in place, which is what the macro means there.
/// Only whole lines at the left margin count, so never a macro argument.
fn splice(a: A, io: std.Io, unit: Unit, source: S) !S {
    const start = "include!(\"";
    const end = "\");";
    if (std.mem.find(u8, source, "\n" ++ start) == null) return source;
    var out: std.ArrayList(u8) = .empty;
    var lines = std.mem.splitScalar(u8, source, '\n');
    while (lines.next()) |line| {
        if (std.mem.startsWith(u8, line, start) and std.mem.endsWith(u8, line, end)) {
            const name = line[start.len .. line.len - end.len];
            if (std.fs.path.isAbsolute(name) or std.mem.find(u8, name, "..") != null or std.mem.findAny(u8, name, "\\\"") != null) return error.OutsideSourceRoot;
            const file = try join(a, &.{ std.fs.path.dirname(unit.root).?, name });
            try out.appendSlice(a, try Dir.cwd().readFileAlloc(io, file, a, .limited(16 << 20)));
        } else try out.appendSlice(a, line);
        try out.append(a, '\n');
    }
    return out.items;
}

fn manifest(a: A, units: []const Unit, index: usize, program: ?Identity) !S {
    const unit = units[index];
    const root = program != null;
    const named = if (program) |p| p.named else true;
    const features: []const S = if (program == null or program.?.features) unit.features else &.{};
    var out = std.Io.Writer.Allocating.init(a);
    const w = &out.writer;
    if (!std.mem.startsWith(u8, unit.root, unit.package.dir)) return error.OutsideSourceRoot;
    const file = unit.root[unit.package.dir.len + 1 ..];
    for ([_]S{ unit.package.name, unit.package.version, file, unit.crate_name }) |v| {
        if (std.mem.findAny(u8, v, "\"\\\r\n") != null) return error.InvalidScriptPackage;
    }
    try w.print("[package]\nname = \"{s}\"\nversion = \"{s}\"\nedition = \"{s}\"\nbuild = {s}\nautobins = false\nautoexamples = false\nautotests = false\nautobenches = false\n", .{ if (named) unit.package.name else "build-script", if (named) unit.package.version else "0.0.0", unit.edition.name(), if (unit.build_script != null) "\"outputs.rs\"" else "false" });
    if (root) {
        try w.print("[workspace]\n[[bin]]\nname = \"{s}\"\npath = \"script/package/{s}\"\n", .{ unit.crate_name, file });
    } else try w.print("[lib]\nname = \"{s}\"\npath = \"package/{s}\"\n", .{ unit.crate_name, file });
    try w.writeAll("[features]\n");
    if (root) {
        try w.writeAll("default = [");
        for (features) |f| if (!std.mem.eql(u8, f, "default")) try w.print("\"{s}\", ", .{f});
        try w.writeAll("]\n");
    }
    for (features) |f| if (!root or !std.mem.eql(u8, f, "default")) try w.print("\"{s}\" = []\n", .{f});
    for (unit.dependencies) |dep| {
        const d = units[dep.unit];
        try w.print("[dependencies.{s}]\npackage = \"{s}\"\npath = \"{s}unit{d}\"\ndefault-features = false\nfeatures = [", .{ dep.extern_name, d.package.name, if (root) "" else "../", dep.unit });
        for (d.features) |f| try w.print("\"{s}\", ", .{f});
        try w.writeAll("]\n");
    }
    return out.written();
}

fn copy(a: A, io: std.Io, from: S, to: S) !void {
    var source = try Dir.cwd().openDir(io, from, .{ .iterate = true, .follow_symlinks = false });
    defer source.close(io);
    try Dir.cwd().createDirPath(io, to);
    var dest = try Dir.cwd().openDir(io, to, .{});
    defer dest.close(io);
    var walk = try source.walk(a);
    defer walk.deinit();
    while (try walk.next(io)) |item| switch (item.kind) {
        .directory => try dest.createDirPath(io, item.path),
        .file => {
            const name = std.fs.path.basename(item.path);
            // The compiler reads only the manifests written here.
            if (std.mem.eql(u8, name, "Cargo.toml") or std.mem.eql(u8, name, "Cargo.lock") or std.mem.startsWith(u8, name, "rust-toolchain")) continue;
            _ = try source.updateFile(io, item.path, dest, item.path, .{});
        },
        else => return error.UnsupportedHostFile,
    };
}

fn replace(io: std.Io, path: S, text: S) !void {
    var file = try Dir.cwd().createFileAtomic(io, path, .{ .replace = true });
    defer file.deinit(io);
    try file.file.writeStreamingAll(io, text);
    try file.replace(io);
}

fn reason(text: S) ?S {
    var lines = std.mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |line| {
        // A stage of the timing report may have the word in its name.
        for ([_]S{ "error: ", "error[" }) |start| if (std.mem.find(u8, line, start)) |at| return line[at..];
    }
    return null;
}

test "rust.host image packages name every library and refuse macro crates" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    inline for (.{ "tool", "app" }) |name| {
        try tmp.dir.createDirPath(t.io, name);
        try tmp.dir.writeFile(t.io, .{ .sub_path = name ++ "/entry.rs", .data = "const V: &str = env!(\"CARGO_PKG_VERSION\");" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = name ++ "/Cargo.toml", .data = "[package]\nname = 'original'\nbuild = 'other.rs'\n" });
    }
    const tool = Unit{ .package = .{ .dir = try join(a, &.{ base, "tool" }), .name = "a-tool", .version = "1.0.0" }, .target = .{ .kind = .lib, .name = "a_tool", .path = "entry.rs" }, .root = try join(a, &.{ base, "tool", "entry.rs" }), .crate_name = "a_tool", .edition = .rust2015, .features = &.{ "default", "x" }, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false };
    var script = tool;
    script.package = .{ .dir = try join(a, &.{ base, "app" }), .name = "app", .version = "2.0.0" };
    script.root = try join(a, &.{ base, "app", "entry.rs" });
    script.target.kind = .build;
    script.crate_name = "build_script_build";
    script.dependencies = &.{.{ .extern_name = "helper", .unit = 0 }};
    var units = [_]Unit{ tool, script };
    const store = Store{ .io = t.io, .home = base, .compiler = @splat(1), .tools = "0" };
    var builder = Builder{ .store = store, .blaze = "" };
    const work = try join(a, &.{ base, "work" });
    try builder.materialize(a, &units, 1, work, &.{ null, null });
    const root = try tmp.dir.readFileAlloc(t.io, "work/Cargo.toml", a, .limited(4096));
    for ([_]S{ "path = \"script/package/entry.rs\"", "name = \"app\"\nversion = \"2.0.0\"", "[dependencies.helper]\npackage = \"a-tool\"\npath = \"unit0\"", "features = [\"default\", \"x\", ]", "default = [\"x\", ]", "build = false" }) |part| {
        try t.expect(std.mem.find(u8, root, part) != null);
    }
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "work/unit0/package/Cargo.toml", .{}));
    // Sources outside the package and included items reach the written package.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "#[path = \"../shared/configure.rs\"]\nmod configure;\ninclude!(\"part.rs\");\nfn main() {}\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/part.rs", .data = "fn part() {}" });
    try tmp.dir.createDirPath(t.io, "shared");
    var planner = host.modules.Planner{ .a = a, .io = t.io, .compiler = @splat(0) };
    var ids: [2]Digest = undefined;
    for (&ids, [_]S{ "pub fn a() {}", "pub fn b() {}" }) |*id, data| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "shared/configure.rs", .data = data });
        id.* = try planner.next(units[1], &.{@splat(3)}, null);
    }
    try t.expect(!std.mem.eql(u8, &ids[0], &ids[1]));
    try t.expectEqualStrings("shared", std.fs.path.basename((try store.image(a, &units, 1, @splat(2))).reads[0]));
    try builder.materialize(a, &units, 1, work, &.{ null, null });
    try tmp.dir.access(t.io, "work/script/shared/configure.rs", .{});
    try t.expect(std.mem.find(u8, try tmp.dir.readFileAlloc(t.io, "work/script/package/entry.rs", a, .limited(4096)), "mod configure;\nfn part() {}\nfn main") != null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "" });
    const made = try store.image(a, &units, 1, @splat(2));
    try t.expectEqual(1, made.reads.len);
    try t.expectEqualStrings(tool.package.dir, made.reads[0]);
    // A script that cannot see its package shares the identity of all such scripts.
    units[1].dependencies = &.{};
    for ([_]struct { S, bool, bool }{
        .{ "fn main() { println!(\"{:?}\", std::env::var(\"CARGO_PKG_NAME\")); }", false, false },
        .{ "fn main() { println!(env!(\"CARGO_PKG_NAME\")); }", true, false },
        .{ "#[cfg(feature = \"x\")] fn main() {}", false, true },
        .{ "mod other; fn main() {}", true, true },
    }) |case| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = case[0] });
        try builder.materialize(a, &units, 1, work, &.{ null, null });
        const text = try tmp.dir.readFileAlloc(t.io, "work/Cargo.toml", a, .limited(4096));
        try t.expectEqual(case[1], std.mem.find(u8, text, "name = \"app\"") != null);
        try t.expectEqual(case[2], std.mem.find(u8, text, "\"x\" = []") != null);
    }
    units[1].dependencies = script.dependencies;
    // A library whose own script ran gets a script that repeats what it printed.
    units[0].build_script = 2;
    try tmp.dir.createDirPath(t.io, "ran");
    const empty = try join(a, &.{ base, "ran" });
    for ([_]struct { []const host.directives.Directive, S, anyerror!S }{
        .{ &.{ .{ .cfg = "k=\"v\"" }, .{ .warning = "w" }, .{ .env = .{ .name = "V", .value = "a\\b" } } }, empty, "fn main() {\n    println!(\"{}\", \"cargo:rustc-cfg=k=\\\"v\\\"\");\n    println!(\"{}\", \"cargo:rustc-env=V=a\\\\b\");\n}\n" },
        .{ &.{.{ .link_lib = "z" }}, empty, error.BuildScriptDependencyLinks },
        .{ &.{}, base, error.BuildScriptDependencyWroteFiles },
    }) |case| {
        const outputs = [_]?host.Output{ null, null, .{ .digest = @splat(0), .out_dir = case[1], .ordered = case[0], .stderr = "", .stdout = "" } };
        const made_now = builder.materialize(a, &units, 1, work, &outputs);
        if (case[2]) |text| {
            try made_now;
            try t.expectEqualStrings(text, try tmp.dir.readFileAlloc(t.io, "work/unit0/outputs.rs", a, .limited(4096)));
            try t.expect(std.mem.find(u8, try tmp.dir.readFileAlloc(t.io, "work/unit0/Cargo.toml", a, .limited(4096)), "build = \"outputs.rs\"") != null);
        } else |err| try t.expectError(err, made_now);
    }
    try t.expectError(error.MissingBuildScriptOutput, builder.materialize(a, &units, 1, work, &.{ null, null, null }));
    units[0].build_script = null;
    units[0].target.kind = .proc_macro;
    try t.expectError(error.BuildScriptUsesMacroCrate, builder.materialize(a, &units, 1, work, &.{ null, null }));
    units[0] = tool;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "env!(\"CARGO_PKG_AUTHORS\")" });
    try t.expectError(error.UnsupportedScriptVariable, builder.materialize(a, &units, 1, work, &.{ null, null }));
    try t.expect(try Store.open(a, t.io, base) == null);
}
