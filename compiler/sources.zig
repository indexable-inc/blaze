//! Which sources decide what a store entry holds. Each entry is named after a digest of these files and not of the
//! program, so an edit elsewhere keeps it, and two programs with the same sources share it.
//! Usage: sources SRC OUT.zig VERSION  writes the digests, release version and eval library imported as "sources"
//!        sources SRC --list NAME      the files behind one digest
//! The files are all that the entry's writer can name: its imports, theirs, and so on. A digest is over tokens, so
//! comments, layout and tests do not count. What a file outside hands in at run time is an input of the entry's key.
const std = @import("std");
const S = []const u8;
const Blake3 = std.crypto.hash.Blake3;

const Entry = struct {
    name: S,
    /// Where the writing starts.
    writer: S,
    /// Folders that an import may not make part of it, or the entry changes with every edit there.
    apart: []const S,
    /// Files that count without what they import.
    also: []const S = &.{},
    /// Files that count, but not what they import: the writer gets the answers of these stages, and its key has them.
    leaves: []const S = &.{},
    /// Files that do not count, nor what they import. The entry says why no change there changes what it names.
    unseen: []const S = &.{},
};
const entries = [_]Entry{
    .{ .name = "names", .writer = "project/library_names.zig", .apart = &.{ "rust/types/", "rust/items/", "rust/body/", "rust/flow/", "rust/code/", "rust/mono/", "rust/layout/", "codegen/", "ir/", "deploy/", "ladder/", "know/", "cli/", "main.zig" } },
    .{ .name = "library", .writer = "project/library.zig", .apart = &.{ "codegen/aarch64/module.zig", "codegen/aarch64/function.zig", "codegen/x86_64.zig", "codegen/executable.zig", "codegen/jit.zig", "ir/opt/", "deploy/", "ladder/", "know/", "cli/", "main.zig" } },
    .{ .name = "verdicts", .writer = "project/verdicts.zig", .apart = &.{ "codegen/aarch64/module.zig", "codegen/aarch64/function.zig", "codegen/x86_64.zig", "codegen/executable.zig", "codegen/jit.zig", "ir/opt/", "deploy/", "ladder/", "know/", "cli/", "main.zig" } },
    .{ .name = "instances", .writer = "project/instances.zig", .apart = &.{ "codegen/aarch64/module.zig", "codegen/aarch64/function.zig", "codegen/x86_64.zig", "codegen/executable.zig", "codegen/jit.zig", "ir/opt/", "deploy/", "ladder/", "know/", "cli/", "main.zig" } },
    .{ .name = "probes", .writer = "project/prober.zig", .apart = &.{ "deploy/", "ladder/", "know/", "cli/", "main.zig" } },
    // What these ask of the stages above them goes through `DB.Above`, and `types/asked.zig` keeps the answers.
    .{ .name = "checked", .writer = "rust/body/stored.zig", .apart = &(above_bodies ++ .{"rust/flow/"}), .also = &.{"project/bodies.zig"} },
    .{ .name = "graphs", .writer = "rust/flow/stored.zig", .apart = &above_bodies, .also = &.{"project/bodies.zig"} },
    // Which instances a crate needs and what becomes of each. Bodies and graphs reach these stages through `DB.Above`, and
    // `ladder/carry.zig` compares what came through it. The unseen files give them that, and `flow.family` for the bodies
    // with an `inline for` or linear types, whose crates carry.zig never carries.
    .{ .name = "code", .writer = "rust/mono/mod.zig", .apart = &.{ "rust/body/check/", "rust/body/lower/", "rust/flow/check/", "rust/flow/build/", "deploy/", "ladder/", "know/", "cli/", "main.zig" }, .leaves = &.{ "rust/flow/stored.zig", "rust/body/stored.zig" }, .unseen = &.{ "rust/flow/mod.zig", "rust/body/mod.zig", "rust/flow/held.zig" }, .also = &.{ "rust/body/written.zig", "ladder/carry.zig", "ladder/code.zig", "ladder/keys.zig", "ladder/items.zig", "ladder/names.zig", "project/shared.zig", "project/verdicts.zig", "project/package.zig", "rust/session.zig", "rust/front.zig" } },
    .{ .name = "arm64", .writer = "rust/mono/native.zig", .apart = &.{ "rust/mono/mod.zig", "rust/types/", "rust/items/", "project/", "deploy/", "ladder/", "know/", "cli/", "main.zig" } },
};

const above_bodies = [_]S{ "rust/mono/", "rust/code/", "rust/session.zig", "rust/front.zig", "codegen/", "ir/", "project/", "deploy/", "ladder/", "know/", "cli/", "main.zig" };

const File = struct { digest: [32]u8, imports: []const S, errors: []const S };

const Tree = struct {
    a: std.mem.Allocator,
    io: std.Io,
    dir: std.Io.Dir,
    files: std.StringHashMapUnmanaged(File) = .empty,

    fn file(t: *Tree, path: S) !File {
        const slot = try t.files.getOrPut(t.a, path);
        if (!slot.found_existing) {
            const text = t.dir.readFileAllocOptions(t.io, path, t.a, .limited(64 << 20), .of(u8), 0) catch |err| {
                std.debug.print("sources: src/{s}: {t}\n", .{ path, err });
                return err;
            };
            slot.value_ptr.* = if (std.mem.endsWith(u8, path, ".zig")) read(t.a, path, text) catch |err| {
                std.debug.print("sources: src/{s}: {t}: @src, @cImport or an import without a literal name\n", .{ path, err });
                return err;
            } else .{ .digest = hash(text), .imports = &.{}, .errors = &.{} };
        }
        return slot.value_ptr.*;
    }

    /// Every file from `writer` on, by path, each with the one that first led to it.
    fn reach(t: *Tree, writer: S, leaves: []const S, unseen: []const S) !std.array_hash_map.String(S) {
        var found: std.array_hash_map.String(S) = .empty;
        try found.put(t.a, writer, "");
        var i: usize = 0;
        while (i < found.count()) : (i += 1) {
            const from = found.keys()[i];
            if (among(leaves, from)) continue;
            for ((try t.file(from)).imports) |to| {
                if (among(unseen, to)) continue;
                const slot = try found.getOrPut(t.a, to);
                if (!slot.found_existing) slot.value_ptr.* = from;
            }
        }
        return found;
    }
};

fn among(list: []const S, path: S) bool {
    for (list) |x| if (std.mem.eql(u8, x, path)) return true;
    return false;
}

fn less(_: void, x: S, y: S) bool {
    return std.mem.lessThan(u8, x, y);
}

fn hash(text: S) [32]u8 {
    var out: [32]u8 = undefined;
    Blake3.hash(text, &out, .{});
    return out;
}

/// The digest of the tokens outside of tests, and the files that they name.
fn read(a: std.mem.Allocator, path: S, text: [:0]const u8) !File {
    var imports: std.ArrayList(S) = .empty;
    var errors: std.ArrayList(S) = .empty;
    // How far `error.Name` or `error{ Names }` has been read.
    var raised: enum { none, word, dot, set } = .none;
    var h = Blake3.init(.{});
    var tokens = std.zig.Tokenizer.init(text);
    var depth: u32 = 0;
    // Set between the word `test` and the brace that ends its body.
    var skipped = false;
    var takes_path = false;
    while (true) {
        const token = tokens.next();
        const word = text[token.loc.start..token.loc.end];
        switch (token.tag) {
            .eof => break,
            .doc_comment, .container_doc_comment => continue,
            // In a container a test is a declaration, and nowhere else is the word one.
            .keyword_test => if (!skipped) {
                skipped = true;
                depth = 0;
                continue;
            },
            else => {},
        }
        if (skipped) {
            if (token.tag == .l_brace) depth += 1;
            if (token.tag == .r_brace) {
                depth -= 1;
                if (depth == 0) skipped = false;
            }
            continue;
        }
        h.update(word);
        h.update("\n");
        if (token.tag == .identifier and (raised == .dot or raised == .set)) try errors.append(a, word);
        raised = switch (token.tag) {
            .keyword_error => .word,
            .period => if (raised == .word) .dot else .none,
            .l_brace => if (raised == .word) .set else .none,
            .r_brace => .none,
            else => if (raised == .set) .set else .none,
        };
        if (token.tag == .builtin) {
            takes_path = std.mem.eql(u8, word, "@import") or std.mem.eql(u8, word, "@embedFile");
            if (std.mem.eql(u8, word, "@src") or std.mem.eql(u8, word, "@cImport")) return error.HiddenInput;
        } else if (takes_path and token.tag != .l_paren) {
            takes_path = false;
            if (token.tag != .string_literal) return error.HiddenInput;
            const name = try std.zig.string_literal.parseAlloc(a, word);
            // A module without a file is Zig's own, whose version and target the key has beside this digest.
            if (std.mem.findScalar(u8, name, '.') == null) continue;
            const full = try std.fs.path.resolvePosix(a, &.{ "/", std.fs.path.dirnamePosix(path) orelse "", name });
            try imports.append(a, full[1..]);
        }
    }
    var out: [32]u8 = undefined;
    h.final(&out);
    return .{ .digest = out, .imports = imports.items, .errors = errors.items };
}

/// Of all files that `writer` reaches. Null when one of them is in `apart`, after saying how it got there.
fn digest(t: *Tree, e: Entry) !?[32]u8 {
    const found = try t.reach(e.writer, e.leaves, e.unseen);
    var bad = false;
    for (found.keys()) |path| for (e.apart) |x| if (std.mem.startsWith(u8, path, x)) {
        std.debug.print("sources: \"{s}\" would change with src/{s}, because its writer reaches it: src/{s}", .{ e.name, path, path });
        var at = path;
        while (true) {
            at = found.get(at).?;
            if (at.len == 0) break;
            std.debug.print(" < {s}", .{at});
        }
        std.debug.print("\n", .{});
        bad = true;
    };
    if (bad) return null;
    const paths = try t.a.dupe(S, found.keys());
    std.mem.sortUnstable(S, paths, {}, less);
    var h = Blake3.init(.{});
    for (paths) |path| {
        h.update(path);
        h.update("\n");
        h.update(&(try t.file(path)).digest);
    }
    for (e.also) |path| h.update(&(try t.file(path)).digest);
    var out: [32]u8 = undefined;
    h.final(&out);
    return out;
}

const toml = @import("src/rust/package/toml.zig");
const inputs = @import("src/rust/package/build_inputs.zig");
const features = @import("src/rust/package/features.zig");
const A = std.mem.Allocator;

// The cell replaces the checkout's root package. Keep only the tables that
// path dependencies inherit, without pulling in other workspace members.
fn inherited(a: A, manifest: S) !S {
    var text: std.ArrayList(u8) = .empty;
    try text.appendSlice(a, "\n[workspace]\n");
    var keep = false;
    var lines = std.mem.splitScalar(u8, manifest, '\n');
    while (lines.next()) |line| {
        const header = std.mem.trim(u8, line, " \t\r");
        if (std.mem.startsWith(u8, header, "[")) {
            keep = among(&.{ "[workspace.package]", "[workspace.dependencies]" }, header) or
                std.mem.startsWith(u8, header, "[workspace.dependencies.") or
                std.mem.startsWith(u8, header, "[workspace.lints.");
        }
        if (keep) try text.print(a, "{s}\n", .{line});
    }
    return text.items;
}

const Wanted = struct {
    defaults: bool = false,
    names: std.array_hash_map.String(void) = .empty,
};

// Follow active path dependencies for every target, including cross builds.
// A second edge to a package can enable another optional dependency.
fn evalPaths(a: A, io: std.Io, root: std.Io.Dir, workspace: S) ![]S {
    const tables = try toml.parse(a, workspace);
    const start = "/crates/blaze-rows";
    var crates: std.array_hash_map.String(Wanted) = .empty;
    var todo: std.ArrayList(S) = .empty;
    try crates.put(a, start, .{ .defaults = true });
    try todo.append(a, start);
    while (todo.pop()) |dir| {
        const manifest = try std.mem.concat(a, u8, &.{ dir[1..], "/Cargo.toml" });
        const source = try root.readFileAlloc(io, manifest, a, .limited(16 << 20));
        const package = try inputs.parseTables(a, try toml.parse(a, source), dir, tables, "/");
        const wanted = crates.get(dir).?;
        var unknown: S = "";
        const expansion = features.expand(a, package, wanted.names.keys(), wanted.defaults, false, &unknown) catch |err| {
            std.debug.print("sources: {s}: {t} {s}\n", .{ manifest, err, unknown });
            return err;
        };
        for (expansion.requests) |request| {
            const dep = package.deps[request.dep];
            if (dep.kind == .build) return error.UnsupportedEvalBuildDependency;
            const path = dep.path orelse {
                std.debug.print("sources: {s}: eval needs a local path for {s}\n", .{ manifest, dep.name });
                return error.ExternalEvalDependency;
            };
            if (!std.mem.startsWith(u8, path, "/crates/")) return error.EvalDependencyOutsideCrates;
            const slot = try crates.getOrPutValue(a, path, .{});
            const child = slot.value_ptr;
            const count = child.names.count();
            const changed = !slot.found_existing or (dep.default_features and !child.defaults);
            child.defaults = child.defaults or dep.default_features;
            for (request.features) |name| try child.names.put(a, name, {});
            if (changed or child.names.count() != count) try todo.append(a, path);
        }
    }

    var paths: std.ArrayList(S) = .empty;
    for (crates.keys()) |dir| {
        try paths.append(a, try std.mem.concat(a, u8, &.{ dir[1..], "/Cargo.toml" }));
        const src = try std.mem.concat(a, u8, &.{ dir[1..], "/src/" });
        const folder = try root.openDir(io, src, .{ .iterate = true });
        defer folder.close(io);
        var walker = try folder.walk(a);
        defer walker.deinit();
        while (try walker.next(io)) |entry| {
            if (entry.kind == .directory) continue;
            if (entry.kind != .file) return error.UnsupportedEvalSourceKind;
            if (among(&@import("src/rust/paths.zig").extensions, std.fs.path.extension(entry.path)))
                try paths.append(a, try std.mem.concat(a, u8, &.{ src, entry.path }));
        }
    }
    std.mem.sortUnstable(S, paths.items, {}, less);
    return paths.items;
}

fn evalSources(a: A, io: std.Io, root: std.Io.Dir, text: *std.ArrayList(u8)) !void {
    const workspace = try inherited(a, try root.readFileAlloc(io, "Cargo.toml", a, .limited(16 << 20)));
    try text.print(a, "pub const rows_workspace = \"{f}\";\n", .{std.zig.fmtString(workspace)});
    try text.appendSlice(a, "pub const rows = [_]struct { name: []const u8, text: []const u8 }{\n");
    for (try evalPaths(a, io, root, workspace)) |path| {
        const source = try root.readFileAlloc(io, path, a, .limited(64 << 20));
        try text.print(a, "    .{{ .name = \"{f}\", .text = \"{f}\" }},\n", .{ std.zig.fmtString(path), std.zig.fmtString(source) });
    }
    try text.appendSlice(a, "};\n");
}

pub fn main(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    if (args.len < 3) return error.Usage;
    var tree: Tree = .{ .a = a, .io = init.io, .dir = try std.Io.Dir.cwd().openDir(init.io, args[1], .{}) };
    defer tree.dir.close(init.io);
    if (std.mem.eql(u8, args[2], "--list")) {
        for (entries) |e| if (args.len > 3 and std.mem.eql(u8, e.name, args[3])) {
            const found = try tree.reach(e.writer, e.leaves, e.unseen);
            for (found.keys(), found.values()) |path, from| std.debug.print("{s} < {s}\n", .{ path, from });
            return 0;
        };
        return error.UnknownEntry;
    }
    if (args.len != 4) return error.Usage;
    _ = try std.SemanticVersion.parse(args[3]);
    var text: std.ArrayList(u8) = .empty;
    try text.appendSlice(a, "//! Written by sources.zig.\n");
    try text.print(a, "pub const version = \"{s}\";\n", .{args[3]});
    const root = try tree.dir.openDir(init.io, "../..", .{});
    defer root.close(init.io);
    try evalSources(a, init.io, root, &text);
    var bad = false;
    for (entries) |e| {
        const d = try digest(&tree, e) orelse {
            bad = true;
            continue;
        };
        try text.print(a, "/// Every error that these files name. Each program numbers its errors in its own way.\npub const {s}_errors = error{{", .{e.name});
        const found = try tree.reach(e.writer, e.leaves, e.unseen);
        var names: std.array_hash_map.String(void) = .empty;
        for (found.keys()) |path| for ((try tree.file(path)).errors) |name| try names.put(a, name, {});
        std.mem.sortUnstable(S, names.keys(), {}, less);
        for (names.keys()) |name| try text.print(a, " {s},", .{name});
        try text.appendSlice(a, " };\n");
        try text.print(a, "pub const {s}: [32]u8 = .{any};\n", .{ e.name, d });
    }
    if (bad) return 1;
    var out = try std.Io.Dir.cwd().createFileAtomic(init.io, args[2], .{ .replace = true });
    defer out.deinit(init.io);
    try out.file.writeStreamingAll(init.io, text.items);
    // Two builds of one checkout can run at a time.
    try out.replace(init.io);
    return 0;
}

test "sources: a leaf counts and what it imports does not" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][2]S{ .{ "a.zig", "const b = @import(\"b.zig\");" }, .{ "b.zig", "const c = @import(\"c.zig\");" }, .{ "c.zig", "" } }) |f| try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
    var tree: Tree = .{ .a = arena.allocator(), .io = t.io, .dir = tmp.dir };
    try t.expectEqual(3, (try tree.reach("a.zig", &.{}, &.{})).count());
    const cut = try tree.reach("a.zig", &.{"b.zig"}, &.{});
    try t.expectEqual(2, cut.count());
    try t.expect(cut.contains("b.zig"));
    try t.expectEqual(1, (try tree.reach("a.zig", &.{}, &.{"b.zig"})).count());
}

test "sources: comments, layout and tests are not part of a digest; everything else and every import is" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const plain = try read(a, "x/a.zig", "const b = @import(\"../y/b.zig\");\nfn f() u8 { return 1; }\n");
    const same = [_][:0]const u8{
        "//! What it is.\nconst b = @import(\"../y/b.zig\");\n/// Doc.\nfn f() u8 {\n    return 1; // one\n}\n",
        "const b = @import(\"../y/b.zig\");\ntest \"n\" { if (true) { _ = @import(\"c.zig\"); } }\nfn f() u8 { return 1; }\ntest f {}\ntest { _ = b; }\n",
    };
    for (same) |text| {
        const got = try read(a, "x/a.zig", text);
        try t.expectEqualSlices(u8, &plain.digest, &got.digest);
        try t.expectEqual(1, got.imports.len);
        try t.expectEqualStrings("y/b.zig", got.imports[0]);
    }
    const other = try read(a, "x/a.zig", "const b = @import(\"../y/b.zig\");\nfn f() u8 { return 2; }\n");
    try t.expect(!std.mem.eql(u8, &plain.digest, &other.digest));
    try t.expectError(error.HiddenInput, read(a, "x/a.zig", "const line = @src().line;"));
    const raised = try read(a, "x/a.zig", "const E = error{ One, Two }; fn g() anyerror!void { if (e == error.Three) return error.Four; const z = .{ .five = e.six }; }");
    try t.expectEqual(4, raised.errors.len);
    for ([_]S{ "One", "Two", "Three", "Four" }, raised.errors) |want, got| try t.expectEqualStrings(want, got);
    const names = try read(a, "x/a.zig", "const s = @import(\"std\"); const text = @embedFile(\"t.txt\");");
    try t.expectEqual(1, names.imports.len);
    try t.expectEqualStrings("x/t.txt", names.imports[0]);
}

test "sources: eval follows inherited features and ships nested modules without dev or disabled dependencies" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const workspace = try inherited(a,
        \\[workspace]
        \\members = ["absent"]
        \\[workspace.package]
        \\edition = "2024"
        \\[workspace.dependencies]
        \\leaf = { path = "crates/leaf" }
    );
    try t.expect(std.mem.indexOf(u8, workspace, "absent") == null);
    for ([_][2]S{
        .{
            "crates/blaze-rows/Cargo.toml",
            \\[package]
            \\name = "blaze-rows"
            \\[dependencies]
            \\facade = { path = "../facade", default-features = false, features = ["list"] }
            \\[dev-dependencies]
            \\test = "1"
        },
        .{ "crates/blaze-rows/src/lib.rs", "" },
        .{
            "crates/facade/Cargo.toml",
            \\[package]
            \\name = "facade"
            \\edition.workspace = true
            \\[features]
            \\default = ["dep:other"]
            \\list = ["dep:leaf"]
            \\[dependencies]
            \\leaf = { workspace = true, optional = true }
            \\other = { version = "1", optional = true }
        },
        .{ "crates/facade/src/lib.rs", "" },
        .{ "crates/leaf/Cargo.toml", "[package]\nname = \"leaf\"\n" },
        .{ "crates/leaf/src/lib.rs", "" },
        .{ "crates/leaf/src/sub/mod.bl", "" },
    }) |file| {
        try tmp.dir.createDirPath(t.io, std.fs.path.dirnamePosix(file[0]).?);
        try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    }
    const paths = try evalPaths(a, t.io, tmp.dir, workspace);
    try t.expectEqual(7, paths.len);
    try t.expectEqualStrings("crates/leaf/src/sub/mod.bl", paths[6]);
}
