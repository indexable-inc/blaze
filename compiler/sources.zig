//! Which sources decide what a store entry holds. Each entry is named after a digest of these files and not of the
//! program, so an edit elsewhere keeps it, and two programs with the same sources share it.
//! Usage: sources SRC OUT.zig VERSION  writes the digests, release version and eval library imported as "sources"
//!        sources SRC --list NAME      the files behind one digest
//! The files are all that the entry's writer can name: its imports, theirs, and so on. A digest is over tokens, so
//! comments, layout and tests do not count. What a file outside hands in at run time is an input of the entry's key.
const std = @import("std");
const S = []const u8;
const Blake3 = std.crypto.hash.Blake3;
const ArrayList = std.ArrayList;
const Io = std.Io;
const debug = std.debug;
const fs = std.fs;
const mem = std.mem;
const Allocator = std.mem.Allocator;

const deploy = "deploy/";
const ladder = "ladder/";
const know = "know/";
const cli = "cli/";
const main_file = "main.zig";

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
    .{
        .name = "names",
        .writer = "project/library_names.zig",
        .apart = &.{
            "rust/types/",  "rust/items/", "rust/body/", "rust/flow/", "rust/code/", "rust/mono/",
            "rust/layout/", "codegen/",    "ir/",        deploy,       ladder,       know,
            cli,            main_file,
        },
    },
    .{
        .name = "library",
        .writer = "project/library.zig",
        .apart = &.{
            "codegen/aarch64/module.zig", "codegen/aarch64/function.zig", "codegen/x86_64.zig",
            "codegen/executable.zig",     "codegen/jit.zig",              "ir/opt/",
            deploy,                       ladder,                         know,
            cli,                          main_file,
        },
    },
    .{
        .name = "verdicts",
        .writer = "project/verdicts.zig",
        .apart = &.{
            "codegen/aarch64/module.zig", "codegen/aarch64/function.zig", "codegen/x86_64.zig",
            "codegen/executable.zig",     "codegen/jit.zig",              "ir/opt/",
            deploy,                       ladder,                         know,
            cli,                          main_file,
        },
    },
    .{
        .name = "instances",
        .writer = "project/instances.zig",
        .apart = &.{
            "codegen/aarch64/module.zig", "codegen/aarch64/function.zig", "codegen/x86_64.zig",
            "codegen/executable.zig",     "codegen/jit.zig",              "ir/opt/",
            deploy,                       ladder,                         know,
            cli,                          main_file,
        },
    },
    .{
        .name = "probes",
        .writer = "project/prober.zig",
        .apart = &.{ deploy, ladder, know, cli, main_file },
    },
    // What these ask of the stages above them goes through `DB.Above`, and `types/asked.zig` keeps the answers.
    .{
        .name = "checked",
        .writer = "rust/body/stored.zig",
        .apart = &(above_bodies ++ .{"rust/flow/"}),
        .also = &.{"project/bodies.zig"},
    },
    .{
        .name = "contracts",
        .writer = "rust/flow/contracts.zig",
        .apart = &above_bodies,
        .also = &.{"project/bodies.zig"},
    },
    .{ .name = "graphs", .writer = "rust/flow/stored.zig", .apart = &above_bodies, .also = &.{"project/bodies.zig"} },
    // Which instances a crate needs and what becomes of each. Bodies and graphs reach these stages through `DB.Above`,
    // and `ladder/carry.zig` compares what came through it. The unseen files give them that, and `flow.family` for the
    // bodies with an `inline for` or linear types, whose crates carry.zig never carries.
    .{
        .name = "code",
        .writer = "rust/mono/mod.zig",
        .apart = &.{
            "rust/body/check/", "rust/body/lower/", "rust/flow/check/", "rust/flow/build/", deploy,
            ladder,             know,               cli,                main_file,
        },
        .leaves = &.{ "rust/flow/stored.zig", "rust/body/stored.zig" },
        .unseen = &.{ "rust/flow/mod.zig", "rust/body/mod.zig", "rust/flow/held.zig" },
        .also = &.{
            "rust/body/written.zig", "ladder/carry.zig", "ladder/code.zig",    "ladder/keys.zig",
            "ladder/items.zig",      "ladder/names.zig", "project/shared.zig", "project/verdicts.zig",
            "project/package.zig",   "rust/session.zig", "rust/front.zig",
        },
    },
    .{
        .name = "native",
        .writer = "codegen/native.zig",
        .apart = &.{
            "rust/mono/mod.zig", "rust/types/", "rust/items/", "project/", deploy,
            ladder,              know,          cli,           main_file,
        },
    },
};

const above_bodies = [_]S{
    "rust/mono/", "rust/code/", "rust/session.zig", "rust/front.zig", "codegen/",
    "ir/",        "project/",   deploy,             ladder,           know,
    cli,          main_file,
};

const File = struct { digest: [32]u8, imports: []const S, errors: []const S };

const Tree = struct {
    a: Allocator,
    io: Io,
    dir: Io.Dir,
    files: std.StringHashMapUnmanaged(File) = .empty,

    fn file(t: *Tree, path: S) !File {
        const slot = try t.files.getOrPut(t.a, path);
        if (!slot.found_existing) {
            const text = t.dir.readFileAllocOptions(t.io, path, t.a, .limited(64 << 20), .of(u8), 0) catch |err| {
                debug.print("sources: src/{s}: {t}\n", .{ path, err });
                return err;
            };
            slot.value_ptr.* = if (mem.endsWith(u8, path, ".zig")) read(t.a, path, text) catch |err| {
                debug.print("sources: src/{s}: {t}: @src, @cImport or an import without a literal name\n", .{
                    path,
                    err,
                });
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
    for (list) |x| if (mem.eql(u8, x, path)) return true;
    return false;
}

fn less(_: void, x: S, y: S) bool {
    return mem.lessThan(u8, x, y);
}

fn hash(text: S) [32]u8 {
    var out: [32]u8 = undefined;
    Blake3.hash(text, &out, .{});
    return out;
}

/// The digest of the tokens outside of tests, and the files that they name.
fn read(a: Allocator, path: S, text: [:0]const u8) !File {
    var imports: ArrayList(S) = .empty;
    var errors: ArrayList(S) = .empty;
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
            takes_path = mem.eql(u8, word, "@import") or mem.eql(u8, word, "@embedFile");
            if (mem.eql(u8, word, "@src") or mem.eql(u8, word, "@cImport")) return error.HiddenInput;
        } else if (takes_path and token.tag != .l_paren) {
            takes_path = false;
            if (token.tag != .string_literal) return error.HiddenInput;
            const name = try std.zig.string_literal.parseAlloc(a, word);
            // A module without a file is Zig's own, whose version and target the key has beside this digest.
            if (mem.findScalar(u8, name, '.') == null) continue;
            const full = try fs.path.resolvePosix(a, &.{ "/", fs.path.dirnamePosix(path) orelse "", name });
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
    for (found.keys()) |path| {
        for (e.apart) |x| {
            if (mem.startsWith(u8, path, x)) {
                debug.print("sources: \"{s}\" would change with src/{s}, because its writer reaches it: src/{s}", .{
                    e.name,
                    path,
                    path,
                });
                var at = path;
                while (true) {
                    at = found.get(at).?;
                    if (at.len == 0) break;
                    debug.print(" < {s}", .{at});
                }
                debug.print("\n", .{});
                bad = true;
            }
        }
    }
    if (bad) return null;
    const paths = try t.a.dupe(S, found.keys());
    mem.sortUnstable(S, paths, {}, less);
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

fn embedCrate(a: Allocator, io: Io, text: *ArrayList(u8), packages: S, comptime crate: S, some: ?[]const S) !void {
    const project = try fs.path.join(a, &.{ packages, "..", "project.bl" });
    var why: S = "";
    const known = @import("src/rust/package/project_file.zig").parse(
        a,
        try Io.Dir.cwd().readFileAlloc(io, project, a, .limited(1 << 20)),
        &why,
    ) catch |err| {
        debug.print("{s}: {s}\n", .{ project, why });
        return err;
    };
    for (known.older) |older| {
        if (mem.eql(u8, older.package, crate)) {
            debug.print("project.bl: {s} is a dependency of each cell, so it cannot be in `older`\n", .{crate});
            return error.WrongEmbeddedEdition;
        }
    }
    try text.print(a, "pub const {s} = [_]struct {{ name: []const u8, text: []const u8 }}{{\n", .{crate});
    const src = try fs.path.join(a, &.{ packages, crate, "src" });
    for (some orelse try modules(a, io, src)) |name| {
        const path = try fs.path.join(a, &.{ src, name });
        const source: S = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(64 << 20)) catch |err| {
            debug.print("sources: {s}: {t}\n", .{ path, err });
            return err;
        };
        try text.print(a, "    .{{ .name = \"{s}\", .text = \"{f}\" }},\n", .{ name, std.zig.fmtString(source) });
    }
    try text.appendSlice(a, "};\n");
}

/// Every file of a crate but its tests. A cell compiles the whole crate, so one that is left out breaks each cell.
fn modules(a: Allocator, io: Io, src: S) ![]const S {
    var dir = try Io.Dir.cwd().openDir(io, src, .{ .iterate = true });
    defer dir.close(io);
    var names: ArrayList(S) = .empty;
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind == .directory) return error.NestedModules;
        if (!mem.endsWith(u8, entry.name, ".bl") or mem.eql(u8, entry.name, "tests.bl")) continue;
        try names.append(a, try a.dupe(u8, entry.name));
    }
    mem.sortUnstable(S, names.items, {}, less);
    return names.items;
}

pub fn main(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    if (args.len < 3) return error.Usage;
    var tree: Tree = .{ .a = a, .io = init.io, .dir = try Io.Dir.cwd().openDir(init.io, args[1], .{}) };
    defer tree.dir.close(init.io);
    if (mem.eql(u8, args[2], "--list")) {
        for (entries) |e| {
            if (args.len > 3 and mem.eql(u8, e.name, args[3])) {
                const found = try tree.reach(e.writer, e.leaves, e.unseen);
                for (found.keys(), found.values()) |path, from| debug.print("{s} < {s}\n", .{ path, from });
                return 0;
            }
        }
        return error.UnknownEntry;
    }
    const keep_bounds = args.len == 5 and mem.eql(u8, args[4], "--keep-bounds");
    if (args.len != 4 and !keep_bounds) return error.Usage;
    _ = try std.SemanticVersion.parse(args[3]);
    var text: ArrayList(u8) = .empty;
    try text.appendSlice(a, "//! Written by sources.zig.\n");
    try text.print(a, "pub const keep_bounds = {};\n", .{keep_bounds});
    try text.print(a, "pub const version = \"{s}\";\n", .{args[3]});
    const packages = try fs.path.resolve(a, &.{ args[1], "../../packages" });
    try @import("catalog.zig").emit(a, init.io, packages, &text);
    // Both build.zig and dev fast run this generator with compiler/src as SRC.
    try embedCrate(
        a,
        init.io,
        &text,
        packages,
        "session",
        &.{ "live.bl", "rows.bl", "describe.bl", "sample.bl", "report.bl", "arguments.bl" },
    );
    try embedCrate(a, init.io, &text, packages, "rows", null);
    try embedCrate(a, init.io, &text, packages, "channel", null);
    try embedCrate(a, init.io, &text, packages, "view", &.{"call.bl"});
    var bad = false;
    for (entries) |e| {
        const d = try digest(&tree, e) orelse {
            bad = true;
            continue;
        };
        try text.print(
            a,
            "/// Every error that these files name. Each program numbers its errors in its own way.\npub const {s}_errors = error{{",
            .{e.name},
        );
        const found = try tree.reach(e.writer, e.leaves, e.unseen);
        var names: std.array_hash_map.String(void) = .empty;
        for (found.keys()) |path| for ((try tree.file(path)).errors) |name| try names.put(a, name, {});
        mem.sortUnstable(S, names.keys(), {}, less);
        for (names.keys()) |name| try text.print(a, " {s},", .{name});
        try text.appendSlice(a, " };\n");
        // A differential build must never read or supply an optimized graph or object.
        const key = if (keep_bounds) hash(&("keep-bounds".* ++ d)) else d;
        try text.print(a, "pub const {s}: [32]u8 = .{any};\n", .{ e.name, key });
    }
    const revision = try digest(&tree, .{ .name = "compiler", .writer = main_file, .apart = &.{} }) orelse return 1;
    try text.print(a, "pub const revision = \"{x}\";\n", .{&revision});
    if (bad) return 1;
    var out = try Io.Dir.cwd().createFileAtomic(init.io, args[2], .{ .replace = true });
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
    for ([_][2]S{
        .{ "a.zig", "const b = @import(\"b.zig\");" },
        .{ "b.zig", "const c = @import(\"c.zig\");" },
        .{ "c.zig", "" },
    }) |f| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
    }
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
    try t.expect(!mem.eql(u8, &plain.digest, &other.digest));
    try t.expectError(error.HiddenInput, read(a, "x/a.zig", "const line = @src().line;"));
    const raised = try read(
        a,
        "x/a.zig",
        "const E = error{ One, Two }; fn g() anyerror!void { if (e == error.Three) return error.Four; const z = .{ .five = e.six }; }",
    );
    try t.expectEqual(4, raised.errors.len);
    for ([_]S{ "One", "Two", "Three", "Four" }, raised.errors) |want, got| try t.expectEqualStrings(want, got);
    const names = try read(a, "x/a.zig", "const s = @import(\"std\"); const text = @embedFile(\"t.txt\");");
    try t.expectEqual(1, names.imports.len);
    try t.expectEqualStrings("x/t.txt", names.imports[0]);
}
