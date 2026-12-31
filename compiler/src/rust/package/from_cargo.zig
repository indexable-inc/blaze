//! Writes project.bl and package.bl for a Cargo workspace, and compares what the two plan. It moves and deletes
//! nothing.
const std = @import("std");
const m = @import("model.zig");
const graph = @import("mod.zig");
const workspace = @import("workspace.zig");
const publication = @import("project_lock.zig").publication;
const targets = @import("targets.zig");
const sv = @import("semver.zig");
const Unit = @import("units.zig").Unit;
const A = std.mem.Allocator;
const S = m.S;
const path = std.fs.path;
const paths = @import("../paths.zig");
const ArrayList = std.ArrayList;
const Io = std.Io;
const StringArrayHashMapUnmanaged = std.StringArrayHashMapUnmanaged;
const fmt = std.fmt;
const mem = std.mem;
const Names = StringArrayHashMapUnmanaged(void);

/// A Cargo target's planned edition. A missing path stays Blaze, as it did when any name but `.rs` did.
fn cargoTargetEdition(file: S) m.Edition {
    return if (file.len == 0 or paths.isBlazeFile(file)) .blaze2027 else .rust2024;
}

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

fn less(_: void, x: S, y: S) bool {
    return mem.lessThan(u8, x, y);
}

fn sorted(a: A, names: []const S) ![]const S {
    const out = try a.dupe(S, names);
    mem.sort(S, out, {}, less);
    return out;
}

const Use = struct { version: S, features: Names = .empty, defaults: bool = false };
const Facts = struct {
    call_grant: ?S = null,
    call_context: ?S = null,
    manifest: S = "",
    edition: ?m.Edition = null,
    features: []const m.Feature = &.{},
    default: []const S = &.{},
    on: Names = .empty,
    tests: Names = .empty,
};

const Conversion = struct {
    a: A,
    io: Io,
    root: S,
    lock: @import("lock.zig").Lock,
    packages: []const m.Package,
    /// The name of the project, which its crates have before the name of their folder.
    name: S = "",
    uses: StringArrayHashMapUnmanaged(Use) = .empty,
    facts: StringArrayHashMapUnmanaged(Facts) = .empty,
    notes: ArrayList(S) = .empty,

    const renamed = "{s}: {s} is called {s} here. Write `extern crate {s} as {s};` at the root of the crate.";

    fn crate(c: *Conversion, name: S) !S {
        return @import("units.zig").normalized(c.a, name);
    }

    fn note(c: *Conversion, comptime text: S, args: anytype) !void {
        const line = try fmt.allocPrint(c.a, text, args);
        for (c.notes.items) |old| if (eq(old, line)) return;
        try c.notes.append(c.a, line);
    }

    /// The project's name is what most of the crates have before the name of their folder.
    fn findName(c: *Conversion) !void {
        var votes: StringArrayHashMapUnmanaged(usize) = .empty;
        for (c.packages) |p| {
            const rest = mem.cutSuffix(u8, p.name, path.basename(p.dir)) orelse continue;
            if (rest.len < 2 or rest[rest.len - 1] != '-') continue;
            const slot = try votes.getOrPut(c.a, rest[0 .. rest.len - 1]);
            slot.value_ptr.* = if (slot.found_existing) slot.value_ptr.* + 1 else 1;
        }
        var most: usize = 1;
        for (votes.keys(), votes.values()) |name, count| {
            if (count > most) {
                most = count;
                c.name = name;
            }
        }
    }

    fn short(p: m.Package) S {
        return path.basename(p.dir);
    }

    fn at(c: *const Conversion, dir: S) ?m.Package {
        for (c.packages) |p| if (eq(p.dir, dir)) return p;
        return null;
    }

    fn names(c: *Conversion, p: m.Package) !void {
        const whole = if (c.name.len == 0) short(p) else try fmt.allocPrint(c.a, "{s}-{s}", .{ c.name, short(p) });
        for (p.targets) |t| {
            if (t.kind == .lib or t.kind == .proc_macro) {
                for ([_]S{ whole, short(p) }) |name| {
                    if (eq(t.name, try c.crate(name))) break;
                } else try c.note("{s}: the code calls it {s}, and its folder says {s}. Rename the folder.", .{
                    p.dir,
                    t.name,
                    short(p),
                });
            }
        }
        const said = try targets.laid(c.a, c.io, p.dir, .{
            .library = short(p),
            .program = short(p),
            .lib = for (p.targets) |t| (if (t.kind == .lib or t.kind == .proc_macro) break t.path) else null,
            .main = for ([_]S{ "src/main.rs", "src/main.bl", "main.bl" }) |file| {
                Io.Dir.cwd().access(c.io, try path.join(c.a, &.{ p.dir, file }), .{}) catch continue;
                break file;
            } else null,
            .programs = true,
            .tests = false,
        });
        for (p.targets) |t| {
            if (t.kind == .build and !mem.startsWith(u8, path.basename(t.path), "build.")) {
                try c.note("{s}: name the build script build.rs, not {s}", .{ p.dir, t.path });
            }

            if (t.kind == .lib and !eq(path.stem(t.path), "lib")) {
                try c.note("{s}: name the library's file src/lib.rs, not {s}", .{ p.dir, t.path });
            }
            if (t.tests != .harness) {
                try c.note("{s}: {s} is not run with the harness of tests, which only a manifest can say", .{
                    p.dir,
                    t.path,
                });
            }
            if (t.required.len != 0) {
                try c.note("{s}: {s} needs features. Put a condition on its code.", .{ p.dir, t.path });
            }
            if (t.kind != .bin) continue;
            for (said) |x| {
                if (x.kind == .bin and eq(x.name, t.name) and eq(x.path, t.path)) break;
            } else try c.note("{s}: move {s} to src/bin/{s}{s}, which gives the program its name", .{
                p.dir,
                t.path,
                t.name,
                path.extension(t.path),
            });
        }
        for (said) |x| {
            if (x.kind == .bin) {
                for (p.targets) |t| {
                    if (t.kind == .bin and eq(x.path, t.path)) break;
                } else try c.note("{s}: {s} is a program now", .{ p.dir, x.path });
            }
        }
        if (p.links) |links| {
            try c.note("{s}: links = \"{s}\" has no place in package.bl. Keep the package in vendor/.", .{
                p.dir,
                links,
            });
        }
    }

    fn outside(c: *Conversion, p: m.Package, d: m.Dep) !void {
        const found: S = if (d.git) |source| blk: {
            const pin = c.lock.gitPin(d.package, source) catch |err| switch (err) {
                error.MissingGitPin => {
                    if (d.optional) {
                        try c.note("{s}: {s} ({s}) is not in Cargo.lock, so it is left out", .{
                            p.dir,
                            d.package,
                            source,
                        });
                        return;
                    }
                    return err;
                },
                else => return err,
            };
            if (!eq(d.req, "*")) {
                if (pin.version.len == 0) return error.MissingGitPin;
                if (!(try sv.Req.parse(d.req)).matches(try sv.Version.parse(pin.version))) {
                    return error.PathVersionMismatch;
                }
            }
            const remote = @import("gh_fetch.zig");
            if (remote.githubSpec(pin.url, pin.commit)) |spec| {
                break :blk try fmt.allocPrint(c.a, "github:{s}/{s}@{s}", .{ spec.owner, spec.repo, pin.commit });
            }
            break :blk try fmt.allocPrint(c.a, "git+{s}#{s}", .{ pin.url, pin.commit });
        } else blk: {
            const req = try sv.Req.parse(d.req);
            var version: ?S = null;
            var ids = c.lock.registry.keyIterator();
            while (ids.next()) |id| {
                if (!eq(id.name, d.package) or !req.matches(try sv.Version.parse(id.version))) continue;
                const edge = c.lock.edge(p.name, p.version, d.package, id.version);
                if (version == null or edge) version = id.version;
                if (edge) break;
            }
            break :blk version orelse {
                // An optional dependency that nothing turns on is not in the lock.
                try c.note("{s}: {s} {s} is not in Cargo.lock, so it is left out", .{ p.dir, d.package, d.req });
                return;
            };
        };
        const slot = try c.uses.getOrPut(c.a, d.package);
        if (!slot.found_existing) slot.value_ptr.* = .{ .version = found };
        const use = slot.value_ptr;
        if (!eq(use.version, found)) {
            const found_git = mem.startsWith(u8, found, "github:") or mem.startsWith(u8, found, "git+");
            const use_git = mem.startsWith(u8, use.version, "github:") or mem.startsWith(u8, use.version, "git+");
            if (found_git or use_git) return error.VersionConflict;
            try c.note(
                "{s}: takes {s} {s}, and others take {s}. A project has one version of a package that it names.",
                .{ p.dir, d.package, found, use.version },
            );
            if ((try sv.Version.parse(found)).order(try sv.Version.parse(use.version)) == .gt) use.version = found;
        }
        for (d.features) |feature| try use.features.put(c.a, feature, {});
        use.defaults = use.defaults or d.default_features;
        if (d.renamed and !eq(d.name, d.package)) {
            try c.note(renamed, .{ p.dir, d.package, d.name, try c.crate(d.package), try c.crate(d.name) });
        }
    }

    fn package(c: *Conversion, p: m.Package) !void {
        const a = c.a;
        const slot = try c.facts.getOrPut(a, p.dir);
        if (!slot.found_existing) slot.value_ptr.* = .{};
        const facts = slot.value_ptr;
        const file = for (p.targets) |t| {
            if (t.kind != .build) break t.path;
        } else "";
        const said = cargoTargetEdition(file);
        if (p.edition != said) facts.edition = p.edition;
        facts.manifest = try Io.Dir.cwd().readFileAlloc(
            c.io,
            try path.join(a, &.{ p.dir, "Cargo.toml" }),
            a,
            .limited(16 << 20),
        );
        const manifest = try @import("manifest.zig").parse(a, facts.manifest);
        facts.call_grant = manifest.call_grant;
        facts.call_context = manifest.call_context;
        var features: ArrayList(m.Feature) = .empty;
        for (p.features) |feature| {
            var values: ArrayList(S) = .empty;
            for (feature.values) |value| {
                if (mem.startsWith(u8, value, "dep:")) continue;
                const slash = mem.findScalar(u8, value, '/') orelse {
                    try values.append(a, value);
                    continue;
                };
                const alias = mem.trimEnd(u8, value[0..slash], "?");
                for (p.deps) |d| {
                    if (!eq(d.name, alias)) continue;
                    if (d.path) |dir| {
                        try values.append(
                            a,
                            try fmt.allocPrint(a, "{s}/{s}", .{ path.basename(dir), value[slash + 1 ..] }),
                        );
                    } else if (c.uses.getPtr(d.package)) |use| {
                        try use.features.put(a, value[slash + 1 ..], {});
                        try c.note("{s}: its feature {s} turned on {s}. The project does now.", .{
                            p.dir,
                            feature.name,
                            value,
                        });
                    }
                    break;
                }
            }
            if (eq(feature.name, "default")) {
                facts.default = values.items;
            } else {
                try features.append(a, .{ .name = feature.name, .values = values.items });
            }
        }
        // The name of an optional dependency is a feature too, where no other says `dep:` before it.
        implicit: for (p.deps) |d| {
            if (d.optional) {
                for (p.features) |feature| {
                    if (eq(feature.name, d.name)) continue :implicit;
                    for (feature.values) |value| {
                        if (mem.startsWith(u8, value, "dep:") and eq(value[4..], d.name)) continue :implicit;
                    }
                }
                for (features.items) |feature| if (eq(feature.name, d.name)) continue :implicit;
                try features.append(a, .{ .name = d.name, .values = &.{} });
            }
        }
        facts.features = features.items;
    }

    /// Cargo turns on features for each build, by who takes part in it. A project turns them on once.
    fn requests(c: *Conversion, p: m.Package) !void {
        for (p.deps) |d| {
            const dir = d.path orelse continue;
            const facts = c.facts.getPtr(dir) orelse {
                if (c.at(dir) == null) try c.note("{s}: {s} is no package of this workspace", .{ p.dir, dir });
                continue;
            };
            for (d.features) |feature| try (if (d.kind == .dev) &facts.tests else &facts.on).put(c.a, feature, {});
            const folder = try c.crate(path.basename(dir));
            const called = try c.crate(d.name);
            if (d.renamed and !eq(called, folder) and !eq(d.name, d.package)) {
                try c.note(renamed, .{ p.dir, d.package, d.name, folder, called });
            }
        }
    }

    /// What most packages say.
    fn common(c: *Conversion, name: S) !S {
        var votes: StringArrayHashMapUnmanaged(usize) = .empty;
        for (c.packages) |p| {
            for (p.env) |env| {
                if (eq(env.name, name) and env.value.len != 0) {
                    (try votes.getOrPutValue(c.a, env.value, 0)).value_ptr.* += 1;
                }
            }
        }
        var most: usize = 0;
        var out: S = "";
        for (votes.keys(), votes.values()) |value, count| {
            if (count > most) {
                most = count;
                out = value;
            }
        }
        return out;
    }

    fn list(w: *Io.Writer, items: []const S) !void {
        try w.writeByte('[');
        for (items, 0..) |item, i| try w.print("{s}\"{s}\"", .{ if (i == 0) "" else ", ", item });
        try w.writeByte(']');
    }

    fn key(w: *Io.Writer, name: S) !void {
        // A keyword needs the quotes as well.
        const lexed = @import("../syntax/lexer.zig");
        var buffer: [512]u8 = undefined;
        var fixed: std.heap.FixedBufferAllocator = .init(&buffer);
        const plain = if (lexed.lex(fixed.allocator(), name)) |x|
            x.tokens.len == 2 and x.tokens.items(.tag)[0] == .ident
        else |_|
            false;
        if (plain) try w.print("{s}: ", .{name}) else try w.print("\"{s}\": ", .{name});
    }

    fn project(c: *Conversion, w: *Io.Writer) !void {
        if (c.name.len != 0) try w.print("name: \"{s}\",\n", .{c.name});
        const license = try c.common("CARGO_PKG_LICENSE");
        if (license.len != 0) try w.print("license: \"{s}\",\n", .{license});
        const authors = try c.common("CARGO_PKG_AUTHORS");
        if (authors.len != 0) {
            var each = mem.splitScalar(u8, authors, ':');
            try w.writeAll("authors: [");
            while (each.next()) |author| {
                try w.print("{s}\"{s}\"", .{ if (author.ptr == authors.ptr) "" else ", ", author });
            }
            try w.writeAll("],\n");
        }
        const repository = try c.common("CARGO_PKG_REPOSITORY");
        if (repository.len != 0) try w.print("repository: \"{s}\",\n", .{repository});
        if (c.uses.count() != 0) {
            try w.writeAll("uses: (\n");
            for (try sorted(c.a, c.uses.keys())) |name| {
                const use = c.uses.get(name).?;
                try w.writeAll("    ");
                try key(w, name);
                if (use.features.count() == 0 and use.defaults) {
                    try w.print("\"{s}\",\n", .{use.version});
                    continue;
                }
                try w.print("(version: \"{s}\"", .{use.version});
                if (use.features.count() != 0) {
                    try w.writeAll(", features: ");
                    try list(w, try sorted(c.a, use.features.keys()));
                }
                try w.print("{s}),\n", .{if (use.defaults) "" else ", default_features: false"});
            }
            try w.writeAll("),\n");
        }
        var any = false;
        for (c.packages) |p| {
            const facts = c.facts.get(p.dir).?;
            if (facts.on.count() == 0) continue;
            if (!any) try w.writeAll("packages: (\n");
            any = true;
            try w.writeAll("    ");
            try key(w, short(p));
            try w.writeAll("(features: ");
            try list(w, try sorted(c.a, facts.on.keys()));
            try w.writeAll("),\n");
        }
        if (any) try w.writeAll("),\n");
        any = false;
        for (std.enums.values(m.Edition)) |edition| {
            var first = true;
            for (c.packages) |p| {
                if (c.facts.get(p.dir).?.edition == edition) {
                    if (!any) try w.writeAll("older: (\n");
                    any = true;
                    if (first) {
                        try w.print(
                            "    \"{s}\": [\n",
                            .{if (edition == .blaze) @import("project_file.zig").older_blaze else edition.name()},
                        );
                    }
                    first = false;
                    try w.print("        \"{s}\",\n", .{short(p)});
                }
            }
            if (!first) try w.writeAll("    ],\n");
        }
        if (any) try w.writeAll("),\n");
    }

    /// The lines of comment right above the feature `name`.
    fn comments(w: *Io.Writer, manifest: S, name: S) !void {
        const table = mem.find(u8, manifest, "[features]") orelse return;
        var lines = mem.splitScalar(u8, manifest[table..], '\n');
        _ = lines.first();
        var above: ?usize = null;
        while (lines.next()) |raw| {
            const line = mem.trim(u8, raw, " \t\r");
            const start = @intFromPtr(raw.ptr) - @intFromPtr(manifest.ptr);
            if (mem.startsWith(u8, line, "#")) {
                above = above orelse start;
                continue;
            }
            const from = above orelse start;
            above = null;
            if (mem.startsWith(u8, line, "[")) return;
            const equals = mem.findScalar(u8, line, '=') orelse continue;
            if (!eq(mem.trim(u8, line[0..equals], " \t\"'"), name)) continue;
            var said = mem.tokenizeAny(u8, manifest[from..start], "\r\n");
            while (said.next()) |text| {
                try w.print("    // {s}\n", .{mem.trimStart(u8, mem.trim(u8, text, " \t"), "# ")});
            }
            return;
        }
    }

    /// Whether the package has something to say.
    fn describe(c: *Conversion, facts: Facts, w: *Io.Writer) !bool {
        if (facts.features.len == 0 and facts.call_grant == null) return false;
        if (facts.features.len != 0) {
            try w.writeAll("features: (\n");
            for (facts.features) |feature| {
                try comments(w, facts.manifest, feature.name);
                try w.writeAll("    ");
                try key(w, feature.name);
                try list(w, feature.values);
                try w.writeAll(",\n");
            }
            try w.writeAll("),\n");
        }
        if (facts.default.len != 0) {
            try w.writeAll("default: ");
            try list(w, facts.default);
            try w.writeAll(",\n");
        }
        if (facts.tests.count() != 0) {
            try w.writeAll("test: ");
            try list(w, try sorted(c.a, facts.tests.keys()));
            try w.writeAll(",\n");
        }
        if (facts.call_grant) |name| try w.print("call_grant: \"{s}\",\n", .{name});
        if (facts.call_context) |name| try w.print("call_context: \"{s}\",\n", .{name});
        return true;
    }
};

/// `more` are packages in folders below `root` that its workspace leaves out.
pub fn convert(a: A, io: Io, root: S, more: []const S, w: *Io.Writer) !void {
    const cwd = Io.Dir.cwd();
    const all = try workspace.readSelected(a, io, root, .all);
    if (!eq(all.dir, root)) {
        try w.print("{s} is of the workspace in {s}: convert that\n", .{ root, all.dir });
        return error.NotTheWorkspace;
    }
    const at = try path.join(a, &.{ root, "project.bl" });
    if (cwd.access(io, at, .{})) |_| {
        try w.print("{s} exists\n", .{at});
        return error.PathAlreadyExists;
    } else |err| if (err != error.FileNotFound) return err;
    var packages: ArrayList(m.Package) = .empty;
    for (all.roots) |p| if (mem.find(u8, p.dir, "/vendor/") == null) try packages.append(a, p);
    for (more) |dir| {
        const p = try workspace.single(a, io, dir);
        for (packages.items) |old| {
            if (eq(old.dir, p.dir)) break;
        } else try packages.append(a, p);
    }
    mem.sort(m.Package, packages.items, {}, struct {
        fn before(_: void, x: m.Package, y: m.Package) bool {
            return less({}, path.basename(x.dir), path.basename(y.dir));
        }
    }.before);
    var c: Conversion = .{
        .a = a,
        .io = io,
        .root = root,
        .lock = try graph.readLock(a, io, root),
        .packages = packages.items,
    };
    try c.findName();
    for (c.packages) |p| for (p.deps) |d| if (d.path == null) try c.outside(p, d);
    for (c.packages) |p| {
        try c.names(p);
        try c.package(p);
    }
    for (c.packages) |p| try c.requests(p);
    for (all.patches) |patch| switch (patch.source) {
        .git => try c.note("[patch] of {s} with a Git source: use \"github:OWNER/REPO@COMMIT\"", .{patch.package}),
        .path => |dir| try c.note("[patch] of {s}: move {s} to vendor/{s}", .{ patch.package, dir, patch.package }),
    };
    for (c.facts.keys(), c.facts.values()) |dir, *facts| {
        for (facts.default) |name| {
            _ = facts.on.orderedRemove(name);
            _ = facts.tests.orderedRemove(name);
        }
        for (facts.on.keys()) |name| _ = facts.tests.orderedRemove(name);
        var text: Io.Writer.Allocating = .init(a);
        if (try c.describe(facts.*, &text.writer)) {
            const manifest = try path.join(a, &.{ dir, "package.bl" });
            try publication.write(io, cwd, manifest, &.{text.written()}, .{ .sync = .file });
        }
    }
    var text: Io.Writer.Allocating = .init(a);
    try c.project(&text.writer);
    try publishProject(io, at, text.written());
    for (c.notes.items) |line| {
        try w.print("{s}\n", .{if (mem.startsWith(u8, line, root)) line[root.len + 1 ..] else line});
    }
    try w.print(
        "wrote {s} for {d} packages. Next: blaze lock, then blaze from-cargo --compare, then delete the manifests.\n",
        .{ at, c.packages.len },
    );
}

/// A failed conversion must be retryable. A concurrent conversion or edit
/// can create the project after the initial existence check.
pub fn publishProject(io: Io, at: S, bytes: S) !void {
    try publication.write(io, .cwd(), at, &.{bytes}, .{ .mode = .immutable, .sync = .file });
}

const Differences = struct {
    a: A,
    root: S,
    /// What differs, with how many packages have it and the first of them.
    all: StringArrayHashMapUnmanaged(struct { count: usize, first: S }) = .empty,
    from: S = "",

    fn add(d: *Differences, comptime text: S, args: anytype) !void {
        const slot = try d.all.getOrPut(d.a, try fmt.allocPrint(d.a, text, args));
        if (slot.found_existing) slot.value_ptr.count += 1 else slot.value_ptr.* = .{ .count = 1, .first = d.from };
    }

    fn shown(d: *const Differences, u: Unit) !S {
        const file = if (mem.startsWith(u8, u.root, d.root))
            u.root[d.root.len + 1 ..]
        else
            try fmt.allocPrint(d.a, "{s}-{s}", .{ u.package.name, u.package.version });
        return fmt.allocPrint(d.a, "{s}{s}", .{ file, if (u.harness) " (tests)" else "" });
    }

    fn same(x: Unit, y: Unit) bool {
        return eq(x.root, y.root) and x.harness == y.harness and x.host == y.host;
    }

    fn about(u: Unit, only: ?S, apart: []const S) bool {
        if (only) |dir| return eq(u.package.dir, dir);
        for (apart) |dir| if (eq(u.package.dir, dir)) return false;
        return true;
    }

    fn missing(d: *Differences, comptime what: S, u: Unit, from: []const S, in: []const S) !void {
        next: for (from) |name| {
            if (eq(name, "default")) continue;
            for (in) |other| if (eq(name, other)) continue :next;
            try d.add("{s}: {s} {s}", .{ try d.shown(u), what, name });
        }
    }

    /// Only units of the package in `only`, or all but those of the packages in `apart`.
    fn compare(d: *Differences, old: []const Unit, new: []const Unit, only: ?S, apart: []const S) !void {
        for ([_][2][]const Unit{ .{ old, new }, .{ new, old } }, 0..) |side, i| {
            for (side[0]) |u| {
                if (!about(u, only, apart)) continue;
                for (side[1]) |x| {
                    if (same(u, x)) break;
                } else try d.add("{s}: {s}", .{
                    try d.shown(u),
                    if (i == 0) "only Cargo has it" else "only the project has it",
                });
            }
        }
        for (old) |u| {
            if (about(u, only, apart)) {
                for (new) |x| {
                    if (same(u, x)) {
                        if (u.edition != x.edition) {
                            try d.add("{s}: edition {s}, now {s}", .{
                                try d.shown(u),
                                u.edition.name(),
                                x.edition.name(),
                            });
                        }
                        if (u.target.kind != x.target.kind) {
                            try d.add("{s}: {t}, now {t}", .{ try d.shown(u), u.target.kind, x.target.kind });
                        }
                        try d.missing("no longer has the feature", u, u.features, x.features);
                        try d.missing("also has the feature", u, x.features, u.features);
                        // A dependency that the code never names is left out, and `only Cargo has it` says so where
                        // that matters.
                        for (x.dependencies) |dep| {
                            for (u.dependencies) |o| {
                                if (eq(old[o.unit].root, new[dep.unit].root)) break;
                            } else try d.add("{s}: also uses {s}", .{ try d.shown(u), dep.extern_name });
                        }
                        for (u.dependencies) |dep| {
                            for (x.dependencies) |o| {
                                if (eq(old[dep.unit].root, new[o.unit].root)) break;
                            } else try d.add("{s}: does not name {s}", .{ try d.shown(u), dep.extern_name });
                        }
                        break;
                    }
                }
            }
        }
    }
};

fn planned(a: A, cache: *graph.Cache, dir: S, testing: bool, cargo: bool, w: *Io.Writer) !?[]const Unit {
    cache.cargo = cargo;
    defer cache.cargo = false;
    var opts: m.Options = .own;
    opts.testing = testing;
    return graph.plan(a, cache, dir, opts) catch |err| {
        if (err == error.OutOfMemory) return err;
        try w.print("{s}{s} from {s}: {t} {s} {s}\n", .{
            dir,
            if (testing) " (tests)" else "",
            if (cargo) "Cargo.toml" else "project.bl",
            err,
            cache.clash,
            cache.last_missing orelse "",
        });
        return null;
    };
}

/// Plans the whole project from both, with and without its tests. 0 when nothing differs. One package alone can
/// get fewer features from Cargo, which turns them on for each build anew.
pub fn compare(a: A, cache: *graph.Cache, root: S, w: *Io.Writer) !u8 {
    const members = (try graph.Project.open(a, cache, root)).members;
    var d: Differences = .{ .a = a, .root = root };
    var failed: usize = 0;
    var units: usize = 0;
    for ([_]bool{ false, true }) |testing| {
        const old = try planned(a, cache, root, testing, true, w);
        const new = try planned(a, cache, root, testing, false, w);
        if (old == null or new == null) {
            failed += 1;
            continue;
        }
        // What the workspace leaves out is planned alone.
        var apart: ArrayList(S) = .empty;
        next: for (members) |member| {
            for (old.?) |u| if (eq(u.package.dir, member.dir)) continue :next;
            try apart.append(a, member.dir);
        }
        d.from = if (testing) "with tests" else "without tests";
        units += old.?.len;
        try d.compare(old.?, new.?, null, apart.items);
        for (apart.items) |dir| {
            if (try planned(a, cache, dir, testing, true, w)) |alone| {
                try d.compare(alone, new.?, dir, &.{});
            } else {
                failed += 1;
            }
        }
    }
    const lines = try sorted(a, d.all.keys());
    for (lines) |line| {
        const x = d.all.get(line).?;
        try w.print("{s}{s}\n", .{ line, if (x.count == 2) "" else try fmt.allocPrint(a, " ({s})", .{x.first}) });
    }
    try w.print("{d} packages, {d} crates compared, {d} plans failed, {d} differences\n", .{
        members.len,
        units,
        failed,
        lines.len,
    });
    return @intFromBool(lines.len + failed != 0);
}

test "rust.package a converted workspace plans what its Cargo manifests plan" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][2]S{
        .{
            "Cargo.toml",
            "[workspace]\nmembers = ['packages/*']\n[workspace.dependencies]\nours-json = { path = 'packages/json', features = ['fast'] }\nours-check = { path = 'packages/check' }\n",
        },
        .{
            "packages/json/Cargo.toml",
            "[package]\nname = 'ours-json'\nversion = '1.0.0'\nedition = '2021'\n[features]\ndefault = ['base']\n# What each needs.\nbase = []\nfast = ['dep:ours-check', 'ours-check/deep']\ntesting = []\n[dependencies]\nours-check = { workspace = true, optional = true }\n[dev-dependencies]\nours-app = { path = '../app' }\n",
        },
        .{
            "packages/json/src/lib.bl",
            "#[cfg(feature = \"fast\")] pub use ours_check::Check; #[cfg(test)] use ours_app::x;",
        },
        .{
            "packages/check/Cargo.toml",
            "[package]\nname = 'ours-check'\nversion = '1.0.0'\nedition = '2024'\n[features]\ndeep = []\n[lib]\nproc-macro = true\n",
        },
        .{
            "packages/check/src/lib.bl",
            "#[proc_macro_derive(Check)] pub fn check(x: proc_macro::TokenStream) -> proc_macro::TokenStream { x }",
        },
        .{
            "packages/app/Cargo.toml",
            "[package]\nname = 'ours-app'\nversion = '1.0.0'\nedition = '2024'\n[dependencies]\nours-json.workspace = true\n[dev-dependencies]\nours-json = { path = '../json', features = ['testing'] }\n[[bin]]\nname = 'ours-app'\npath = 'src/bin/ours-app.rs'\n",
        },
        .{ "packages/app/src/lib.rs", "pub use ours_json::Check as x;" },
        .{ "packages/app/src/bin/ours-app.rs", "fn main() { ours_app::run(); }" },
        .{ "packages/app/tests/run.rs", "use ours_json::Check;" },
    }) |x| {
        try tmp.dir.createDirPath(io, path.dirname(x[0]) orelse ".");
        try tmp.dir.writeFile(io, .{ .sub_path = x[0], .data = x[1] });
    }
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var out: Io.Writer.Allocating = .init(a);
    try convert(a, io, root, &.{}, &out.writer);
    // Nothing for the user to do by hand.
    try t.expectEqual(1, mem.count(u8, out.written(), "\n"));
    try t.expectEqualStrings(
        \\name: "ours",
        \\packages: (
        \\    json: (features: ["fast"]),
        \\),
        \\older: (
        \\    "2021": [
        \\        "json",
        \\    ],
        \\    "2024": [
        \\        "check",
        \\    ],
        \\),
        \\
    , try tmp.dir.readFileAlloc(io, "project.bl", a, .limited(4096)));
    try t.expectEqualStrings(
        \\features: (
        \\    // What each needs.
        \\    base: [],
        \\    fast: ["check/deep"],
        \\    testing: [],
        \\),
        \\default: ["base"],
        \\test: ["testing"],
        \\
    , try tmp.dir.readFileAlloc(io, "packages/json/package.bl", a, .limited(4096)));
    try t.expectError(error.PathAlreadyExists, convert(a, io, root, &.{}, &out.writer));
    var cache: graph.Cache = .{ .a = a, .io = io, .until = null, .src_dir = "", .index_dir = root };
    out.clearRetainingCapacity();
    try t.expectEqual(0, try compare(a, &cache, root, &out.writer));
    try t.expectEqualStrings("3 packages, 13 crates compared, 0 plans failed, 0 differences\n", out.written());
    // Without what the code says, they differ.
    try tmp.dir.writeFile(io, .{ .sub_path = "packages/app/src/lib.rs", .data = "" });
    out.clearRetainingCapacity();
    try t.expectEqual(1, try compare(a, &cache, root, &out.writer));
    // Windows has its own separator.
    mem.replaceScalar(u8, out.written(), '\\', '/');
    try t.expect(mem.find(u8, out.written(), "packages/app/src/lib.rs: does not name ours_json\n") != null);
}

test "rust.package from-cargo converts locked git dependencies and compares cleanly" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][2]S{
        .{ "repo/Cargo.toml", "[workspace]\nmembers = [\"crates/ext\"]\n" },
        .{ "repo/crates/ext/Cargo.toml", "[package]\nname = \"ext\"\nversion = \"0.3.0\"\nedition = \"2024\"\n" },
        .{ "repo/crates/ext/src/lib.rs", "pub fn ping() -> i32 { 7 }\n" },
        .{ "ws/Cargo.toml", "[workspace]\nmembers = [\"packages/app\"]\n" },
        .{ "ws/packages/app/src/lib.rs", "pub fn go() -> i32 { ext::ping() }\n" },
    }) |f| {
        try tmp.dir.createDirPath(io, path.dirname(f[0]) orelse ".");
        try tmp.dir.writeFile(io, .{ .sub_path = f[0], .data = f[1] });
    }
    try tmp.dir.createDirPath(io, "home");
    const repo = try tmp.dir.realPathFileAlloc(io, "repo", a);
    const home = try tmp.dir.realPathFileAlloc(io, "home", a);
    const root = try tmp.dir.realPathFileAlloc(io, "ws", a);
    var env = try t.environ.createMap(a);
    try env.put("GIT_TERMINAL_PROMPT", "0");
    try env.put("GIT_CONFIG_NOSYSTEM", "1");
    try env.put("GIT_CONFIG_GLOBAL", "/dev/null");
    for ([_][]const S{
        &.{ "git", "-c", "core.hooksPath=/dev/null", "init", "--quiet", "-b", "main", "--", repo },
        &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", repo, "config", "user.email", "test@example.invalid" },
        &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", repo, "config", "user.name", "Test" },
        &.{ "git", "-c", "core.hooksPath=/dev/null", "-C", repo, "add", "." },
        &.{
            "git",                  "-c",     "core.hooksPath=/dev/null",
            "-C",                   repo,     "-c",
            "commit.gpgsign=false", "commit", "--quiet",
            "-m",                   "init",
        },
    }) |argv| {
        const res = try std.process.run(a, io, .{ .argv = argv, .environ_map = &env });
        try t.expect(res.term == .exited and res.term.exited == 0);
    }
    const rev_res = try std.process.run(a, io, .{
        .argv = &.{ "git", "-C", repo, "rev-parse", "HEAD" },
        .environ_map = &env,
    });
    try t.expect(rev_res.term == .exited and rev_res.term.exited == 0);
    const rev = mem.trimEnd(u8, rev_res.stdout, "\r\n");
    const url = try fmt.allocPrint(a, "file://{s}", .{repo});
    try tmp.dir.writeFile(io, .{ .sub_path = "ws/packages/app/Cargo.toml", .data = try fmt.allocPrint(a,
        \\[package]
        \\name = "app"
        \\version = "0.1.0"
        \\edition = "2024"
        \\[dependencies]
        \\ext = {{ git = "{s}", branch = "main" }}
        \\
    , .{url}) });
    try tmp.dir.writeFile(io, .{ .sub_path = "ws/Cargo.lock", .data = try fmt.allocPrint(a,
        \\version = 4
        \\[[package]]
        \\name = "ext"
        \\version = "0.3.0"
        \\source = "git+{s}?branch=main#{s}"
        \\
    , .{ url, rev }) });

    var out: Io.Writer.Allocating = .init(a);
    try convert(a, io, root, &.{}, &out.writer);
    const project_text = try tmp.dir.readFileAlloc(io, "ws/project.bl", a, .limited(4096));
    const expected_pin = try fmt.allocPrint(a, "ext: \"git+{s}#{s}\"", .{ url, rev });
    try t.expect(mem.find(u8, project_text, expected_pin) != null);

    var log: Io.Writer.Allocating = .init(a);
    var cache: graph.Cache = .{
        .a = a,
        .io = io,
        .until = null,
        .home = home,
        .src_dir = "",
        .index_dir = root,
        .download = .{ .allocator = a, .log = &log.writer, .env = &env },
    };
    try graph.updateLock(a, &cache, root);
    out.clearRetainingCapacity();
    try t.expectEqual(0, try compare(a, &cache, root, &out.writer));
}
