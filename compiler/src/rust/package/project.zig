//! Only selected roots and requested local dependencies pay to read source.
const std = @import("std");
const m = @import("model.zig");
const graph = @import("mod.zig");
const discover = @import("discover.zig");
const Member = discover.Member;
const references = @import("references.zig");
const failure = @import("failure.zig");
const file = @import("project_file.zig");
const facts = @import("package_file.zig");
const cfg = @import("cfg.zig");
const units = @import("units.zig");
const Vendor = @import("vendor.zig").Vendor;
const Record = @import("index.zig").Record;
const Lock = @import("lock.zig").Lock;
const project_lock = @import("project_lock.zig");
const A = std.mem.Allocator;
const S = m.S;
const path = std.fs.path;
const cwd = std.Io.Dir.cwd;
const ArrayList = std.ArrayList;
const Io = std.Io;
const StringHashMapUnmanaged = std.StringHashMapUnmanaged;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;

fn eq(x: S, y: S) bool {
    return mem.eql(u8, x, y);
}

fn exists(io: Io, name: S) !bool {
    cwd().access(io, name, .{}) catch |err| {
        if (err == error.FileNotFound) return false;
        return err;
    };
    return true;
}

/// What the files of the project say, before any source is read.
pub const Project = struct {
    file: file.Project,
    members: []const Member,

    pub fn open(a: A, c: *graph.Cache, root: S) !Project {
        const name = try path.join(a, &.{ root, "project.bl" });
        const bytes = try cwd().readFileAlloc(c.io, name, a, .limited(4 << 20));
        const text = try file.parse(a, bytes, &c.clash);
        return .{ .file = text, .members = try discover.members(a, c.io, root, text.name, &c.clash) };
    }

    pub fn find(p: Project, name: S) ?Member {
        for (p.members) |member| if (eq(member.name, name)) return member;
        for (p.members) |member| if (eq(member.short, name)) return member;
        return null;
    }
};

pub const Location = struct {
    root: S,
    dir: S,

    fn selected(l: Location, a: A, all: []const Member) ![]const Member {
        for (all) |p| if (eq(p.dir, l.dir)) return a.dupe(Member, &.{p});
        if (!eq(l.root, l.dir) or all.len == 0) return error.NoTargets;
        return all;
    }

    pub fn dirs(l: Location, a: A, c: *graph.Cache) ![]const S {
        const chosen = try l.selected(a, (try Project.open(a, c, l.root)).members);
        const out = try a.alloc(S, chosen.len);
        for (chosen, out) |p, *d| d.* = p.dir;
        return out;
    }
};

pub fn locate(a: A, c: *graph.Cache, dir: S) !?Location {
    return locateBelow(a, c, dir, null);
}

fn locateBelow(a: A, c: *graph.Cache, dir: S, limit: ?S) !?Location {
    if (limit == null and c.cargo) return null;
    const abs = if (path.isAbsolute(dir))
        try path.resolveAlloc(a, &.{dir})
    else
        try cwd().realPathFileAlloc(c.io, dir, a);
    if (limit) |base| {
        if (!@import("workspace.zig").within(base, abs)) return error.OutsideGitCheckout;
    } else if (c.src_dir.len != 0 and @import("workspace.zig").within(c.src_dir, abs)) return null;
    var here: S = abs;
    while (true) {
        if (try exists(c.io, try path.join(a, &.{ here, "project.bl" }))) return .{ .root = here, .dir = abs };
        if (limit) |base| if (eq(here, base)) return null;
        // As in `discover.members`: what the project does not have is not of it.
        if (!discover.searched(path.basename(here)) or try discover.workspace(a, c.io, here)) return null;
        const parent = path.dirname(here) orelse return null;
        if (parent.len >= here.len) return null;
        if (limit) |base| if (!@import("workspace.zig").within(base, parent)) return null;
        here = parent;
    }
}

/// The ending of a file says the language. `older` in project.bl is for code that has not moved yet.
fn editionOf(older: ?m.Edition, source: S) m.Edition {
    return older orelse if (mem.endsWith(u8, source, ".rs")) .rust2024 else .blaze2027;
}

pub const Written = struct {
    dir: S,
    older: ?m.Edition = null,

    pub fn edition(w: Written, source: S) m.Edition {
        return editionOf(w.older, source);
    }
};

/// The packages that lie in `dir` or below it, for a tool that reads their files. Null when `dir` is of no project.
pub fn packagesIn(a: A, c: *graph.Cache, dir: S) !?[]const Written {
    const l = try locate(a, c, dir) orelse return null;
    const project = try Project.open(a, c, l.root);
    var out: ArrayList(Written) = .empty;
    for (project.members) |member| {
        if (@import("workspace.zig").within(l.dir, member.dir)) {
            const older = for (project.file.older) |x| {
                if (member.called(x.package)) break x.edition;
            } else null;
            try out.append(a, .{ .dir = member.dir, .older = older });
        }
    }
    return out.items;
}

const Candidate = union(enum) { member: Member, outside: file.Use };
const Visible = std.StringArrayHashMapUnmanaged(Candidate);

pub const reserved = discover.reserved;

/// First segments available to every member, including its own library.
fn visiblePackages(a: A, project: Project, why: *S) !Visible {
    var out: Visible = .empty;
    for (project.members) |member| {
        if (member.lib != null) try out.put(a, try units.normalized(a, member.name), .{ .member = member });
    }
    for (project.file.uses) |use| {
        const key = try units.normalized(a, use.name);
        if (out.contains(key)) {
            why.* = try fmt.allocPrint(a, "ambiguous package name {s}", .{key});
            return error.AmbiguousExtern;
        }
        try out.put(a, key, .{ .outside = use });
    }
    for (project.members) |member| {
        if (member.lib != null) {
            // Rust's own crates and those from outside keep their names. The whole name still works.
            const key = try units.normalized(a, member.short);
            if (reserved(key)) continue;
            const slot = try out.getOrPut(a, key);
            if (!slot.found_existing) slot.value_ptr.* = .{ .member = member };
        }
    }
    return out;
}

/// The package in `dir` of a project, for a program outside it that has a path to it. Null when no project has it.
pub fn fromOutside(c: *graph.Cache, dir: S) anyerror!?m.Package {
    return fromOutsideAt(c, dir, null);
}

/// Like `fromOutside`, bounded to a Git checkout at `limit` so neither workspace discovery nor `path:` escapes it.
pub fn fromOutsideBelow(c: *graph.Cache, dir: S, limit: S) anyerror!?m.Package {
    std.debug.assert(path.isAbsolute(limit));
    return fromOutsideAt(c, dir, limit);
}

fn fromOutsideAt(c: *graph.Cache, dir: S, limit: ?S) anyerror!?m.Package {
    const l = try locateBelow(c.a, c, dir, limit) orelse return null;
    const key = if (limit) |base| try mem.concat(c.a, u8, &.{ base, "\x00", l.root }) else l.root;
    const slot = try c.projects.getOrPut(c.a, key);
    if (!slot.found_existing) {
        errdefer _ = c.projects.remove(key);
        const p = try c.a.create(Provider);
        p.* = try Provider.init(c.a, c, l.root);
        p.limit = limit;
        var opts = c.options;
        // These are of the package that the command is about.
        opts.features = &.{};
        opts.all_features = false;
        opts.default_features = true;
        if (limit != null) opts.testing = false;
        try p.start(&.{}, opts);
        slot.value_ptr.* = p;
    }
    const p = slot.value_ptr.*;
    if (limit) |base| {
        std.debug.assert(p.limit != null);
        std.debug.assert(eq(p.limit.?, base));
        // A checkout root directory is named after its commit hash, not a stable package name.
        if (eq(l.dir, base) and p.project.file.name.len == 0) return null;
    }
    return try p.package(p.by_dir.get(l.dir) orelse return null, false);
}

pub const Provider = struct {
    a: A,
    c: *graph.Cache,
    project: Project,
    visible: Visible,
    by_dir: StringHashMapUnmanaged(Member) = .empty,
    older: StringHashMapUnmanaged(m.Edition) = .empty,
    facts: StringHashMapUnmanaged(facts.Package) = .empty,
    /// By folder: the features that this build turns on. Every program of a project gets the same package.
    on: StringHashMapUnmanaged(Names) = .empty,
    /// By folder: what `package` says of those that this build uses. The solver asks again with each try.
    built: StringHashMapUnmanaged(m.Package) = .empty,
    opts: m.Options = .own,
    github_dirs: StringHashMapUnmanaged(S) = .empty,
    checkout_specs: StringHashMapUnmanaged(S) = .empty,
    vendor: Vendor,
    /// The canonical directory of the project, whose members may name files in it.
    workspace: S,
    /// When loaded from a Git checkout, no `path:` dependency may escape this root.
    limit: ?S = null,

    /// "PACKAGE -> PACKAGE" and the first place that names it.
    named: StringHashMapUnmanaged(references.Place) = .empty,

    const Names = std.StringArrayHashMapUnmanaged(void);

    fn init(a: A, c: *graph.Cache, root: S) !Provider {
        const project = if (c.shared) |shared| try shared.open(root) else try Project.open(a, c, root);
        var p: Provider = .{
            .a = a,
            .c = c,
            .project = project,
            .visible = try visiblePackages(a, project, &c.clash),
            .vendor = try Vendor.init(a, c, root),
            .workspace = try cwd().realPathFileAlloc(c.io, root, a),
        };
        for (project.file.older) |x| if (project.find(x.package)) |member| try p.older.put(a, member.dir, x.edition);
        for (project.members) |member| {
            try p.by_dir.put(a, member.dir, member);
            if (member.facts) {
                if (try facts.read(a, c.io, member.dir, &c.clash)) |known| {
                    if (known.source != null) {
                        c.clash = try fmt.allocPrint(
                            a,
                            "{s} has source and a package.bl that pins it elsewhere",
                            .{member.dir},
                        );
                        return error.PinnedSourcePackage;
                    }
                    try p.facts.put(a, member.dir, known);
                }
            }
        }
        return p;
    }

    fn factsOf(p: *const Provider, member: Member) facts.Package {
        return p.facts.get(member.dir) orelse .{};
    }

    fn turnOn(p: *Provider, member: Member, names: []const S) !void {
        const Wanted = struct { member: Member, name: S };
        var work: ArrayList(Wanted) = .empty;
        for (names) |name| try work.append(p.a, .{ .member = member, .name = name });
        while (work.pop()) |want| {
            if (mem.findScalar(u8, want.name, '/')) |slash| {
                const child = p.project.find(want.name[0..slash]) orelse {
                    p.c.clash = try fmt.allocPrint(p.a, "{s} turns on {s}, which is of no package in this project", .{
                        want.member.name,
                        want.name,
                    });
                    return error.UnknownProjectPackage;
                };
                try work.append(p.a, .{ .member = child, .name = want.name[slash + 1 ..] });
                continue;
            }
            const values = for (p.factsOf(want.member).features) |feature| {
                if (eq(feature.name, want.name)) break feature.values;
            } else {
                p.c.clash = try fmt.allocPrint(p.a, "{s} has no feature {s} in its package.bl", .{
                    want.member.name,
                    want.name,
                });
                return error.UnknownFeature;
            };
            const slot = try p.on.getOrPut(p.a, want.member.dir);
            if (!slot.found_existing) slot.value_ptr.* = .empty;
            if ((try slot.value_ptr.getOrPut(p.a, want.name)).found_existing) continue;
            for (values) |value| try work.append(p.a, .{ .member = want.member, .name = value });
        }
    }

    fn start(p: *Provider, chosen: []const Member, opts: m.Options) !void {
        p.on = .empty;
        p.built = .empty;
        p.opts = opts;
        for (p.project.members) |member| {
            const known = p.factsOf(member);
            const use_default = opts.default_features or opts.all_features or for (chosen) |c| {
                if (eq(c.dir, member.dir)) break false;
            } else true;
            if (use_default) try p.turnOn(member, known.default);
            if (opts.testing) try p.turnOn(member, known.@"test");
        }
        for (p.project.file.packages) |override| {
            const member = p.project.find(override.name) orelse {
                p.c.clash = try fmt.allocPrint(p.a, "no project package named {s}", .{override.name});
                return error.UnknownProjectPackage;
            };
            try p.turnOn(member, override.features);
        }
        for (chosen) |member| {
            try p.turnOn(member, opts.features);
            if (opts.all_features) for (p.factsOf(member).features) |feature| try p.turnOn(member, &.{feature.name});
        }
    }

    fn edition(p: *const Provider, member: Member, source: S) m.Edition {
        return editionOf(p.older.get(member.dir), source);
    }

    fn recordGitSpec(p: *Provider, dir: S, spec: S) !void {
        try p.github_dirs.put(p.a, dir, spec);
        if (p.c.checkoutRoot(dir)) |root| {
            const slot = try p.checkout_specs.getOrPut(p.a, root);
            if (!slot.found_existing) slot.value_ptr.* = spec;
        }
        try p.c.recordCheckoutSpec(dir, spec);
    }

    fn dependency(p: *Provider, name: S, candidate: Candidate) !m.Dep {
        switch (candidate) {
            .member => |child| {
                // In a Git checkout, `Cache.local` loads a sibling's `Cargo.toml` before `project.bl`,
                // so match its Cargo package name when present without recursing into sibling source.
                const pkg_name = if (p.limit) |base| blk: {
                    if (@import("workspace.zig").singleBelow(p.a, p.c.io, child.dir, base)) |cargo_pkg|
                        break :blk cargo_pkg.name
                    else |err| switch (err) {
                        error.FileNotFound, error.MissingPackage => break :blk child.name,
                        else => return err,
                    }
                } else child.name;
                return .{ .name = name, .package = pkg_name, .renamed = true, .path = child.dir };
            },
            .outside => |use| {
                var dep: m.Dep = .{
                    .name = use.name,
                    .package = use.name,
                    .renamed = true,
                    .features = use.features,
                    .default_features = use.default_features,
                };
                if (mem.startsWith(u8, use.version, "github:") or mem.startsWith(u8, use.version, "git+")) {
                    const dir = try p.vendor.git(use.name, use.version);
                    try p.recordGitSpec(dir, use.version);
                    dep.package = (try p.c.local(dir)).name;
                    dep.path = dir;
                } else if (mem.cutPrefix(u8, use.version, "path:")) |dir| {
                    if (p.limit) |base| {
                        const resolved = try path.resolveAlloc(p.a, &.{dir});
                        if (!@import("workspace.zig").within(base, resolved)) return error.OutsideGitCheckout;
                    }
                    dep.package = (try p.c.local(dir)).name;
                    dep.path = dir;
                } else dep.req = try mem.concat(p.a, u8, &.{ "=", use.version });
                return dep;
            },
        }
    }

    /// Adds what `files` name on one system or on both, unless `before` has it already.
    fn depend(
        p: *Provider,
        member: Member,
        deps: *ArrayList(m.Dep),
        files: []const S,
        enabled: []const S,
        kind: @FieldType(m.Dep, "kind"),
        before: []const m.Dep,
    ) !bool {
        const a = p.a;
        const two = kind != .build and !eq(p.opts.host, p.opts.target);
        var results: [2]references.Result = @splat(.{});
        const triples = [2]S{ if (kind == .build) p.opts.host else p.opts.target, p.opts.host };
        const sides = [2]cfg.Side{ if (kind == .build) .host else .target, .host };
        for (results[0..if (two)
            2
        else
            1], triples[0..if (two) 2 else 1], sides[0..if (two) 2 else 1]) |*result, triple, side|
        {
            const flags = try mem.concat(
                a,
                S,
                &.{ try cfg.flags(triple, side), enabled, if (kind == .dev) &.{"test"} else &.{} },
            );
            result.* = if (p.c.shared) |shared|
                try shared.scans.of(p.c.io, p.workspace, member.dir, files, flags)
            else
                try references.of(a, p.c.io, p.workspace, member.dir, files, flags);
        }
        for (results, triples, 0..) |result, triple, i| {
            for (result.names.keys(), result.names.values()) |name, place| {
                const other = two and results[1 - i].names.contains(name);
                if (other and i == 1) continue;
                const candidate = p.visible.get(name) orelse continue;
                if (candidate == .member and eq(candidate.member.dir, member.dir)) continue;
                var dep = try p.dependency(name, candidate);
                if (candidate == .member) {
                    _ = try p.named.getOrPutValue(
                        a,
                        try fmt.allocPrint(a, "{s} -> {s}", .{ member.name, candidate.member.name }),
                        place,
                    );
                }
                dep.kind = kind;
                if (two and !other) dep.target = triple;
                for (before) |x| {
                    if (eq(x.name, dep.name) and
                        (x.target == null or (dep.target != null and eq(x.target.?, dep.target.?))))
                    {
                        break;
                    }
                } else try deps.append(a, dep);
            }
        }
        return results[0].proc_macro;
    }

    fn package(p: *Provider, member: Member, root: bool) !m.Package {
        errdefer if (p.c.clash.len == 0) {
            p.c.clash = member.name;
        };
        const a = p.a;
        const targets = try a.dupe(m.Target, try @import("targets.zig").laid(a, p.c.io, member.dir, .{
            .library = try units.normalized(a, member.name),
            .program = member.short,
            .lib = member.lib,
            .main = member.main,
            .programs = root,
            .tests = root and p.opts.testing,
        }));
        if (targets.len == 0) return error.MissingLibraryTarget;
        const package_edition = p.edition(member, member.lib orelse member.main orelse targets[targets.len - 1].path);
        try @import("no_script.zig").check(p.c, member.dir, package_edition, targets);
        var features: ArrayList(m.Feature) = .empty;
        var enabled: ArrayList(S) = .empty;
        if (p.on.get(member.dir)) |on| {
            try features.append(a, .{ .name = "default", .values = on.keys() });
            for (on.keys()) |name| {
                if (!eq(name, "default")) try features.append(a, .{ .name = name, .values = &.{} });
                try enabled.append(a, try fmt.allocPrint(a, "feature=\"{s}\"", .{name}));
            }
        }
        var code: ArrayList(S) = .empty;
        var tested: ArrayList(S) = .empty;
        var deps: ArrayList(m.Dep) = .empty;
        for (targets) |*t| {
            t.edition = p.edition(member, t.path);
            if (t.kind == .build) {
                _ = try p.depend(member, &deps, &.{t.path}, enabled.items, .build, &.{});
                continue;
            }
            if (t.kind != .@"test") try code.append(a, t.path);
            try tested.append(a, t.path);
        }
        if (tested.items.len == 0) return error.MissingLibraryTarget;
        const first = deps.items.len;
        const macros = try p.depend(member, &deps, code.items, enabled.items, .normal, &.{});
        if (macros) {
            for (targets) |*t| {
                if (t.kind == .lib) {
                    t.kind = .proc_macro;
                }
            }
        }
        if (root and p.opts.testing) {
            _ = try p.depend(member, &deps, tested.items, enabled.items, .dev, try a.dupe(m.Dep, deps.items[first..]));
        }
        const known = p.factsOf(member);
        var out: m.Package = .{
            .dir = member.dir,
            .name = member.name,
            .alias = if (eq(member.short, member.name) or !p.isShort(member)) null else member.short,
            .version = "0.0.0",
            .resolver = 3,
            .edition = package_edition,
            .limit = known.limit,
            .wanted_test_writes = known.test_writes,
            .targets = targets,
            .deps = deps.items,
            .features = features.items,
            .workspace = p.workspace,
        };
        const said = p.project.file;
        const Field = @import("toml.zig").Field;
        out.env = try @import("build_inputs.zig").environment(a, out, .{ .path = &.{}, .fields = try a.dupe(Field, &.{
            .{ .key = "description", .value = known.summary orelse "", .quoted = true },
            .{ .key = "license", .value = said.license, .quoted = true },
            .{ .key = "repository", .value = said.repository, .quoted = true },
            .{ .key = "authors", .array = said.authors },
        }) });
        return out;
    }

    /// Whether the short name of `member` means it, and not a crate from outside.
    fn isShort(p: *Provider, member: Member) bool {
        const found = p.visible.get(units.normalized(p.a, member.short) catch return false) orelse return false;
        return found == .member and eq(found.member.dir, member.dir);
    }

    /// The cycle "a -> b -> a", then where each names the next.
    fn places(p: *Provider, cycle: S) !S {
        var out: Io.Writer.Allocating = .init(p.a);
        const w = &out.writer;
        w.writeAll(cycle) catch return error.OutOfMemory;
        var names = mem.splitSequence(u8, cycle, " -> ");
        var from = names.first();
        while (names.next()) |to| : (from = to) {
            const at = p.named.get(try fmt.allocPrint(p.a, "{s} -> {s}", .{ from, to })) orelse continue;
            w.print("\n{s} uses {s} at {f}", .{ from, to, at }) catch return error.OutOfMemory;
        }
        return out.written();
    }

    pub fn git(p: *Provider, pin: Lock.GitPin, req: S) !S {
        const dir = try p.c.resolveGit(pin.url, pin.commit, pin.name, pin.version, req);
        const spec = try fmt.allocPrint(p.a, "{s}#{s}", .{ pin.source, pin.commit });
        try p.recordGitSpec(dir, spec);
        return dir;
    }

    pub fn local(p: *Provider, dir: S) !m.Package {
        const member = p.by_dir.get(dir) orelse return p.c.local(dir);
        if (p.built.get(dir)) |pkg| return pkg;
        const pkg = try p.package(member, false);
        try p.built.put(p.a, member.dir, pkg);
        return pkg;
    }

    pub fn prepare(_: *Provider, _: A, _: []const m.Dep, _: []const m.Request, _: []const m.Patch) !void {}

    pub fn records(p: *Provider, name: S) ![]const Record {
        return p.vendor.records(name);
    }

    pub fn registry(p: *Provider, name: S, r: Record) !m.Package {
        return p.vendor.registry(name, r);
    }

    fn answer(p: *Provider, roots: []const m.Package, lock: Lock) ![]m.Node {
        // `start` has turned on what the project's own packages have.
        var opts = p.opts;
        opts.features = &.{};
        opts.all_features = false;
        opts.default_features = true;
        return graph.resolve(p.a, p, .{ .roots = roots, .opts = opts, .clash = &p.c.clash, .lock = lock });
    }

    /// As `blaze.lock` in `root` says.
    fn answerFromDisk(p: *Provider, roots: []const m.Package, root: S) ![]m.Node {
        if (generated(p.project)) |dir| return p.answerAbout(roots, root, dir);
        const c = p.c;
        var lock = try project_lock.preferences(p.a, c.io, root);
        return p.answer(roots, lock) catch |err| {
            // As in the solver, a pin of another platform can be wrong for this one in any way.
            if (!lock.only or failure.mayPass(err)) return p.advise(err, root);
            const why = c.clash;
            lock.only = false;
            // It is stale if there is an answer without the pins, or if a crate that they lack is not here yet.
            if (p.answer(roots, lock)) |_| {} else |free| if (!failure.unfetched(free)) return p.advise(free, root);
            c.clash = try mem.join(p.a, "\n", &.{ why, try project_lock.stale(p.a, root) });
            return error.StaleProjectLock;
        };
    }

    /// For a project in `root` that the compiler wrote about the package in `dir`: from the pins of that one's project
    /// and the vendor/ beside them. If these give no answer for all that it names, without that vendor/, and the pins
    /// are only preferred. Without a `blaze.lock` there, its vendor/ is not for us: it can be of a Cargo workspace, and
    /// `blaze lock` in `root` does not look in it. Only a build of that project checks the digests of its lock.
    fn answerAbout(p: *Provider, roots: []const m.Package, root: S, dir: S) ![]m.Node {
        const home = try graph.workspaceDir(p.a, p.c, dir);
        var lock = try project_lock.preferences(p.a, p.c.io, home);
        if (!lock.only) return p.answer(roots, lock) catch |err| p.advise(err, root);
        const own = p.vendor;
        p.vendor = try .init(p.a, p.c, home);
        return p.answer(roots, lock) catch |err| {
            if (failure.mayPass(err)) return p.advise(err, home);
            lock.only = false;
            p.vendor = own;
            return p.answer(roots, lock) catch |free| p.advise(free, root);
        };
    }

    /// Adds to what `err` is about that `blaze lock` can help, if it can.
    fn advise(p: *Provider, err: anyerror, root: S) anyerror {
        if (!failure.conflict(err) and !failure.unfetched(err)) return err;
        const why = p.c.clash;
        const text = if (failure.unfetched(err))
            fmt.allocPrint(p.a, "{s}\nrun blaze lock {s}", .{ why, root })
        else
            fmt.allocPrint(p.a, "{s}\nblaze lock {s} looks for newer versions", .{ why, root });
        p.c.clash = text catch |full| return full;
        return err;
    }

    fn pinOf(p: *const Provider, pkg: m.Package) project_lock.Pin {
        const spec = p.github_dirs.get(pkg.dir) orelse
            (if (p.c.checkoutRoot(pkg.dir)) |root| p.checkout_specs.get(root) else null) orelse
            p.c.checkoutSpec(pkg.dir);
        return .{ .name = pkg.name, .version = spec orelse pkg.version, .dir = pkg.dir };
    }

    /// Whether a build may use this package, which is not from the registry. A lock has none of its own project, and
    /// what the compiler wrote names those from outside.
    pub fn allows(p: *const Provider, lock: *const Lock, pkg: m.Package) bool {
        if (!lock.only or p.by_dir.contains(pkg.dir) or generated(p.project) != null) return true;
        const wanted = p.pinOf(pkg);
        return lock.contains(wanted.name, wanted.version);
    }

    fn outside(p: *const Provider, nodes: []const m.Node) ![]const project_lock.Pin {
        var pins: ArrayList(project_lock.Pin) = .empty;
        for (nodes) |node| if (!p.by_dir.contains(node.pkg.dir)) try pins.append(p.a, p.pinOf(node.pkg));
        return pins.items;
    }
};

/// The project of `l` for one build with `opts`, after the checks that need no source.
fn open(a: A, c: *graph.Cache, l: Location, opts: m.Options) !Provider {
    c.project_root = l.root;
    c.options = opts;
    if (try exists(c.io, try path.join(a, &.{ l.root, "Cargo.toml" }))) {
        c.note = "note: project.bl takes precedence over Cargo.toml at the project root";
    }
    var provider: Provider = try .init(a, c, l.root);
    for (provider.project.file.uses) |use| {
        if (mem.startsWith(u8, use.version, "github:") or
            mem.startsWith(u8, use.version, "git+") or
            mem.startsWith(u8, use.version, "path:"))
        {
            continue;
        }
        _ = @import("semver.zig").Version.parse(use.version) catch {
            const newest = try provider.vendor.newest(use.name, use.version);
            c.clash = try fmt.allocPrint(a, "{s} needs an exact version, got {s}{s}{s}", .{
                use.name,                             use.version,
                if (newest != null) ", try " else "", newest orelse "",
            });
            return error.ExpectedExactVersion;
        };
    }
    if (eq(l.dir, l.root)) {
        const older = provider.project.file.older;
        for (older) |x| {
            if (provider.project.find(x.package) == null) {
                c.clash = try fmt.allocPrint(
                    a,
                    "older names {s}, and no package has that name: take it out of project.bl",
                    .{x.package},
                );
                return error.UnknownProjectPackage;
            }
        }
        if (older.len != 0) {
            c.note = try fmt.allocPrint(
                a,
                "{s}{s}note: {d} of {d} packages are not today's Blaze yet: `older` in project.bl.",
                .{ c.note, if (c.note.len == 0) "" else "\n", older.len, provider.project.members.len },
            );
        }
    }
    return provider;
}

pub fn plan(a: A, c: *graph.Cache, l: Location, opts: m.Options) ![]const units.Unit {
    const built = try resolve(a, c, l, opts, null);
    // What the package there pins, its own project checks.
    if (generated(built.project) == null) try project_lock.check(a, c.io, l.root, built.outside, &c.clash);
    return built.units;
}

/// The first package that a project which the compiler wrote names where it lies.
pub fn generated(p: Project) ?S {
    for (p.file.uses) |use| if (mem.cutPrefix(u8, use.version, "path:")) |dir| return dir;
    return null;
}

/// Replace the synthetic `default` container on project members (local or external) with their exact enabled features.
/// Must run before `build_reads.settle`, while `pkg.workspace` is set only on packages built by `Provider`.
pub fn settleFeatures(a: A, c: *const graph.Cache, primary: ?*const Provider, nodes: []m.Node) !void {
    const less = struct {
        fn less(_: void, lhs: S, rhs: S) bool {
            return mem.order(u8, lhs, rhs) == .lt;
        }
    }.less;
    for (nodes) |*node| {
        const ws = node.pkg.workspace orelse continue;
        const owner: *const Provider = blk: {
            if (primary) |p| if (eq(ws, p.workspace) and p.by_dir.contains(node.pkg.dir)) break :blk p;
            const limit = c.checkoutRoot(node.pkg.dir);
            var it = c.projects.valueIterator();
            while (it.next()) |p| {
                const same_limit = if (limit) |base|
                    p.*.limit != null and eq(p.*.limit.?, base)
                else
                    p.*.limit == null;
                if (same_limit and eq(ws, p.*.workspace) and p.*.by_dir.contains(node.pkg.dir)) break :blk p.*;
            }
            continue;
        };
        if (owner.on.get(node.pkg.dir)) |on| {
            const names = try a.dupe(S, on.keys());
            mem.sort(S, names, {}, less);
            node.features = names;
        } else node.features = &.{};
    }
}

/// One build. In the arena of the caller, except for what the caches keep.
pub const Resolved = struct {
    project: Project,
    units: []const units.Unit,
    /// The crates that are not of the project.
    outside: []const project_lock.Pin,
};

/// Which versions `lock` prefers or allows. Without it the lock beside the project says so.
pub fn resolve(a: A, c: *graph.Cache, l: Location, opts: m.Options, lock: ?Lock) !Resolved {
    var provider = try open(a, c, l, opts);
    const chosen = try l.selected(a, provider.project.members);
    try provider.start(chosen, opts);
    const roots = try a.alloc(m.Package, chosen.len);
    for (chosen, roots) |member, *root| root.* = try provider.package(member, true);
    const nodes = if (lock) |given|
        try provider.answer(roots, given)
    else
        try provider.answerFromDisk(roots, l.root);
    c.clash = "";
    try settleFeatures(a, c, &provider, nodes);
    if (opts.testing) try @import("test_writes.zig").settle(a, c.io, l.root, .project, nodes, &c.clash);
    // Semver precedence ignores build metadata. An explicit pin includes it.
    for (nodes) |node| {
        if (!provider.by_dir.contains(node.pkg.dir)) continue;
        for (node.edges) |edge| {
            const dep = node.pkg.deps[edge.dep];
            const got = nodes[edge.node].pkg.version;
            if (dep.path != null or eq(dep.req[1..], got)) continue;
            c.clash = try fmt.allocPrint(a, "{s} needs {s} {s}, not {s}", .{
                node.pkg.name,
                dep.package,
                dep.req,
                got,
            });
            return error.PathVersionMismatch;
        }
    }
    const planned = units.emitDiagnosed(a, nodes, opts, &c.clash) catch |err| {
        if (err == error.PackageCycle) c.clash = try provider.places(c.clash);
        return err;
    };
    return .{ .project = provider.project, .units = planned, .outside = try provider.outside(nodes) };
}

test "rust.package project reaches two of three members and prints a cycle" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var cache: graph.Cache = .{ .a = a, .io = io, .until = null, .src_dir = "", .index_dir = root };
    for ([_]S{ "app", "modules/math-core/src", "unused" }) |dir| try tmp.dir.createDirPath(io, dir);
    try tmp.dir.writeFile(io, .{ .sub_path = "project.bl", .data =
        \\uses: (absent: "1.0.0"), packages: ("math-core": (features: ["wide"]))
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "unreadable as a Cargo manifest" });
    try tmp.dir.writeFile(io, .{
        .sub_path = "modules/math-core/package.bl",
        .data = "features: (wide: [\"deep\"], deep: [])",
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "app/main.bl", .data = "use math_core::add; fn main() { add(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "modules/math-core/src/lib.bl", .data = "pub fn add() {}" });
    try tmp.dir.writeFile(io, .{ .sub_path = "unused/lib.bl", .data = "use absent::broken;" });
    const app = try path.join(a, &.{ root, "app" });
    const result = try graph.plan(a, &cache, app, .own);
    try t.expectEqual(2, result.len);
    try t.expect(cache.note.len != 0);
    // A command at the root is about every package, so what no program reaches is checked too.
    try t.expectEqual(3, (try graph.chosenDirs(a, &cache, root)).len);
    try t.expectEqualStrings("math_core", result[0].crate_name);
    try t.expectEqual(m.Edition.blaze2027, result[0].edition);
    try t.expectEqual(0, result[1].dependencies[0].unit);
    try t.expectEqualStrings("app", result[1].crate_name);
    for (result[0].features) |feature| {
        if (eq(feature, "wide")) break;
    } else return error.MissingFeature;
    try tmp.dir.writeFile(io, .{ .sub_path = "modules/math-core/src/lib.bl", .data = "pub fn add() { app::run(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "app/lib.bl", .data = "pub fn run() {}" });
    try t.expectError(error.PackageCycle, graph.plan(a, &cache, app, .own));
    try t.expect(mem.startsWith(u8, cache.clash, "app -> math-core -> app\napp uses math-core at "));
    try t.expect(mem.find(u8, cache.clash, "/app/main.bl:1\n") != null);
    try t.expect(mem.endsWith(u8, cache.clash, "/modules/math-core/src/lib.bl:1"));
}

test "rust.package project reads folders of Rust packages with names, features, tests, scripts and macros" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var cache: graph.Cache = .{ .a = a, .io = io, .until = null, .src_dir = "", .index_dir = root };
    for ([_][2]S{
        .{
            "project.bl",
            "name: \"top\", license: \"MIT\", packages: (json: (features: [\"fast\"])), older: (\"2026.11\": [\"json\"])",
        },
        .{
            "packages/json/package.bl",
            "features: (fast: [\"core/wide\"], slow: [], \"for-tests\": []), test: [\"for-tests\"]",
        },
        .{
            "packages/json/src/lib.bl",
            "#[cfg(feature = \"slow\")] use slow::x; pub use top_core::y; #[cfg(test)] mod tests { use bench::z; }",
        },
        .{ "packages/core/package.bl", "features: (wide: [])" },
        .{ "packages/core/src/lib.bl", "pub fn y() { core::mem::drop(1); }" },
        .{ "packages/slow/src/lib.rs", "" },
        .{ "packages/bench/src/lib.bl", "use json::y; use derive::Row;" },
        .{
            "packages/derive/src/lib.rs",
            "#[proc_macro_derive(Row)] pub fn row(x: proc_macro::TokenStream) -> proc_macro::TokenStream { x }",
        },
        .{ "packages/derive/build.rs", "fn main() { slow::run(); }" },
        .{ "packages/run/src/main.rs", "fn main() { run::go(); top_json::y(); }" },
        .{ "packages/run/src/lib.rs", "pub fn go() {}" },
        .{ "packages/run/src/bin/other.rs", "fn main() {}" },
        .{ "packages/run/tests/cli.rs", "use bench::z;" },
    }) |x| {
        try tmp.dir.createDirPath(io, path.dirname(x[0]) orelse ".");
        try tmp.dir.writeFile(io, .{ .sub_path = x[0], .data = x[1] });
    }
    const Want = struct {
        crate: S,
        kind: @FieldType(m.Target, "kind"),
        edition: m.Edition,
        features: []const S = &.{},
        uses: []const S = &.{},
        harness: bool = false,
    };
    const check = struct {
        fn check(units_: []const units.Unit, want: []const Want) !void {
            errdefer for (units_) |u|
                std.debug.print("{s} {s} harness={} {any}\n", .{
                    u.crate_name,
                    @tagName(u.target.kind),
                    u.harness,
                    u.edition,
                });
            try t.expectEqual(want.len, units_.len);
            for (want) |w| {
                const u = for (units_) |u| {
                    if (eq(u.crate_name, w.crate) and u.target.kind == w.kind and u.harness == w.harness) break u;
                } else {
                    std.debug.print("no {s} {s}\n", .{ w.crate, @tagName(w.kind) });
                    return error.TestUnexpectedResult;
                };
                try t.expectEqual(w.edition, u.edition);
                for (w.features) |feature| {
                    for (u.features) |x| {
                        if (eq(x, feature)) break;
                    } else return error.MissingFeature;
                }
                if (w.features.len == 0) try t.expectEqual(0, u.features.len);
                try t.expectEqual(w.uses.len, u.dependencies.len);
                for (w.uses) |name| {
                    for (u.dependencies) |x| {
                        if (eq(x.extern_name, name)) break;
                    } else return error.MissingDependency;
                }
            }
        }
    }.check;
    const run = try path.join(a, &.{ root, "packages", "run" });
    try check(try graph.plan(a, &cache, run, .own), &.{
        .{ .crate = "top_core", .kind = .lib, .edition = .blaze2027, .features = &.{"wide"} },
        .{ .crate = "top_json", .kind = .lib, .edition = .blaze, .features = &.{"fast"}, .uses = &.{"top_core"} },
        .{ .crate = "top_run", .kind = .lib, .edition = .rust2024, .uses = &.{"top_json"} },
        .{ .crate = "run", .kind = .bin, .edition = .rust2024, .uses = &.{ "run", "top_run", "top_json" } },
        .{ .crate = "other", .kind = .bin, .edition = .rust2024, .uses = &.{ "run", "top_run", "top_json" } },
    });
    var opts: m.Options = .own;
    opts.testing = true;
    const json = try path.join(a, &.{ root, "packages", "json" });
    // The tests use a package that uses this one.
    try check(try graph.plan(a, &cache, json, opts), &.{
        .{ .crate = "top_slow", .kind = .lib, .edition = .rust2024 },
        .{ .crate = "build_script_build", .kind = .build, .edition = .rust2024, .uses = &.{"slow"} },
        .{ .crate = "top_derive", .kind = .proc_macro, .edition = .rust2024 },
        .{ .crate = "top_core", .kind = .lib, .edition = .blaze2027, .features = &.{"wide"} },
        .{
            .crate = "top_json",
            .kind = .lib,
            .edition = .blaze,
            .features = &.{ "fast", "for-tests" },
            .uses = &.{"top_core"},
        },
        .{ .crate = "top_bench", .kind = .lib, .edition = .blaze2027, .uses = &.{ "json", "derive" } },
        .{
            .crate = "top_json",
            .kind = .lib,
            .edition = .blaze,
            .features = &.{"fast"},
            .uses = &.{ "top_core", "bench" },
            .harness = true,
        },
    });
    opts.testing = false;
    opts.features = &.{"absent"};
    try t.expectError(error.UnknownFeature, graph.plan(a, &cache, json, opts));
    try t.expectEqualStrings("top-json has no feature absent in its package.bl", cache.clash);
}

test "rust.package project locks a vendored Cargo crate only on request" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var cache: graph.Cache = .{ .a = a, .io = io, .until = null, .src_dir = "", .index_dir = root };
    try tmp.dir.createDirPath(io, "vendor/rusty/src");
    try tmp.dir.writeFile(io, .{
        .sub_path = "vendor/rusty/Cargo.toml",
        .data = "[package]\nname='rusty'\nversion='1.2.3'\nedition='2021'\n[features]\ndefault=['slow']\nslow=[]\nfast=[]\n",
    });
    const lib = "vendor/rusty/src/lib.rs";
    try tmp.dir.writeFile(io, .{ .sub_path = lib, .data = "pub fn run() {}" });
    try tmp.dir.writeFile(io, .{ .sub_path = "main.bl", .data = "fn main() { rusty::run(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "project.bl", .data =
        \\uses: (rusty: "^1")
    });
    try t.expectError(error.ExpectedExactVersion, graph.plan(a, &cache, root, .own));
    try t.expect(mem.find(u8, cache.clash, "1.2.3") != null);
    try tmp.dir.writeFile(io, .{ .sub_path = "project.bl", .data =
        \\uses: (rusty: (version: "1.2.3", features: ["fast"], default_features: false))
    });
    try t.expectError(error.MissingProjectLock, graph.plan(a, &cache, root, .own));
    try graph.updateLock(a, &cache, root);
    const result = try graph.plan(a, &cache, root, .own);
    try t.expectEqual(2, result.len);
    try t.expectEqual(m.Edition.rust2021, result[0].edition);
    try t.expectEqual(1, result[0].features.len);
    try t.expectEqualStrings("fast", result[0].features[0]);
    try tmp.dir.writeFile(io, .{
        .sub_path = "main.bl",
        .data = "#[cfg(test)] mod tests { use rusty::run; } fn main() {}",
    });
    try graph.updateLock(a, &cache, root);
    try t.expectEqual(1, (try graph.plan(a, &cache, root, .own)).len);
    var tests: m.Options = .own;
    tests.testing = true;
    try t.expectEqual(2, (try graph.plan(a, &cache, root, tests)).len);
    try tmp.dir.writeFile(io, .{ .sub_path = lib, .data = "pub fn run() { }" });
    // A build checks what it uses itself.
    try t.expectEqual(1, (try graph.plan(a, &cache, root, .own)).len);
    try t.expectError(error.StaleProjectLock, graph.plan(a, &cache, root, tests));
    const cargo = try graph.plan(a, &cache, try path.join(a, &.{ root, "vendor/rusty" }), .own);
    try t.expectEqualStrings("rusty", cargo[0].crate_name);
    try t.expect(cache.project_root == null);
}

test "rust.package only a project's own packages may name its files, and none that was fetched" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    const commit: S = &@as([40]u8, @splat('a'));
    for ([_][2]S{
        .{ "vendor/rusty-1.2.3", "1.2.3" },
        .{
            try mem.concat(a, u8, &.{ "vendor/rusty-", commit }),
            try mem.concat(a, u8, &.{ "github:owner/rusty@", commit }),
        },
    }) |from| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        const root = try tmp.dir.realPathFileAlloc(io, ".", a);
        var cache: graph.Cache = .{ .a = a, .io = io, .until = null, .src_dir = "", .index_dir = root };
        try tmp.dir.createDirPath(io, try path.join(a, &.{ from[0], "src" }));
        for ([_][2]S{
            .{
                try path.join(a, &.{ from[0], "Cargo.toml" }),
                "[package]\nname='rusty'\nversion='1.2.3'\nedition='2021'\n",
            },
            .{ try path.join(a, &.{ from[0], "src/lib.rs" }), "pub fn run() {}" },
            .{ "main.bl", "fn main() { rusty::run(); }" },
            .{ "project.bl", try mem.concat(a, u8, &.{ "uses: (rusty: \"", from[1], "\")" }) },
        }) |f| try tmp.dir.writeFile(io, .{ .sub_path = f[0], .data = f[1] });
        errdefer std.debug.print("{s}: {s}\n", .{ from[1], cache.clash });
        try graph.updateLock(a, &cache, root);
        const planned = try graph.plan(a, &cache, root, .own);
        try t.expectEqual(2, planned.len);
        try t.expectEqualStrings("rusty", planned[0].package.name);
        try t.expectEqual(null, planned[0].package.workspace);
        try t.expectEqualStrings(root, planned[1].package.workspace.?);
    }
}

test "rust.package project honors default_features, named features and all_features" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    const root = try tmp.dir.realPathFileAlloc(io, ".", a);
    var cache: graph.Cache = .{ .a = a, .io = io, .until = null, .src_dir = "", .index_dir = root };
    for ([_][2]S{
        .{ "project.bl", "name: \"featproj\", uses: (ext: \"1.0.0\")" },
        .{ "vendor/ext/Cargo.toml", "[package]\nname='ext'\nversion='1.0.0'\nedition='2021'\n" },
        .{ "vendor/ext/src/lib.rs", "pub fn ping() {}" },
        .{ "packages/app/package.bl", "features: (base: [], alt: [\"dep/extra\"]), default: [\"base\"]" },
        .{
            "packages/app/src/main.bl",
            "#[cfg(feature = \"alt\")] use ext::ping; fn main() { dep::go(); #[cfg(feature = \"alt\")] ping(); }",
        },
        .{ "packages/dep/package.bl", "features: (kept: [], extra: []), default: [\"kept\"]" },
        .{ "packages/dep/src/lib.bl", "pub fn go() {}" },
    }) |f| {
        try tmp.dir.createDirPath(io, path.dirname(f[0]) orelse ".");
        try tmp.dir.writeFile(io, .{ .sub_path = f[0], .data = f[1] });
    }
    try graph.updateLock(a, &cache, root);
    const app = try path.join(a, &.{ root, "packages", "app" });
    const findUnit = struct {
        fn findUnit(list: []const units.Unit, name: S) !units.Unit {
            for (list) |u| if (eq(u.package.name, name)) return u;
            return error.MissingUnit;
        }
    }.findUnit;
    // Default activates exact sets (no synthetic `default`) and validates against the lock.
    {
        const planned = try graph.plan(a, &cache, app, .own);
        try t.expectEqual(2, planned.len);
        try t.expectEqualDeep(@as([]const S, &.{"kept"}), (try findUnit(planned, "featproj-dep")).features);
        try t.expectEqualDeep(@as([]const S, &.{"base"}), (try findUnit(planned, "featproj-app")).features);
    }
    // Disabling default features skips app's default, keeps dep's default, forwards `dep/extra`, and uses locked `ext`.
    {
        var opts: m.Options = .own;
        opts.default_features = false;
        opts.features = &.{"alt"};
        const planned = try graph.plan(a, &cache, app, opts);
        try t.expectEqual(3, planned.len);
        try t.expectEqualDeep(@as([]const S, &.{ "extra", "kept" }), (try findUnit(planned, "featproj-dep")).features);
        try t.expectEqualDeep(@as([]const S, &.{}), (try findUnit(planned, "ext")).features);
        try t.expectEqualDeep(@as([]const S, &.{"alt"}), (try findUnit(planned, "featproj-app")).features);
    }
    // At the project root, `--no-default-features` validates as a subset of blaze.lock without false staleness.
    {
        var opts: m.Options = .own;
        opts.default_features = false;
        const planned = try graph.plan(a, &cache, root, opts);
        try t.expectEqualDeep(@as([]const S, &.{}), (try findUnit(planned, "featproj-app")).features);
    }
    // All features enables every declared feature even when default_features is false (still no synthetic `default`).
    {
        var opts: m.Options = .own;
        opts.default_features = false;
        opts.all_features = true;
        const planned = try graph.plan(a, &cache, app, opts);
        try t.expectEqual(3, planned.len);
        try t.expectEqualDeep(@as([]const S, &.{ "extra", "kept" }), (try findUnit(planned, "featproj-dep")).features);
        try t.expectEqualDeep(@as([]const S, &.{}), (try findUnit(planned, "ext")).features);
        try t.expectEqualDeep(@as([]const S, &.{ "alt", "base" }), (try findUnit(planned, "featproj-app")).features);
    }
}
