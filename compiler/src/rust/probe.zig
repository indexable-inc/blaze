//! Status-only compiler requests. The broker supplies a restricted reader for
//! stdin and declared sources. No path or tool from argv is ever opened here.
const std = @import("std");
const ids = @import("ids.zig");
const names = @import("names/crate.zig");
const defs = @import("names/defs.zig");
const Session = @import("session.zig").Session;
const ty = @import("types/ty.zig");
const body = @import("body/mod.zig");
const flow = @import("flow/mod.zig");
const check = @import("check.zig");
const data = @import("items/data.zig");
const tree = @import("syntax/tree.zig");
const Map = @import("map.zig").Map;
const system_libraries = @import("../fast/system_libraries.zig");
const S = []const u8;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const ascii = std.ascii;
const fmt = std.fmt;
const heap = std.heap;
const debug = std.debug;
const release = @import("names/cfg.zig").release ++ "-nightly";
const commit = "5f4effd579500175af844241eb179e756190f1e7";
const date = "2026-11-13";
const version = "rustc " ++ release ++ " (" ++ commit[0..9] ++ " " ++ date ++ ")\n";

pub const Context = struct {
    host: S,
    sysroot: ?S = null,
    target: S,
    out_dir: S,
    read: @import("names/modules.zig").Read,
    libraries: []const *const names.Crate = &.{},
    /// What the driver already knows of `libraries`.
    base: ?*@import("session.zig").Database = null,
    cfg: @import("names/cfg.zig").Set = .{},
    elsewhere: ?Elsewhere = null,

    /// Says whether the library's source has a feature of this name for any target.
    pub const Elsewhere = struct {
        context: *const anyopaque,
        declares: *const fn (*const anyopaque, A, S) anyerror!bool,
    };
};

/// A rejected probe is a Rust error. A gap is Rust that this front end cannot
/// judge, and names the item and place: it must never reach the caller's
/// feature-detection branch. Infrastructure failures are errors.
pub const Result = @import("host/mod.zig").probes.Answer;

/// Collects every fault before answering, since one gap anywhere makes the
/// real errors beside it doubtful.
const Verdict = struct {
    a: A,
    crates: []const *const names.Crate,
    root: ids.Crate,
    gated: Map(defs.Place, void) = .empty,
    /// A closure query can report its owner's lowering failure again.
    explained: Map(ids.Def, ids.Symbol) = .empty,
    gap: ?S = null,
    rejected: ?S = null,

    /// `real`: the reason is an error that rustc reports too.
    fn note(v: *Verdict, real: bool, reason: S, d: ids.Def, at: ?defs.Place, token: ?u32) !void {
        const slot = if (real and d.crate == @backingInt(v.root)) &v.rejected else &v.gap;
        if (slot.* != null) return;
        const crate = v.crates[d.crate];
        const row = crate.row(d);
        const site = place(crate, at orelse row.place, if (at == null) null else token);
        slot.* = try fmt.allocPrint(v.a, "{s} in {t} {s}::{s} at {s}:{d}: {s}", .{
            reason,             row.kind,
            crate.options.name, crate.options.symbols.get(row.name),
            site.file,          site.line,
            site.text,
        });
    }

    fn itemFaults(v: *Verdict, faults: anytype) !void {
        for (faults) |f| {
            if (v.explained.get(f.def) == f.reason) continue;
            const reason = v.crates[f.def.crate].options.symbols.get(f.reason);
            try v.note(f.state == .wrong or coded(reason), reason, f.def, null, null);
        }
    }

    fn result(v: *const Verdict, a: A) !Result {
        if (v.gap) |text| return .{ .gap = try a.dupe(u8, text) };
        if (v.rejected) |text| return .{ .rejected = try a.dupe(u8, text) };
        return .{ .stdout = "" };
    }
};

/// Item queries name a real error by rustc's code and anything else in words.
fn coded(reason: S) bool {
    if (reason.len != 5 or reason[0] != 'E') return false;
    for (reason[1..]) |c| if (!ascii.isDigit(c)) return false;
    return true;
}

/// The written line behind a place, outside every macro expansion.
fn place(c: *const names.Crate, start: defs.Place, first: ?u32) struct { file: S, line: usize, text: S } {
    var p = start;
    var token = first;
    while (c.sources()[@backingInt(p.buffer)].from == .call) {
        p = c.sources()[@backingInt(p.buffer)].from.call;
        token = null;
    }
    const src = &c.sources()[@backingInt(p.buffer)];
    const bytes = c.texts.get(p.buffer).?.bytes.?;
    const starts = src.tokens.starts orelse return .{ .file = src.from.file, .line = 0, .text = "" };
    const index = token orelse if (p.node == .none) 0 else @backingInt(src.tree.token(p.node));
    if (index >= starts.len() or starts.at(index) > bytes.len) return .{ .file = src.from.file, .line = 0, .text = "" };
    const at = starts.at(index);
    const begin = if (std.mem.findScalarLast(u8, bytes[0..at], '\n')) |j| j + 1 else 0;
    const end = std.mem.findScalarPos(u8, bytes, at, '\n') orelse bytes.len;
    return .{
        .file = src.from.file,
        .line = 1 + std.mem.countScalar(u8, bytes[0..at], '\n'),
        .text = std.mem.trim(u8, bytes[begin..@min(end, begin + 180)], " \t\r"),
    };
}

fn eql(a: S, b: S) bool {
    return std.mem.eql(u8, a, b);
}

const Options = struct {
    name: S = "probe",
    edition: ids.Edition = .rust2015,
    library: bool = false,
    input: ?S = null,
    /// Something that is written has machine code, so rustc assembles the text of each `asm!` that it reaches.
    assembles: bool = true,
    flags: ArrayList(S) = .empty,
    /// The rows of the libraries that a program is linked with.
    linked: ArrayList(*const system_libraries.Library) = .empty,
    /// One that this target does not have.
    absent: ?S = null,
    lints: @import("package/model.zig").Lints = .unsaid,
};

fn allowedOutput(base: S, path: S) bool {
    if (base.len == 0 or !std.mem.startsWith(u8, path, base)) return false;
    if (path.len == base.len) return true;
    if (!std.fs.path.isSep(path[base.len])) return false;
    var parts = std.mem.splitAny(u8, path[base.len + 1 ..], "/\\");
    while (parts.next()) |part| {
        if (part.len == 0 or eql(part, ".") or eql(part, "..") or std.mem.findAny(u8, part, ":\x00") != null) {
            return false;
        }
    }
    return true;
}

fn parse(a: A, args: []const S, ctx: Context) !Options {
    var opts: Options = .{};
    const Key = enum { @"crate-type", @"crate-name", edition, target, @"out-dir", emit, cfg, @"cap-lints" };
    var seen: std.EnumSet(Key) = .empty;
    var named = false;
    var i: usize = 0;
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (eql(arg, "-") or (arg.len != 0 and arg[0] != '-')) {
            if (opts.input != null) return error.MultipleProbeInputs;
            if (std.mem.findScalar(u8, arg, 0) != null or arg[0] == '@') return error.UnsupportedProbeArgument;
            opts.input = arg;
            continue;
        }
        if (eql(arg, "-o")) {
            if (named) return error.RepeatedProbeOption;
            named = true;
            i += 1;
            if (i == args.len) return error.MissingProbeOptionValue;
            // Nothing is written, to standard output neither: the caller reads only the status.
            if (!eql(args[i], "-") and
                !eql(args[i], if (@import("builtin").os.tag == .windows) "NUL" else "/dev/null") and
                !allowedOutput(ctx.out_dir, args[i]))
            {
                return error.UndeclaredProbeOutput;
            }
            continue;
        }
        if (std.mem.startsWith(u8, arg, "-l")) {
            if (arg.len == 2) i += 1;
            if (i == args.len) return error.MissingProbeOptionValue;
            const value = if (arg.len == 2) args[i] else arg[2..];
            const l = system_libraries.linked(std.mem.cutPrefix(u8, value, "dylib=") orelse value) orelse
                return error.UnansweredProbeLibrary;
            // The rows are of Linux, and no confined script sees what somebody installed on another system.
            if (std.mem.endsWith(u8, ctx.target, "-linux-gnu")) try opts.linked.append(a, l) else opts.absent = l.link;
            continue;
        }
        if (!std.mem.startsWith(u8, arg, "--")) return error.UnsupportedProbeArgument;
        const end = std.mem.findScalar(u8, arg, '=') orelse arg.len;
        const key = std.meta.stringToEnum(Key, arg[2..end]) orelse return error.UnsupportedProbeArgument;
        if (key != .cfg and seen.contains(key)) return error.RepeatedProbeOption;
        seen.insert(key);
        const value = if (end < arg.len) arg[end + 1 ..] else blk: {
            i += 1;
            if (i == args.len) return error.MissingProbeOptionValue;
            break :blk args[i];
        };
        switch (key) {
            .@"crate-type" => {
                if (eql(value, "bin")) continue;
                if (!eql(value, "lib") and !eql(value, "rlib")) return error.UnsupportedProbeCrateType;
                opts.library = true;
            },
            .@"crate-name" => {
                if (value.len == 0) return error.InvalidProbeName;
                for (value) |c| if (!ascii.isAlphanumeric(c) and c != '_') return error.InvalidProbeName;
                opts.name = value;
            },
            .edition => {
                const ed = ids.Edition.fromString(value);
                if (ed.isBlaze() or !eql(ed.name(), value)) return error.InvalidProbeEdition;
                opts.edition = ed;
            },
            .target => {
                if (!eql(value, ctx.target)) return error.UndeclaredProbeTarget;
            },
            .@"out-dir" => {
                if (!allowedOutput(ctx.out_dir, value)) return error.UndeclaredProbeOutput;
            },
            .emit => {
                if (!eql(value, "llvm-ir") and
                    !eql(value, "obj") and
                    !eql(value, "metadata") and
                    !eql(value, "dep-info,metadata"))
                {
                    return error.UnsupportedProbeEmission;
                }
                opts.assembles = eql(value, "obj");
            },
            .@"cap-lints" => {
                if (!eql(value, "allow")) return error.UnsupportedProbeLintLevel;
                opts.lints = .capped;
            },
            .cfg => {
                if (value.len == 0 or ascii.isDigit(value[0]) or eql(value, "_")) return error.UnsupportedProbeCfg;
                for (value) |c| if (!ascii.isAlphanumeric(c) and c != '_') return error.UnsupportedProbeCfg;
                try opts.flags.append(a, value);
            },
        }
    }
    if (opts.input == null) return error.MissingProbeInput;
    return opts;
}

/// Recorded from the pinned compiler. The list depends only on the
/// architecture, and `dev host` compares both files with that compiler.
fn targetFeatures(triple: S) !S {
    const arch = triple[0 .. std.mem.findScalar(u8, triple, '-') orelse return error.UnsupportedProbeTarget];
    if (eql(arch, "aarch64")) return @embedFile("host/target_features/aarch64.txt");
    if (eql(arch, "x86_64") or eql(arch, "i686")) return @embedFile("host/target_features/x86.txt");
    return error.UnsupportedProbeTarget;
}

/// Every other request is answered without source or libraries.
pub fn compiles(args: []const S) bool {
    for (args) |arg| {
        if (eql(arg, "--version") or
            eql(arg, "-V") or
            eql(arg, "-vV") or
            eql(arg, "-Vv") or
            std.mem.startsWith(u8, arg, "--print"))
        {
            return false;
        }
    }
    return true;
}

pub fn run(a: A, args: []const S, context: Context) !Result {
    if ((args.len == 1 and eql(args[0], "--print=sysroot")) or
        (args.len == 2 and eql(args[0], "--print") and eql(args[1], "sysroot")))
    {
        const root = context.sysroot orelse return error.UndeclaredProbeSysroot;
        if (!std.fs.path.isAbsolute(root) or std.mem.findAny(u8, root, "\x00\r\n") != null) {
            return error.InvalidProbeSysroot;
        }
        return .{ .stdout = try std.mem.concat(a, u8, &.{ root, "\n" }) };
    }
    if (args.len == 4 and eql(args[0], "--print") and eql(args[1], "target-features") and eql(args[2], "--target"))
        return .{ .stdout = try a.dupe(u8, try targetFeatures(args[3])) };
    // The oldest macOS that rustc makes programs for when nothing asks for another.
    if (args.len == 3 and eql(args[0], "--print=deployment-target") and eql(args[1], "--target")) {
        if (!eql(args[2], "aarch64-apple-darwin")) return error.UnsupportedProbeTarget;
        return .{ .stdout = try a.dupe(u8, "MACOSX_DEPLOYMENT_TARGET=11.0\n") };
    }
    var show_version = false;
    var verbose = false;
    for (args) |arg| {
        if (eql(arg, "--version") or eql(arg, "-V")) show_version = true;
        if (eql(arg, "--verbose") or eql(arg, "-v")) verbose = true;
        if (eql(arg, "-vV") or eql(arg, "-Vv")) {
            show_version = true;
            verbose = true;
        }
    }
    if (show_version) {
        for (args) |arg| {
            if (!eql(arg, "--version") and
                !eql(arg, "-V") and
                !eql(arg, "-v") and
                !eql(arg, "--verbose") and
                !eql(arg, "-vV") and
                !eql(arg, "-Vv"))
            {
                return error.UnsupportedProbeArgument;
            }
        }
        if (!verbose) return .{ .stdout = version };
        if (context.host.len == 0) return error.MissingProbeHost;
        return .{ .stdout = try fmt.allocPrint(
            a,
            version ++
                "binary: rustc\ncommit-hash: " ++
                commit ++
                "\ncommit-date: " ++
                date ++
                "\nhost: {s}\nrelease: " ++
                release ++
                "\nLLVM version: 23.1.5\n",
            .{context.host},
        ) };
    }
    var arena = heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const mem = arena.allocator();
    const opts = try parse(mem, args, context);
    var cfg = context.cfg;
    if (opts.flags.items.len != 0) cfg.flags = try std.mem.concat(mem, S, &.{ cfg.flags, opts.flags.items });
    var session = try Session.init(mem, context.libraries);
    session.base = context.base;
    const id = std.math.cast(u32, context.libraries.len) orelse return error.TooManyProbeLibraries;
    const root = try session.addProbe(.{
        .symbols = session.symbols,
        .id = @fromBackingInt(id),
        .name = opts.name,
        .file = opts.input.?,
        .read = context.read,
        .edition = opts.edition,
        .lints = opts.lints,
        .program = !opts.library,
        .libraries = context.libraries,
        .cfg = cfg,
    });
    var verdict: Verdict = .{ .a = mem, .crates = session.crates.items, .root = root.options.id };
    const top = try ids.Def.init(root.options.id, 0);
    for (root.faults()) |fault| {
        try verdict.note(
            fault.code != .gap,
            if (fault.code == .feature_gate)
                try fmt.allocPrint(mem, "E0658 {s}", .{fault.text})
            else
                try fmt.allocPrint(mem, "{t} {s}", .{ fault.code, fault.text }),
            top,
            fault.place,
            @backingInt(fault.token),
        );
    }
    if (root.faults().len != 0) return verdict.result(a);
    var db = try session.queries(1);
    var q = db.worker(mem, 0);
    q.current = root.options.id;
    q.query_scratch = a;
    defer body.stored.release(&q);
    try q.buildIndex();
    // Feature detection asks exactly this. A name that the library neither
    // declares nor enables may be a language feature or an error (E0635).
    var unknown: data.FeatureSet = .empty;
    try data.enabledFeatures(&q, mem, top, &unknown);
    if (unknown.count() != 0) {
        for (context.libraries) |lib| {
            var used: data.FeatureSet = .empty;
            try data.enabledFeatures(&q, mem, try .init(lib.options.id, 0), &used);
            for (used.keys()) |name| _ = unknown.swapRemove(name);
            for (0..lib.rows.len) |i| data.declaredFeatures(&q, try .init(lib.options.id, @intCast(i)), &unknown);
        }
    }
    for (unknown.keys()) |name| {
        // A library feature that this target's library leaves out. Any other name can be a language feature.
        const real = if (context.elsewhere) |e| try e.declares(e.context, mem, name) else false;
        try verdict.note(
            real,
            try fmt.allocPrint(mem, "{s}unknown feature {s}", .{ if (real) "E0635 " else "", name }),
            top,
            null,
            null,
        );
    }
    var named: ArrayList(stability.Use) = .empty;
    try stability.uses(mem, root, &named);
    for (named.items) |use| {
        try verdict.note(
            true,
            try fmt.allocPrint(mem, "E0658 {s}", .{session.symbols.get(use.feature)}),
            top,
            use.place,
            null,
        );
    }
    var written: ArrayList(gates.Use) = .empty;
    try gates.uses(mem, root, &written);
    for (written.items) |use| {
        if (use.kind == .feature) try verdict.gated.put(mem, use.place, {});
        const word = switch (use.kind) {
            .feature => "E0658",
            .refused => "invalid_attribute",
            .unjudged => "unjudged",
        };
        const text = try fmt.allocPrint(mem, "{s} {s}", .{ word, use.what });
        try verdict.note(use.kind != .unjudged, text, top, use.place, null);
    }
    const local = try a.create(ty.Types.Local);
    defer a.destroy(local);
    try local.init(a);
    defer local.deinit();
    const types: ty.Types = .{ .global = db.types.global, .local = local };
    const cache = try a.create(flow.Cache);
    defer a.destroy(cache);
    cache.* = .{};
    for (root.rows.items(.kind), 0..) |kind, i| {
        const d = try ids.Def.init(root.options.id, @intCast(i));
        const faulted = q.faults.items.len;
        judge(
            mem,
            types,
            &q,
            cache,
            root,
            d,
            kind,
            opts.edition,
            if (opts.assembles) context.target else null,
            &verdict,
        ) catch |err| switch (err) {
            error.OutOfMemory => return err,
            // The query recorded why. Every other error names a construct.
            error.Reported => {},
            error.InvalidLiteral => try verdict.note(true, "integer literal is too large", d, null, null),
            else => if (q.faults.items.len == faulted) try verdict.note(false, @errorName(err), d, null, null),
        };
    }
    // rustc links a library only with the program that uses it.
    if (!opts.library) {
        if (opts.absent) |name| {
            try verdict.note(true, try fmt.allocPrint(mem, "no library {s} for this target", .{name}), top, null, null);
        }
        if (opts.linked.items.len != 0) {
            for (root.rows.items(.kind), 0..) |kind, i| {
                const d = try ids.Def.init(root.options.id, @intCast(i));
                if (kind != .fn_ and kind != .static or q.kind(q.parent(d) orelse continue) != .foreign_mod) continue;
                const raw = q.text(q.fact(d, .shell).metadata.items[d.index].link_name orelse q.name(d));
                const name = std.mem.cutPrefix(u8, raw, "\x01") orelse raw;
                const known = for (opts.linked.items) |l| {
                    if (l.has(name)) |is| break is;
                } else null;
                if (known != true) {
                    try verdict.note(
                        known != null,
                        try fmt.allocPrint(mem, "{s} {s}", .{
                            if (known == null) "GapProbeLibrary: nothing says where to find" else "no library has",
                            name,
                        }),
                        d,
                        null,
                        null,
                    );
                }
            }
        }
    }
    @import("items/entry.zig").check(&q, top) catch |err| if (err != error.Reported) return err;
    try verdict.itemFaults(q.faults.items);
    return verdict.result(a);
}

const gates = @import("names/gates.zig");
const stability = @import("names/stability.zig");

fn unstable(
    verdict: *Verdict,
    root: *const names.Crate,
    d: ids.Def,
    at: defs.Place,
    token: tree.Token,
    feature: ids.Symbol,
) !void {
    if (stability.allowed(root, at, token, feature)) return;
    try verdict.note(
        true,
        try fmt.allocPrint(verdict.a, "E0658 {s}", .{root.symbols.get(feature)}),
        d,
        at,
        @backingInt(token),
    );
}

/// Giving a trait's unstable item a value uses that item. A trait without the item is an error.
fn implements(q: anytype, root: *const names.Crate, d: ids.Def, verdict: *Verdict) !void {
    const kind = q.kind(d);
    if (kind != .assoc_fn and kind != .assoc_const and kind != .assoc_type) return;
    const parent = q.parent(d) orelse return;
    if (q.kind(parent) != .impl) return;
    const tr = (try q.impl(parent)).trait orelse return;
    for ((try q.trait(tr.def)).items) |item| {
        if (q.name(item) != q.name(d) or q.kind(item) != kind) continue;
        const at = root.column(d, .place);
        if (root.needs(item)) |feature| try unstable(verdict, root, d, at, root.ast(at.buffer).token(at.node), feature);
        return;
    }
    const code = switch (kind) {
        .assoc_fn => "E0407",
        .assoc_type => "E0437",
        .assoc_const => "E0438",
        else => unreachable,
    };
    try verdict.note(true, code, d, null, null);
}

/// The uses that only types reveal. `stability.uses` has those a path names.
fn features(
    mem: A,
    types: ty.Types,
    q: anytype,
    root: *const names.Crate,
    h: *const body.hir.Body,
    typed: *const @import("body/typed.zig").Typed,
    verdict: *Verdict,
) !void {
    const constant = switch (q.kind(h.owner)) {
        .fn_, .assoc_fn => try @import("types/solve/builtin.zig").constBody(q, h.owner),
        else => true,
    };
    const parts = try body.passes.constParts(mem, h, constant);
    for (h.exprs, 0..) |node, i| {
        const origin = h.expr_origins[i];
        const item: ?ids.Def = switch (typed.resolution[i]) {
            .item => |x| x.def,
            else => null,
        };
        const used: ?ids.Def = switch (node) {
            .method => item,
            .path => |x| if (x.base != .lang and x.rest.len != 0) item else null,
            .field => |x| try typed.fieldDef(types, q, i, x.value),
            else => null,
        };
        if (used) |def| {
            if (root.needs(def)) |feature| try unstable(verdict, root, h.owner, origin.place, origin.token, feature);
        }
        const callee = switch (node) {
            // Naming a function is no call.
            .path => continue,
            .call => |x| switch (typed.resolution[@backingInt(x.callee)]) {
                .item => |target| target.def,
                else => continue,
            },
            else => item orelse continue,
        };
        if (parts == null or !parts.?[i]) {
            if (stability.attribute(root, callee, "rustc_comptime") != null) {
                try verdict.note(
                    false,
                    "compile-time function at run time",
                    h.owner,
                    origin.place,
                    @backingInt(origin.token),
                );
            }
            continue;
        }
        // A trait or an impl states it for all its items.
        for ([_]?ids.Def{ callee, q.parent(callee) }) |def| {
            const word = data.constFeature(q, def orelse continue) orelse continue;
            const feature = try root.symbols.intern(word);
            if (callee.crate == h.owner.crate or root.enables(feature)) continue;
            try unstable(verdict, root, h.owner, origin.place, origin.token, feature);
        }
    }
}

fn judge(
    mem: A,
    types: ty.Types,
    q: anytype,
    cache: *flow.Cache,
    root: *const names.Crate,
    d: ids.Def,
    kind: defs.Kind,
    edition: ids.Edition,
    assembled: ?S,
    verdict: *Verdict,
) !void {
    try q.answer(d);
    try implements(q, root, d, verdict);
    const output = switch (kind) {
        .fn_, .assoc_fn => blk: {
            const sig = try q.signature(d);
            if (sig.is_gen) {
                const at = root.column(d, .place);
                const token = root.ast(at.buffer).token(at.node);
                const feature = try root.intern("gen_blocks");
                if (!stability.allowed(root, at, token, feature)) {
                    try unstable(verdict, root, d, at, token, feature);
                    return;
                }
            }
            if (sig.suspends()) return error.GapAsyncProbe;
            const terms = types.items(types.get(sig.sig).sig.tys);
            break :blk terms[terms.len - 1].term();
        },
        .const_, .assoc_const, .static => try q.typeOf(d),
        .anon_const => blk: {
            const parent = q.parent(d);
            const of_param = parent != null and q.kind(parent.?) == .param_const;
            if (!check.hasBody(root, d, kind) and !of_param) return error.GapProbeDefinition;
            break :blk try q.typeOf(d);
        },
        .foreign_type => {
            const at = root.column(d, .place);
            const token = root.ast(at.buffer).token(at.node);
            const feature = try root.intern("extern_types");
            if (stability.allowed(root, at, token, feature)) return error.GapProbeDefinition;
            return unstable(verdict, root, d, at, token, feature);
        },
        .global_asm => return error.GapProbeDefinition,
        // The body around it holds its body: `checked`, `features` and `flow` below see both at once.
        .closure => return,
        // Its items are judged one by one.
        .foreign_mod,
        .module,
        .struct_,
        .union_,
        .enum_,
        .variant,
        .constructor,
        .trait,
        .trait_alias,
        .type_alias,
        .impl,
        .assoc_type,
        .field,
        .param_type,
        .param_const,
        .param_lifetime,
        .opaque_type,
        .param_impl,
        .use,
        .extern_crate,
        .macro,
        => return,
    };
    const param_default = kind == .anon_const and q.parent(d) != null and q.kind(q.parent(d).?) == .param_const;
    if (!check.hasBody(root, d, kind) and !param_default) {
        const parent = q.parent(d) orelse return error.MissingBody;
        // Anywhere else rustc wants a body.
        if (q.kind(parent) != .trait and q.kind(parent) != .foreign_mod) return error.MissingBody;
        return;
    }
    const checked = switch ((try body.stored.checked(q, d)).*) {
        .body => |*x| try x.open(mem, .judge),
        .faults => |faults| for (faults) |fault| {
            // Codes from 60000 are rules of the blaze edition, which no probe selects.
            const real = switch (fault.code) {
                .gap, .other, .wildcard_enum_arm, .write_the_type, .no_such_member => false,
                else => true,
            };
            const word = if (fault.name == .empty) "" else root.symbols.get(fault.name);
            const reason = try fmt.allocPrint(mem, "{t} {s}", .{ fault.code, word });
            try verdict.note(
                real,
                std.mem.trimEnd(u8, reason, " "),
                d,
                fault.origin.place,
                @backingInt(fault.origin.token),
            );
        } else return,
        .refused => |r| {
            try r.list(q);
            // `run` ends with every fault of the worker.
            if (r.cause != null) return;
            if (r.err == error.RemovedExpression) {
                try verdict.note(true, "invalid_attribute", d, null, null);
            } else {
                const origin = r.unsupported orelse return r.err;
                if (!verdict.gated.contains(origin.place)) return r.err;
            }
            try verdict.explained.put(mem, d, try q.symbol(@errorName(r.err)));
            return;
        },
    };
    try features(mem, types, q, root, &checked.h, &checked.t, verdict);
    if (assembled) |triple| try assembly(mem, q, root, &checked.h, triple, verdict);
    const erased = try @import("types/mod.zig").fold.erase(types, output);
    const fault = if (try check.evaluated(q, d))
        try check.graphed(q, d)
    else switch (try flow.runWithItems(mem, types, q, cache, &checked.h, &checked.t, erased, edition, true)) {
        .body => null,
        .fault => |f| f,
    };
    if (fault) |f| {
        try verdict.note(@backingInt(f.code) < 9000, @tagName(f.code), d, f.origin.place, @backingInt(f.origin.token));
    }
}

/// Whether the assembler of the target takes each `asm!` of a body. What ours refuses is an error only if rustc says so
/// too and surely makes code of the body. Anything else is a gap, since rustc may know more or leave the function out.
fn assembly(mem: A, q: anytype, root: *const names.Crate, h: *const body.hir.Body, triple: S, verdict: *Verdict) !void {
    var certain = @import("mono/dispatch.zig").exported(q, h.owner) != null;
    for (h.exprs) |node| certain = certain and (node == .asm_ or node == .block or node == .lit);
    for (h.exprs, h.expr_origins) |node, origin| {
        if (node != .asm_) continue;
        const reason = try refusal(mem, root, node.asm_, triple) orelse continue;
        const real = certain and !node.asm_.options.att_syntax and try foreign(triple, reason.name);
        try verdict.note(
            real,
            try fmt.allocPrint(mem, "{s} {s}: {s}", .{
                if (real) "no instruction of this processor" else "GapProbeAssembly",
                reason.why,
                reason.name,
            }),
            h.owner,
            origin.place,
            @backingInt(origin.token),
        );
    }
}

const Refusal = struct { why: S, name: S = "" };

fn refusal(mem: A, root: *const names.Crate, x: *const body.hir.Asm, triple: S) !?Refusal {
    const inline_asm = @import("../codegen/inline_asm.zig");
    const system = @import("../codegen/executable.zig").Target.parse(triple) orelse return .{ .why = "target" };
    // Their text depends on values and registers that no probe has.
    if (x.operands.len != 0) return .{ .why = "operands" };
    const template = try mem.alloc(inline_asm.Piece, x.template.len);
    for (x.template, template) |part, *to| to.* = switch (part) {
        .text => |s| .{ .text = root.symbols.get(s) },
        .operand => return .{ .why = "operands" },
    };
    var o: @import("../codegen/assembler.zig").Output = .{ .a = mem };
    inline_asm.assembleText(&o, system.convention(), .{
        .template = template,
        .operands = &.{},
        .att = x.options.att_syntax,
    }) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        return .{
            .why = @errorName(err),
            .name = if (err == error.UnknownInstruction)
                o.fault[0 .. std.mem.findAny(u8, o.fault, " \t") orelse o.fault.len]
            else
                "",
        };
    };
    return null;
}

/// Whether rustc refused the name of this instruction of another processor. `dev foreign` recorded it.
fn foreign(triple: S, name: S) !bool {
    const list = if (std.mem.startsWith(u8, triple, "x86_64-"))
        @embedFile("host/foreign_instructions/x86_64.txt")
    else if (std.mem.startsWith(u8, triple, "aarch64-"))
        @embedFile("host/foreign_instructions/aarch64.txt")
    else
        return false;
    var lines = std.mem.tokenizeScalar(u8, list, '\n');
    while (lines.next()) |line| if (ascii.eqlIgnoreCase(line, name)) return true;
    return false;
}

test "rust.host a probe that writes machine code assembles it" {
    const t = std.testing;
    const Files = struct {
        threadlocal var text: S = "";

        fn library(_: A, _: S) !S {
            return
            \\#![feature(no_core, lang_items, rustc_attrs, decl_macro, prelude_import)] #![no_core] #[lang = "sized"] pub trait Sized {} #[lang = "copy"] pub trait Copy {}
            \\pub mod prelude { pub mod rust_2021 { pub use crate::{Sized, Copy}; } } #[prelude_import] use prelude::rust_2021::*;
            \\pub mod arch { #[rustc_builtin_macro] pub macro asm("assembly template", $(operands,)* $(options($(option),*))?) {} }
            ;
        }

        fn read(_: A, _: S) !S {
            return text;
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try Session.init(a, &.{});
    const library = try session.add(.{
        .symbols = session.symbols,
        .id = @fromBackingInt(0),
        .name = "core",
        .file = "lib.rs",
        .read = Files.library,
        .edition = .rust2021,
    });
    try t.expectEqual(0, library.faults().len);
    const linux = "x86_64-unknown-linux-gnu";
    const arm = "aarch64-unknown-linux-gnu";
    // What rustc says of each: refused, taken, or for a gap either.
    for ([_]struct { S, S, []const S, @typeInfo(Result).@"union".tag_type.? }{
        // The probe of heapless.
        .{ linux, "#[no_mangle] unsafe fn f() { core::arch::asm!(\"clrex\"); }", &.{}, .rejected },
        .{ linux, "#[no_mangle] unsafe fn f() { core::arch::asm!(\"clrex\"); }", &.{"--emit=obj"}, .rejected },
        .{ linux, "#[no_mangle] unsafe fn f() { core::arch::asm!(\"clrex\"); }", &.{"--emit=metadata"}, .stdout },
        .{ linux, "#[no_mangle] unsafe fn f() { core::arch::asm!(\"clrex\"); }", &.{"--emit=llvm-ir"}, .stdout },
        .{ arm, "#[no_mangle] unsafe fn f() { core::arch::asm!(\"clrex\"); }", &.{}, .stdout },
        .{ arm, "#[no_mangle] unsafe fn f() { core::arch::asm!(\"vzeroupper\"); }", &.{}, .rejected },
        .{ linux, "#[no_mangle] unsafe fn f() { core::arch::asm!(\"vzeroupper\"); }", &.{}, .stdout },
        .{ linux, "#[no_mangle] unsafe fn f() { core::arch::asm!(\"nop\", \"ldrex r10, [r11]\"); }", &.{}, .rejected },
        // rustc makes no code of it.
        .{ linux, "unsafe fn f() { core::arch::asm!(\"clrex\"); }", &.{}, .gap },
        .{ linux, "#[no_mangle] unsafe fn f() { core::arch::asm!(\"frobnicate\"); }", &.{}, .gap },
        .{ linux, "#[no_mangle] unsafe fn f() { core::arch::asm!(\"mov eax, 5, 6\"); }", &.{}, .gap },
        .{ linux, "#[no_mangle] unsafe fn f() { loop {} core::arch::asm!(\"clrex\"); }", &.{}, .gap },
    }) |case| {
        Files.text = try std.mem.concat(a, u8, &.{ "#![no_std] ", case[1] });
        const args = try std.mem.concat(
            a,
            S,
            &.{ &.{ "--crate-type=lib", "--edition=2021", "--target", case[0], "-" }, case[2] },
        );
        const answer = try run(a, args, .{
            .host = "host",
            .target = case[0],
            .out_dir = "/out",
            .read = Files.read,
            .libraries = session.crates.items,
        });
        errdefer debug.print("{s} {s} {t} {s}\n", .{ case[0], case[1], answer, switch (answer) {
            inline else => |text| text,
        } });
        try t.expectEqual(case[3], std.meta.activeTag(answer));
    }
}

test "rust.host compiler probe reports pinned identity and checks stdin through flow" {
    const t = std.testing;
    const Input = struct {
        fn valid(_: A, path: S) !S {
            if (!eql(path, "-")) return error.UndeclaredProbePath;
            return "pub fn identity(x: u8) -> u8 { x }";
        }

        fn invalid(_: A, path: S) !S {
            if (!eql(path, "-")) return error.UndeclaredProbePath;
            return "pub fn wrong() -> bool { 42u8 }";
        }
    };
    var ctx = Context{ .host = "host", .target = "target", .out_dir = "/out", .read = Input.valid };
    const a = t.allocator;
    try t.expectError(error.UndeclaredProbeSysroot, run(a, &.{"--print=sysroot"}, ctx));
    ctx.sysroot = if (@import("builtin").os.tag == .windows) "C:/sys" else "/sys";
    for ([_][]const S{ &.{"--print=sysroot"}, &.{ "--print", "sysroot" } }) |query| {
        const answer = (try run(a, query, ctx)).stdout;
        defer a.free(answer);
        try t.expectEqualStrings(ctx.sysroot.?, answer[0 .. answer.len - 1]);
        try t.expectEqual('\n', answer[answer.len - 1]);
    }
    if (@import("builtin").os.tag == .macos) {
        if (t.environ.getPosix("BLAZE_HOST_FIXTURE")) |root| {
            const path = try std.fs.path.join(a, &.{ root, "version" });
            defer a.free(path);
            const expected = try std.Io.Dir.cwd().readFileAlloc(t.io, path, a, .limited(4096));
            defer a.free(expected);
            var native = ctx;
            native.host = "aarch64-apple-darwin";
            const actual = (try run(a, &.{ "--verbose", "--version" }, native)).stdout;
            defer a.free(actual);
            try t.expectEqualStrings(expected, actual);
        }
    }
    const listed = (try run(
        a,
        &.{ "--print", "target-features", "--target", "aarch64-unknown-linux-gnu" },
        ctx,
    )).stdout;
    defer a.free(listed);
    try t.expect(std.mem.startsWith(u8, listed, "Features supported by rustc for this target:\n    aes "));
    try t.expectError(
        error.UnsupportedProbeTarget,
        run(a, &.{ "--print", "target-features", "--target", "riscv64gc-unknown-linux-gnu" }, ctx),
    );
    const oldest = (try run(a, &.{ "--print=deployment-target", "--target", "aarch64-apple-darwin" }, ctx)).stdout;
    defer a.free(oldest);
    try t.expectEqualStrings("MACOSX_DEPLOYMENT_TARGET=11.0\n", oldest);
    const verbose = (try run(a, &.{"-vV"}, ctx)).stdout;
    defer a.free(verbose);
    try t.expect(std.mem.find(u8, verbose, "host: host\n") != null);
    try t.expectEqualStrings(version, (try run(a, &.{"--version"}, ctx)).stdout);
    const args: []const S = &.{
        "--crate-name",   "p",        "--crate-type=lib", "--out-dir",      "/out",
        "--emit=llvm-ir", "--target", "target",           "--edition=2021", "-",
    };
    try t.expect((try run(a, args, ctx)) == .stdout);
    const headless = (try run(a, &.{ "--emit=obj", "-" }, ctx)).rejected;
    defer a.free(headless);
    try t.expect(std.mem.startsWith(u8, headless, "E0601"));
    const plain = &[_]S{ "--crate-type=rlib", "--emit=metadata", "--target", "target", "-o" };
    try t.expect((try run(a, plain ++ &[_]S{ "/out/probe", "-" }, ctx)) == .stdout);
    try t.expectError(error.UndeclaredProbeOutput, run(a, plain ++ &[_]S{ "/other", "-" }, ctx));
    try t.expectError(error.MissingProbeOptionValue, run(a, plain, ctx));
    ctx.read = Input.invalid;
    const refused = (try run(a, args, ctx)).rejected;
    defer a.free(refused);
    try t.expectError(error.UndeclaredProbeOutput, run(a, &.{ "--out-dir", "/other" }, ctx));
    try t.expectError(error.UnsupportedProbeArgument, run(a, &.{"--version=other"}, ctx));
    try t.expectError(error.InvalidProbeEdition, run(a, &.{"--edition=2050"}, ctx));
}

const inline_source: Context = .{
    .host = "host",
    .target = "target",
    .out_dir = "/out",
    .read = struct {
        fn read(_: A, source: S) !S {
            return source;
        }
    }.read,
};

test "rust.host a compiler probe distinguishes a gated field default from another constant" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const args = [_]S{ "--crate-type=lib", "--edition=2021" };
    const field = "pub struct S { pub a: u8 = 1 }";
    const answer = try run(a, &(args ++ [_]S{field}), inline_source);
    errdefer if (answer == .gap) debug.print("{s}\n", .{answer.gap});
    try t.expect(answer == .rejected);
    try t.expectStringStartsWith(answer.rejected, "E0658 default_field_values ");
    const both = "pub struct S { pub a: [u8; 1] = [0] }";
    const also = try run(a, &(args ++ [_]S{both}), inline_source);
    errdefer if (also == .gap) debug.print("{s}\n", .{also.gap});
    try t.expect(also == .rejected);
    try t.expectStringStartsWith(also.rejected, "E0658 default_field_values ");
    const other = field ++ "\npub struct T([u8; 1]);";
    const also_other = try run(a, &(args ++ [_]S{other}), inline_source);
    errdefer if (also_other == .gap) debug.print("{s}\n", .{also_other.gap});
    try t.expect(also_other == .rejected);
    try t.expectStringStartsWith(also_other.rejected, "E0658 default_field_values ");
}

test "rust.host a compiler probe distinguishes a gated generator from an async function" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const args = [_]S{ "--crate-type=lib", "--edition=2024" };
    const generator = "pub gen fn g() -> u8 {}";
    const answer = try run(a, &(args ++ [_]S{generator}), inline_source);
    errdefer if (answer == .gap) debug.print("{s}\n", .{answer.gap});
    try t.expect(answer == .rejected);
    try t.expectStringStartsWith(answer.rejected, "E0658 gen_blocks ");
    const both = generator ++ "\npub async fn later() {}";
    const gap = try run(a, &(args ++ [_]S{both}), inline_source);
    try t.expect(gap == .gap);
    try t.expectStringStartsWith(gap.gap, "GapAsyncProbe in fn_ probe::later ");
}

test "rust.host a compiler probe judges integer defaults of const parameters" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const wide = "pub struct S<const N: usize = 0x1_0000_0000_0000_0000>;";
    const huge = "pub struct S<const N: usize = 0x1_0000_0000_0000_0000_0000_0000_0000_0000>;";
    for ([_]S{ wide, huge, "pub struct S<const N: u8 = 1u16>;" }) |source| {
        const answer = try run(a, &.{ "--crate-type=lib", source }, inline_source);
        errdefer if (answer == .gap) debug.print("{s}\n", .{answer.gap});
        try t.expect(answer == .rejected);
    }
    const allowed = "#![allow(overflowing_literals)] ";
    try t.expect(try run(a, &.{ "--crate-type=lib", allowed ++ wide }, inline_source) == .stdout);
    try t.expect(try run(a, &.{ "--crate-type=lib", allowed ++ huge }, inline_source) == .rejected);
    const other = wide ++ "\npub struct T([u8; 1]);";
    const also = try run(a, &.{ "--crate-type=lib", other }, inline_source);
    errdefer if (also == .gap) debug.print("{s}\n", .{also.gap});
    try t.expect(also == .rejected);
}

test "rust.host a compiler probe without libraries rejects cfg on a required expression" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const variable = "pub fn f(a: u8) { let _ = #[cfg(any())] a; }";
    const args = [_]S{ "--crate-type=lib", "--edition=2021", "--cap-lints=allow" };
    for ([_]S{
        "pub fn f() { let _ = #[cfg(any())] 1u8; }",
        variable,
        "pub fn f(mut a: u8) { #[cfg(any())] a = 1; }",
    }) |source| {
        const answer = try run(a, &(args ++ [_]S{source}), inline_source);
        try t.expect(answer == .rejected);
        try t.expectStringStartsWith(answer.rejected, "invalid_attribute ");
    }
    const moved = "pub fn f(a: u8) { #[cfg(any())] let _ = a; }";
    try t.expect(try run(a, &(args ++ [_]S{moved}), inline_source) == .stdout);
    const both = variable ++ "\npub async fn later() {}";
    const answer = try run(a, &(args ++ [_]S{both}), inline_source);
    try t.expect(answer == .gap);
    try t.expectStringStartsWith(answer.gap, "GapAsyncProbe ");
}

test "rust.host a compiler probe ignores attributes of a removed macro statement" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const args = [_]S{ "--crate-type=lib", "--edition=2021" };
    const source = "macro_rules! m { () => { #[cfg(any())] { 1 } } } pub fn f() { #[allow(unused)] m!() }";
    const answer = try run(a, &(args ++ [_]S{source}), inline_source);
    try t.expect(answer == .stdout);
    const active = try std.mem.replaceOwned(u8, a, source, "any()", "all()");
    const kept = try run(a, &(args ++ [_]S{active}), inline_source);
    try t.expect(kept == .gap);
    try t.expectStringStartsWith(kept.gap, "unjudged attribute of an expression ");
}

test "rust.host a compiler probe with a gap anywhere is never rejected" {
    const t = std.testing;
    const Input = struct {
        fn wrong(_: A, _: S) !S {
            return "pub fn wrong() -> bool { 42u8 }";
        }

        fn both(_: A, _: S) !S {
            return "pub fn wrong() -> bool { 42u8 }\npub async fn later() {}";
        }
    };
    const args: []const S = &.{ "--crate-type=lib", "--edition=2021", "-" };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var ctx = Context{ .host = "host", .target = "target", .out_dir = "/out", .read = Input.wrong };
    try t.expectEqualStrings(
        "mismatched_types in fn_ probe::wrong at -:1: pub fn wrong() -> bool { 42u8 }",
        (try run(a, args, ctx)).rejected,
    );
    ctx.read = Input.both;
    try t.expectEqualStrings(
        "GapAsyncProbe in fn_ probe::later at -:2: pub async fn later() {}",
        (try run(a, args, ctx)).gap,
    );
    // A feature is known when a library declares or enables it.
    const Library = struct {
        fn read(_: A, _: S) !S {
            return "#![feature(enabled)] #[stable(feature = \"declared\", since = \"1\")] pub struct A; #[cfg(feature = \"absent\")] pub struct B;";
        }

        fn known(_: A, _: S) !S {
            return "#![allow(stable_features)] #![feature(enabled, declared)]";
        }

        fn unknown(_: A, _: S) !S {
            return "#![feature(declared, absent)]";
        }
    };
    var session = try Session.init(a, &.{});
    _ = try session.add(.{
        .symbols = session.symbols,
        .id = @fromBackingInt(0),
        .name = "library",
        .file = "lib.rs",
        .read = Library.read,
        .edition = .rust2021,
    });
    ctx.libraries = session.crates.items;
    ctx.read = Library.known;
    try t.expect((try run(a, args, ctx)) == .stdout);
    ctx.read = Library.unknown;
    try t.expect(std.mem.startsWith(u8, (try run(a, args, ctx)).gap, "unknown feature absent"));
    try t.expect(coded("E0119") and !coded("incomplete impl index") and !coded("E01") and !coded("Error"));
}

test "rust.host a compiler probe finds a function in a library of the system" {
    const t = std.testing;
    const Input = struct {
        fn present(_: A, _: S) !S {
            return "extern \"C\" { fn udev_hwdb_new(); } fn main() { unsafe { udev_hwdb_new(); } }";
        }

        fn never(_: A, _: S) !S {
            return "extern \"C\" { #[link_name = \"udev_never\"] fn udev_new(); } fn main() { unsafe { udev_new(); } }";
        }

        fn elsewhere(_: A, _: S) !S {
            return "extern \"C\" { fn unheard_of(); } fn main() { unsafe { unheard_of(); } }";
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const args: []const S = &.{ "-", "--out-dir", "/out", "-l", "udev" };
    var ctx = Context{
        .host = "host",
        .target = "aarch64-unknown-linux-gnu",
        .out_dir = "/out",
        .read = Input.present,
    };
    try t.expect((try run(a, args, ctx)) == .stdout);
    try t.expect((try run(a, &.{ "-", "-ldylib=udev" }, ctx)) == .stdout);
    try t.expectError(error.UnansweredProbeLibrary, run(a, &.{ "-", "-lz" }, ctx));
    ctx.read = Input.never;
    try t.expect(std.mem.startsWith(u8, (try run(a, args, ctx)).rejected, "no library has udev_never"));
    ctx.read = Input.elsewhere;
    try t.expect(std.mem.startsWith(
        u8,
        (try run(a, args, ctx)).gap,
        "GapProbeLibrary: nothing says where to find unheard_of",
    ));
    // A script that runs on a Mac for Linux asks about the Mac, unless it says a target.
    ctx.read = Input.present;
    ctx.target = "aarch64-apple-darwin";
    try t.expect(std.mem.startsWith(u8, (try run(a, args, ctx)).rejected, "no library udev for this target"));
}

test "rust.host 3361 status probes select declared files and cfg branches" {
    const t = std.testing;
    const Fixture = struct {
        fn read(_: A, path: S) !S {
            if (!eql(path, "src/check.rs")) return error.UndeclaredProbePath;
            return
            \\#[cfg(all(fixture, target_fact))] pub fn selected(x: u8) -> u8 { x }
            \\#[cfg(not(all(fixture, target_fact)))] pub fn disabled() -> bool { 0u8 }
            ;
        }
    };
    const ctx = Context{
        .host = "host",
        .target = "target",
        .out_dir = "/out",
        .read = Fixture.read,
        .cfg = .{ .flags = &.{"target_fact"} },
    };
    const cases = [_]struct { S, bool }{
        .{ "--cfg=fixture", true },
        .{ "--cfg=unrelated", false },
    };
    for (cases) |case| {
        const args: []const S = &.{
            case[0],            "--edition=2021",    "--crate-name=check",
            "--crate-type=lib", "--cap-lints=allow", "--emit=dep-info,metadata",
            "--out-dir",        "/out/probe",        "src/check.rs",
            "--target",         "target",
        };
        const answer = try run(t.allocator, args, ctx);
        defer if (answer == .rejected) t.allocator.free(answer.rejected);
        try t.expectEqual(case[1], answer == .stdout);
    }
    try t.expectError(error.UndeclaredProbePath, run(t.allocator, &.{ "--crate-type=lib", "src/else.rs" }, ctx));
    try t.expectError(error.UndeclaredProbeOutput, run(t.allocator, &.{"--out-dir=/out/../escaped"}, ctx));
}

test "rust.host a compiler probe hears no lint that it caps" {
    const t = std.testing;
    const Files = struct {
        fn read(_: A, source: S) !S {
            return source;
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const ctx = Context{ .host = "host", .target = "target", .out_dir = "/out", .read = Files.read };
    for ([_]S{
        "#![deny(overflowing_literals)] pub fn wide() -> u8 { 256 }",
        "#![forbid(overflowing_literals)] pub fn wide() -> u8 { 256 }",
        "pub trait T { fn f(mut x: u8); }",
    }) |source| {
        errdefer debug.print("{s}\n", .{source});
        try t.expect(try run(a, &.{ "--crate-type=lib", source }, ctx) == .rejected);
        try t.expect(try run(a, &.{ "--crate-type=lib", "--cap-lints=allow", source }, ctx) == .stdout);
    }
}

test "rust.host a compiler probe needs the feature of what it uses" {
    const t = std.testing;
    const Files = struct {
        threadlocal var text: S = "";

        fn library(_: A, path: S) !S {
            if (std.mem.endsWith(u8, path, "outer.rs")) {
                return "#![unstable(feature = \"m\", issue = \"none\")] pub mod leaf {}";
            }
            if (!eql(path, "lib.rs")) return error.FileNotFound;
            return
            \\#![feature(no_core, lang_items, rustc_attrs, decl_macro, staged_api, prelude_import, allow_internal_unstable, stmt_expr_attributes, yeet_expr, m)] #![no_core] #![stable(feature = "s", since = "1")]
            \\#[lang = "sized"] #[stable(feature = "s", since = "1")] pub trait Sized {}
            \\#[lang = "copy"] #[stable(feature = "s", since = "1")] pub trait Copy {} impl Copy for u8 {}
            \\#[stable(feature = "s", since = "1")] pub mod prelude { pub mod rust_2021 { pub use crate::{Sized, Copy}; } } #[prelude_import] use prelude::rust_2021::*;
            \\#[unstable(feature = "m", issue = "none")] pub mod hidden { mod data { pub mod leaf {} } pub mod deep { pub use super::data::leaf; } pub fn inner() {} #[stable(feature = "s", since = "1")] pub fn kept() {} #[stable(feature = "s", since = "1")] #[rustc_allowed_through_unstable_modules] pub fn old() {} }
            \\pub mod outer;
            \\#[stable(feature = "s", since = "1")] pub struct A { #[unstable(feature = "f", issue = "none")] pub x: u8 }
            \\#[stable(feature = "s", since = "1")] impl A { #[unstable(feature = "f", issue = "none")] pub fn new() -> u8 { 1 } #[unstable(feature = "f", issue = "none")] pub fn get(&self) -> u8 { 1 } #[stable(feature = "s", since = "1")] pub fn old(&self) -> u8 { 1 } }
            \\#[stable(feature = "s", since = "1")] pub trait T { #[unstable(feature = "f", issue = "none")] fn more() {} }
            \\#[stable(feature = "s", since = "1")] #[rustc_const_unstable(feature = "k", issue = "none")] pub const fn early() -> u8 { 1 }
            \\#[stable(feature = "s", since = "1")] #[allow_internal_unstable(m)] #[macro_export] macro_rules! open { ($e:expr) => { { $crate::hidden::inner(); $e } } }
            \\#[stable(feature = "s", since = "1")] #[macro_export] macro_rules! shut { () => { $crate::hidden::inner() } }
            ;
        }

        fn read(_: A, _: S) !S {
            return text;
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try Session.init(a, &.{});
    const library = try session.add(.{
        .symbols = session.symbols,
        .id = @fromBackingInt(0),
        .name = "core",
        .file = "lib.rs",
        .read = Files.library,
        .edition = .rust2021,
    });
    try t.expectEqual(0, library.faults().len);
    const ctx = Context{
        .host = "host",
        .target = "target",
        .out_dir = "/out",
        .read = Files.read,
        .libraries = session.crates.items,
    };
    for ([_]struct { S, ?S }{
        .{ "pub fn f() { core::hidden::inner() }", "m" },
        .{ "pub use core::hidden::inner;", "m" },
        .{ "pub fn f() { core::hidden::kept() }", "m" },
        .{ "pub use core::{A, hidden::{kept as k}};", "m" },
        .{ "pub use core::hidden::deep::leaf;", "m" },
        .{ "pub use core::outer::leaf;", "m" },
        .{ "pub use core::hidden::old as k; pub fn f() { core::hidden::old() }", null },
        .{ "pub fn f(x: &core::A) -> u8 { x.x }", "f" },
        .{ "pub fn f(x: &core::A) -> u8 { x.get() }", "f" },
        .{ "pub fn f(x: &core::A) -> u8 { x.old() }", null },
        .{ "pub fn f() -> u8 { core::A::new() }", "f" },
        .{ "pub struct S; impl core::T for S {}", null },
        .{ "pub struct S; impl core::T for S { fn more() {} }", "f" },
        .{ "pub fn f() -> u8 { core::early() }", null },
        .{ "pub const F: fn() -> u8 = core::early;", null },
        .{ "pub const V: u8 = core::early();", "k" },
        .{ "pub const fn f() -> u8 { core::early() }", "k" },
        .{ "pub fn f() -> u8 { core::open!(1u8) }", null },
        .{ "pub fn f() { core::open!(core::hidden::inner()) }", "m" },
        .{ "pub fn f() { core::shut!() }", "m" },
        .{ "pub const F: fn(u8) -> u8 = |x| x;", null },
        .{ "pub const F: fn(&core::A) -> u8 = |a| a.get();", "f" },
    }) |case| {
        for ([_]bool{ false, true }) |enabled| {
            Files.text = if (enabled) try std.mem.concat(a, u8, &.{ "#![feature(m, f, k)] ", case[0] }) else case[0];
            errdefer debug.print("{s}\n", .{Files.text});
            const result = try run(a, &.{ "--crate-type=lib", "--edition=2021", "-" }, ctx);
            const feature = if (enabled) null else case[1];
            switch (result) {
                .stdout => try t.expectEqual(null, feature),
                .gap => |text| {
                    debug.print("{s}\n", .{text});
                    return error.UnexpectedProbeGap;
                },
                .rejected => |text| try t.expectStringStartsWith(
                    text,
                    try std.mem.concat(a, u8, &.{ "E0658 ", feature orelse "nothing", " in " }),
                ),
            }
        }
    }
    // No feature allows this.
    Files.text = "#![feature(stmt_expr_attributes)] pub fn f() { let _ = #[cfg(false)] 1; }";
    switch (try run(a, &.{ "--crate-type=lib", "--edition=2021", "-" }, ctx)) {
        .rejected => |text| try t.expectStringStartsWith(
            text,
            "invalid_attribute this expression is required. Move `#[cfg]` before the enclosing statement or block",
        ),
        .stdout, .gap => return error.NotRejected,
    }
    Files.text = "pub fn f(a: u8) { let _ = #[cfg(any())] a; }\npub async fn later() {}";
    const both = try run(a, &.{ "--crate-type=lib", "--edition=2021", "--cap-lints=allow", "-" }, ctx);
    try t.expect(both == .gap);
    try t.expectStringStartsWith(both.gap, "GapAsyncProbe ");
    const yeet = "pub fn f() { do yeet; }";
    const args: []const S = &.{ "--crate-type=lib", "--edition=2021", "-" };
    for ([_]struct { S, S }{
        .{ yeet, "E0658 yeet_expr " },
        .{ "pub enum Option<T> { None, Some(T) } pub fn f() -> Option<u8> { do yeet; }", "E0658 yeet_expr " },
        .{ "pub fn f() { let _ = || #[cfg(any())] 1; }", "invalid_attribute " },
        .{ "pub fn f() { let _ = || do yeet; }", "E0658 yeet_expr " },
        .{ "pub fn f() { for await x in 0 {} }", "E0658 async_for_loop " },
        .{ "pub fn f() { let _ = for<'a> |x: &'a u8| -> &'a u8 { x }; }", "E0658 closure_lifetime_binder " },
    }) |case| {
        Files.text = case[0];
        const disabled = try run(a, args, ctx);
        try t.expect(disabled == .rejected);
        try t.expectStringStartsWith(disabled.rejected, case[1]);
    }
    for ([_]struct { S, S }{
        .{ yeet ++ "\npub async fn later() {}", "GapAsyncProbe " },
        .{ "#![feature(yeet_expr)] " ++ yeet, "YeetExpression " },
        .{ "#![feature(yeet_expr)] #[coverage(off)] " ++ yeet, "YeetExpression " },
        .{ "#![feature(yeet_expr)] pub fn a() { for await x in 0 {} } " ++ yeet, "YeetExpression " },
    }) |case| {
        Files.text = case[0];
        const gap = try run(a, args, ctx);
        try t.expect(gap == .gap);
        try t.expectStringStartsWith(gap.gap, case[1]);
    }
}
