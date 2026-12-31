//! What a program is refused for. `blaze check` and `blaze build`, the ladder's rungs and its score of
//! programs that rustc refuses all ask here, so none of them can see a check that another does not.
const std = @import("std");
const names = @import("names/crate.zig");
const defs = @import("names/defs.zig");
const typed_tree = @import("body/typed.zig");
const bodies = @import("body/mod.zig");
const flows = @import("flow/mod.zig");
const types = @import("types/mod.zig");
const items = @import("items/mod.zig");
const ty = @import("types/ty.zig");
const Def = @import("ids.zig").Def;
const State = @import("state.zig").State;
const Refusal = @import("state.zig").Refusal;
const FlowCode = @import("flow/fault.zig").Code;
const Database = @import("session.zig").Database;
const reuse = @import("reuse.zig");
const reads = @import("types/reads.zig");
const Team = @import("../fast/team.zig").Team;
const now = @import("../accel/platform.zig").now;
const Meter = @import("../fast/meter.zig").Meter;
const Crate = names.Crate;
const IdMap = @import("map.zig").Map;
const A = std.mem.Allocator;
const S = []const u8;
const builtin = @import("names/builtin.zig");
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const mem = std.mem;
const testing = std.testing;
const heap = std.heap;

/// rustc gives this error no number: "lifetime may not live long enough".
pub const lifetime = 1;

pub const Site = struct { crate: *const Crate, place: defs.Place, token: ?u32 = null };

/// Which step refused, with its own code. A sentence for each is in `report.zig`.
pub const Cause = union(enum) {
    names: defs.Code,
    /// No output of the crate's build script is there.
    script,
    /// The reason is rustc's code or the name of an error.
    item,
    typed: typed_tree.Code,
    flow: FlowCode,
    /// The step failed without a fault of its own.
    failed: anyerror,
    /// The body or item uses something that was refused, and has no such fault of its own. Once for a definition.
    cut,
};

/// Half-open byte offsets into the unchanged source, in source order per file.
pub const Edit = struct {
    file: S,
    start: usize,
    end: usize,
    text: S,
    original: S = "",
};

pub const Fix = struct {
    regression: bool = false,
    leaves: u32 = 0,
    adds: u32 = 0,
    producer: enum { imports, question, wrap, borrow, clone, other } = .other,
    name: S,
    kind: enum { sure, choice },
    edits: []const Edit,
    label: S = "",
    scope: S = "",
    outcome: enum { untried, incomplete, unchanged, then, checks } = .untried,
    removed: S = "",
    first: S = "",
};

/// Reparse with the previous record grammar only for upgrades. The parser
/// distinguishes blocks, patterns and shorthand and leaves macro input alone.
pub fn recordFix(a: A, tokens: *const @import("syntax/tokens.zig").Tokens, file: S, typed: bool) ![]const Fix {
    if (!tokens.edition.isBlaze() or tokens.origin != .file) return &.{};
    const starts = tokens.starts orelse return &.{};
    var changes: @import("syntax/parse.zig").RecordChanges = .{ .typed = typed };
    defer changes.edits.deinit(a);
    try changes.collect(a, tokens);
    if (changes.edits.items.len == 0) return &.{};
    const edits = try a.alloc(Edit, changes.edits.items.len);
    for (changes.edits.items, edits, 0..) |change, *edit, i| {
        const start = starts.at(change.token);
        if (i != 0 and edits[i - 1].start >= start) return &.{};
        const original = change.original;
        edit.* = .{
            .file = file,
            .start = start,
            .end = start + original.len,
            .original = original,
            .text = change.text,
        };
    }
    const fixes = try a.alloc(Fix, 1);
    const name: S = for (edits) |edit| {
        if (mem.eql(u8, edit.text, "type")) break "declare data with `type`";
    } else "write records with parentheses";
    fixes[0] = .{ .name = name, .kind = if (typed) .choice else .sure, .edits = edits };
    return fixes;
}

/// What the body of a constant that an `item` needs was refused with.
pub const Within = struct {
    code: BodyCode,
    left: S,
    evaluated: S,

    fn read(q: *Database.Worker, kept: ?Refusal) ?Within {
        const r = kept orelse return null;
        const code: BodyCode = switch (r.code) {
            .typed => |n| .{ .typed = @fromBackingInt(n) },
            .flow => |n| .{ .flow = @fromBackingInt(n) },
        };
        return .{ .code = code, .left = q.text(r.left), .evaluated = q.text(r.evaluated) };
    }
};

pub const BodyCode = union(std.meta.Tag(Refusal.Code)) {
    typed: typed_tree.Code,
    flow: FlowCode,

    comptime {
        for (std.meta.fieldNames(BodyCode)) |name| {
            std.debug.assert(@FieldType(BodyCode, name).stage == @field(std.meta.Tag(BodyCode), name));
        }
    }

    pub fn cause(x: BodyCode) Cause {
        return switch (x) {
            inline else => |code, step| @unionInit(Cause, @tagName(step), code),
        };
    }

    fn codes(x: BodyCode, a: A) A.Error![]const u16 {
        return switch (x) {
            .typed => |code| typedCodes(a, code),
            .flow => |code| flowCodes(a, code),
        };
    }
};

pub const Fault = struct {
    copy: ?@import("flow/fault.zig").Copy = null,
    wrapper: bodies.stored.Wrapper = .none,
    fixes: []const Fix = &.{},
    cause: Cause,
    state: State,
    /// What rustc could call it. Empty when only the text says what is wrong.
    codes: []const u16 = &.{},
    reason: S,
    at: ?Site,
    /// Of an item and a cut: the definition that `at` is about, and `from` as in `types/cache.Fault`.
    def: Def = Def.none,
    from: Def = Def.none,
    related: ?Site = null,
    implied_by: ?Site = null,
    within: ?Within = null,
    /// The types that `typed` is about, the temporary to name, or why a script has no output.
    left: S = "",
    right: S = "",
    field: S = "",
    record_hint: S = "",
    through: S = "",
    look_param: bool = false,
    limit: S = "",
    /// The arithmetic that `flow` is about.
    operation: ?@import("flow/fault.zig").Operation = null,
    /// The program is wrong, whatever blaze does not support yet.
    certain: bool = false,
    /// A condition on a result that is neither proved nor disproved. Every exit of the function checks it.
    watched: bool = false,
};

pub const Report = struct {
    faults: []const Fault = &.{},
    bodies: usize = 0,
    /// Bodies with neither a fault nor a skipped part.
    checked: usize = 0,
    /// Bodies whose only faults are `watched`.
    watched: usize = 0,
    /// By root: as `clean`, but conditions that the program checks may be open.
    runs: []const bool = &.{},
    /// By root: nothing in it, in its rules or in what they asked for was refused or skipped.
    clean: []const bool = &.{},
    /// Time of all threads together in the types of bodies, and in their moves and borrows.
    typed_ns: u64 = 0,
    flow_ns: u64 = 0,

    /// 0 when everything was checked, 1 for an error, 2 when something was skipped and nothing is certainly wrong.
    pub fn status(r: Report) u8 {
        for (r.faults) |f| if (f.certain) return 1;
        return if (r.faults.len == 0 and r.checked == r.bodies) 0 else 2;
    }

    /// Whether a program can be made and started: what is open, it checks itself.
    pub fn starts(r: Report) bool {
        for (r.faults) |f| if (!f.watched) return false;
        return r.checked + r.watched == r.bodies;
    }
};

/// `nodes` are counted when the graph is not kept.
pub const Cost = struct {
    body_ns: u64 = 0,
    body_instructions: u64 = 0,
    flow_ns: u64 = 0,
    flow_instructions: u64 = 0,
    nodes: usize = 0,
    typed: bool = false,
    findings: []const @import("body/contracts.zig").Finding = &.{},
};
pub const Outcome = union(enum) { ok, typed: []const bodies.stored.Checked.Fault, flow: flows.Fault };

/// `graph` keeps the proof of `flow` for the code that follows, which would do all of it again.
pub const Depth = enum {
    types,
    flow,
    graph,

    /// Whether `body` reads the stored body itself: see `Reader` in `body/stored.zig`.
    pub fn opens(d: Depth) bool {
        return switch (d) {
            .types, .graph => false,
            .flow => true,
        };
    }
};

/// One function, constant or static, from its tree to moves and borrows. `a` holds only scratch and the answer.
pub fn body(a: A, ts: ty.Types, q: *Database.Worker, cache: *flows.Cache, d: Def, depth: Depth, cost: *Cost) !Outcome {
    const edition = q.db.crates.inReuseKey()[d.crate].options.edition;
    const start = now();
    const meter = Meter.start(.thread);
    const prior = q.faults.items.len;
    const found = blk: {
        defer {
            cost.body_ns += now() - start;
            cost.body_instructions += meter.spent();
        }
        // Cheap when something else needed this body first.
        break :blk try bodies.stored.checked(q, d);
    };
    const kept = switch (found.*) {
        .body => |*b| b,
        .faults => |fs| return .{ .typed = fs },
        .refused => |r| {
            try r.recall(q, prior);
            return r.err;
        },
    };
    cost.typed = true;
    if (kept.has_contracts) cost.findings = (try @import("flow/contracts.zig").ask(q, d)).findings;
    if (depth == .types) return .ok;
    const flowed = now();
    const flow_meter = Meter.start(.thread);
    defer {
        cost.flow_ns += now() - flowed;
        cost.flow_instructions += flow_meter.spent();
    }
    if (depth == .graph or try evaluated(q, d)) {
        if (depth.opens()) kept.leave(q.db, .judge);
        return if (try graphed(q, d)) |f| .{ .flow = f } else .ok;
    }
    std.debug.assert(depth.opens());
    const checked = try kept.take(a, q.db, .judge);
    const t = &checked.t;
    const output = switch (q.kind(d)) {
        .fn_, .assoc_fn => blk: {
            const args = ts.items(ts.get((try q.signature(d)).sig).sig.tys);
            break :blk args[args.len - 1].term();
        },
        .global_asm => ty.Ty.never,
        else => try q.typeOf(d),
    };
    switch (try flows.runWithItems(a, ts, q, cache, &checked.h, t, try types.fold.erase(ts, output), edition, true)) {
        .fault => |f| return .{ .flow = f },
        .body => {},
    }
    cost.nodes = t.expr_ty.len + t.pat_ty.len;
    return .ok;
}

/// Whether `d` is a constant or static without parameters. It has a value, whether something uses it or not.
pub fn evaluated(q: *Database.Worker, d: Def) !bool {
    return switch (q.kind(d)) {
        .const_, .static => (try q.generics(d)).count() == 0,
        else => false,
    };
}

/// Moves and borrows of `d`, and its value if it has one, both from the one graph that is kept.
pub fn graphed(q: *Database.Worker, d: Def) !?flows.Fault {
    const prior = q.faults.items.len;
    switch ((try flows.stored.graph(q, d, false)).*) {
        .family => |*f| if (!f.sure and try evaluated(q, d)) if (q.db.above) |above| try above.judge(q, d),
        .fault => |f| return f,
        .refused => |r| {
            try r.recall(q, prior);
            return r.err;
        },
    }
    return null;
}

/// The numbers of the variants of an enum, and the constants inside the types of an item.
fn counted(q: *Database.Worker, d: Def) !void {
    const above = q.db.above orelse return;
    switch (q.kind(d)) {
        .enum_ => {
            const variants = (try q.adt(d)).variants;
            // Counting from zero fails in no enum that fits `i8`.
            if (variants.len <= 128) for (variants) |v| {
                if (v.discriminant == .explicit) break;
            } else return;
        },
        .anon_const => {
            switch (q.column(d, .const_context)) {
                .array_length, .argument, .parameter => {},
                .repeat_count, .condition, .inline_body, .block, .record_default => return,
            }
            var owner = q.parent(d) orelse return;
            // An enum is asked for its variants.
            if (q.kind(owner) == .variant) return;
            // Its use says all of a literal but this.
            if (q.node(d) == .lit and !try @import("items/lower.zig").refused(q, d)) return;
            if (q.kind(owner) == .param_const or q.kind(owner) == .param_type) owner = q.parent(owner) orelse return;
            // Nobody evaluates what an alias says before something uses it, but its types have to be right.
            if (q.kind(owner) == .type_alias) {
                _ = try @import("body/stored.zig").sound(q, d);
                return;
            }
        },
        else => return,
    }
    try above.judge(q, d);
}

/// The rules between definitions, once every definition has an answer.
pub const rules = .{ items.check.orphan, items.check.coherence, items.check.wellFormed, items.check.runnable, counted };

pub const hasBody = @import("names/bodies.zig").hasBody;
const encloses = @import("names/bodies.zig").encloses;
const nearestNamed = @import("names/bodies.zig").nearestNamed;

/// A crate to check. It is not `whole` when a build script's output is missing for it, and `why` can say more.
/// `known` when an earlier check of the same crate on the same crates was `Report.clean`.
pub const Root = struct { crate: *const Crate, whole: bool = true, why: S = "", known: bool = false };

const Lane = struct {
    q: Database.Worker,
    /// Answers and faults live as long as the session.
    keep: A,
    scratch: heap.ArenaAllocator,
    local: ty.Types.Local = undefined,
    ts: ty.Types = undefined,
    cache: flows.Cache = .{},
    /// The large ones of `cache`.
    tables: heap.ArenaAllocator,
    depth: Depth,
    faults: ArrayList(Fault) = .empty,
    /// Definitions with a fault in their body.
    in_body: ArrayList(Def) = .empty,
    checked: usize = 0,
    watched: usize = 0,
    typed_ns: u64 = 0,
    flow_ns: u64 = 0,
    /// How many query faults became `faults`.
    taken: usize = 0,
    reads: reads.Reads = undefined,
    out_of_memory: bool = false,

    fn guard(l: *Lane, d: Def, err: anyerror) void {
        l.refuse(d, err) catch {
            l.out_of_memory = true;
        };
    }

    fn refuse(l: *Lane, d: Def, err: anyerror) A.Error!void {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        const c = l.q.db.crates.forReport(d.crate);
        const at: Site = .{ .crate = c, .place = c.column(d, .place) };
        try l.queries();
        // The query that failed left its reason, here or where it was asked first. Which one is chance, so `program`
        // drops this where the reason stands at the same place.
        if (err == error.Reported or err == error.Cycle) {
            return l.faults.append(l.keep, .{
                .cause = .cut,
                .state = .gap,
                .reason = "uses a refused item",
                .at = at,
                .def = d,
                .from = if (l.q.behind(err)) |f| f.def else Def.none,
            });
        }
        try l.faults.append(l.keep, .{
            .cause = .{ .failed = err },
            .state = .of(err),
            .reason = @errorName(err),
            .at = at,
        });
    }

    fn queries(l: *Lane) A.Error!void {
        for (l.q.faults.items[l.taken..]) |f| {
            if (@import("items/error_set.zig").told(f)) continue;
            const c = l.q.db.crates.forReport(f.def.crate);
            var place = c.column(f.def, .place);
            if (f.node != .none) place.node = f.node;
            const other = f.other_impl;
            const reason = l.q.text(f.reason);
            const within = Within.read(&l.q, f.within);
            try l.faults.append(l.keep, .{
                .cause = .item,
                .state = f.state,
                .codes = if (within) |x| try x.code.codes(l.keep) else try numbered(l.keep, reason),
                .reason = reason,
                .within = within,
                .at = .{ .crate = c, .place = place },
                .def = f.def,
                .from = f.from,
                .related = if (other == Def.none) null else .{
                    .crate = l.q.db.crates.forReport(other.crate),
                    .place = l.q.db.crates.forReport(other.crate).column(other, .place),
                },
            });
        }
        l.taken = l.q.faults.items.len;
    }

    /// A change to what a caller sees is always a choice. The project retries it.
    fn endFix(l: *Lane, d: Def, failure: S) ![]const Fix {
        const q = &l.q;
        const c = q.db.crates.forReport(d.crate);
        const place = c.column(d, .place);
        if (c.view(place.buffer).tokens.origin != .file) return &.{};
        const node = q.node(d);
        if (node != .item_fn) return &.{};
        const f = node.item_fn;
        const errors = @import("items/error_set.zig");
        var pos = f.body;
        var text: S = "-> Result<(), _> ";
        if (f.ret != .none) {
            const info = errors.argument(q, d) orelse return &.{};
            const named = q.path(d, info.path) orelse return &.{};
            if (named.unresolved != 0 or named.res != .def or named.res.def != errors.result(q) orelse return &.{}) {
                return &.{};
            }
            pos = info.arg;
            text = try fmt.allocPrint(l.keep, "{s} | ", .{failure});
        }
        if (pos == .none) return &.{};
        const spot = try c.find(.{ .buffer = place.buffer, .node = pos }, null) orelse return &.{};
        if (spot.expanded) return &.{};
        const edits = try l.keep.alloc(Edit, 1);
        edits[0] = .{ .file = spot.file, .start = spot.offset, .end = spot.offset, .text = text };
        const fixes = try l.keep.alloc(Fix, 1);
        fixes[0] = .{
            .name = try fmt.allocPrint(l.keep, "return {s} from this function", .{failure}),
            .kind = .choice,
            .edits = edits,
        };
        return fixes;
    }

    fn providerFault(f: flows.Fault) bool {
        return f.code == .linear_context or f.code == .provider_gone or f.code == .wrong_provider;
    }

    fn candidates(l: *Lane, c: *const Crate, f: flows.Fault) !S {
        if (f.providers.len == 0) return "";
        var out: std.Io.Writer.Allocating = .init(l.keep);
        for (f.providers, 0..) |p, i| {
            if (i != 0) try out.writer.writeAll(", ");
            try out.writer.writeAll(try l.provider(c, p.origin, p.name));
        }
        return out.written();
    }

    fn provider(l: *Lane, c: *const Crate, origin: ?defs.Origin, name: @FieldType(flows.Fault, "through")) !S {
        const at = origin orelse return "";
        const text = if (name == .empty) "temporary" else l.q.text(name);
        const spot = try c.find(at.place, @backingInt(at.token)) orelse return text;
        return fmt.allocPrint(l.keep, "`{s}` on line {d}", .{ text, spot.line() });
    }

    fn fieldFix(l: *Lane, c: *const Crate, f: bodies.stored.Checked.Fault) ![]const Fix {
        const p = f.origin.place;
        if (p.node == .none or c.view(p.buffer).tokens.origin != .file) return &.{};
        const at = fieldAt(c, f) orelse return &.{};
        const field = c.ast(p.buffer).as(.expr_struct_field, at.node);
        if (field.shorthand == .yes) return &.{};
        const spot = try c.find(p, @backingInt(field.name)) orelse return &.{};
        if (spot.expanded) return &.{};
        const replacement = c.text(f.replacement);
        const edits = try l.keep.alloc(Edit, 1);
        edits[0] = .{ .file = spot.file, .start = spot.offset, .end = spot.offset + spot.len, .text = replacement };
        const fixes = try l.keep.alloc(Fix, 1);
        fixes[0] = .{
            .name = try fmt.allocPrint(l.keep, "use field `{s}`", .{replacement}),
            .kind = .choice,
            .edits = edits,
        };
        return fixes;
    }

    /// The field of a literal that `f` is about: the one that its type does not have, or the second with its name.
    fn fieldAt(c: *const Crate, f: bodies.stored.Checked.Fault) ?defs.Place {
        var before: u32 = switch (f.code) {
            .not_a_struct_field => 0,
            .duplicate_field => 1,
            else => return null,
        };
        const p = f.origin.place;
        if (p.node == .none) return null;
        const tr = c.ast(p.buffer);
        const fields = switch (tr.tag(p.node)) {
            .expr_struct => tr.as(.expr_struct, p.node).fields,
            .expr_call => tr.as(.expr_call, p.node).args,
            else => return null,
        };
        for (tr.list(fields)) |node| {
            if (tr.tag(node) != .expr_struct_field) continue;
            const at: defs.Place = .{ .buffer = p.buffer, .node = node };
            if (c.symbol(p, tr.as(.expr_struct_field, node).name) != f.name or !c.active(at)) continue;
            if (before == 0) return at;
            before -= 1;
        }
        return null;
    }

    fn regression(l: *Lane, d: Def, call: S, index: u32, law: bool) ![]const Fix {
        if (call.len == 0 or l.q.kind(d) != .fn_ or l.q.kind(l.q.parent(d) orelse return &.{}) != .module) return &.{};
        const c = l.q.db.crates.forReport(d.crate);
        const place = c.column(d, .place);
        const view = c.view(place.buffer);
        if (view.tokens.origin != .file) return &.{};
        const f = l.q.node(d).item_fn;
        if (f.flags.is_unsafe or f.flags.suspends() or f.flags.variadic) return &.{};
        const end = view.mate(@backingInt(c.ast(place.buffer).token(f.body)));
        const last = try c.find(place, end) orelse return &.{};
        if (last.expanded) return &.{};
        const pos = last.offset + last.len;
        const text = try fmt.allocPrint(l.keep, "\n\n#[test]\nfn {s}_contract_{d}() {{\n    {s}{s}{s};\n}}", .{
            l.q.text(l.q.name(d)),               index,
            if (law) "assert!(" else "let _ = ", call,
            if (law) ")" else "",
        });
        const edits = try l.keep.alloc(Edit, 1);
        edits[0] = .{ .file = last.file, .start = pos, .end = pos, .text = text };
        const fixes = try l.keep.alloc(Fix, 1);
        fixes[0] = .{ .name = "keep the failing call as a test", .kind = .choice, .edits = edits, .regression = true };
        return fixes;
    }

    fn laws(l: *Lane, d: Def) !void {
        if (l.q.kind(d) != .impl) return;
        const c = l.q.db.crates.forReport(d.crate);
        _ = l.scratch.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
        const scratch = l.scratch.allocator();
        for (try @import("flow/contracts.zig").obligations(scratch, scratch, l.ts, &l.q, d)) |obligation| {
            const f = obligation.finding;
            if (f.evidence()) |e| if (e != .broken) continue;
            const code: typed_tree.Code = if (f.call.len == 0) .unproved else .counterexample;
            try l.faults.append(l.keep, .{
                .cause = .{ .typed = code },
                .state = code.state(),
                .reason = if (f.call.len == 0)
                    try fmt.allocPrint(
                        l.keep,
                        "could not evaluate trait law {s}",
                        .{l.q.text(l.q.name(obligation.declaration))},
                    )
                else
                    try fmt.allocPrint(l.keep, "trait law fails for {s}", .{f.call}),
                .at = .{ .crate = c, .place = c.column(d, .place) },
            });
        }
    }

    fn body(l: *Lane, d: Def) !void {
        const c = l.q.db.crates.forReport(d.crate);
        l.q.current = d.owner();
        _ = l.scratch.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
        var cost: Cost = .{};
        defer {
            l.typed_ns += cost.body_ns;
            l.flow_ns += cost.flow_ns;
        }
        switch (try check.body(l.scratch.allocator(), l.ts, &l.q, &l.cache, d, l.depth, &cost)) {
            .ok => {
                const before = l.faults.items.len;
                var watched = true;
                for (cost.findings) |finding| {
                    if (finding.state() == .proven) continue;
                    if (finding.law) {
                        // A trait declares the predicate. Each impl supplies its domain.
                        if (l.q.parent(d)) |parent| if (l.q.kind(parent) == .trait) continue;
                        if (finding.evidence()) |e| if (e != .broken) continue;
                    }
                    const code: typed_tree.Code = if (finding.call.len == 0) .unproved else .counterexample;
                    const open = code == .unproved and !finding.law;
                    watched = watched and open;
                    try l.faults.append(l.keep, .{
                        .watched = open,
                        .cause = .{ .typed = code },
                        .fixes = try l.regression(d, finding.call, finding.index, finding.law),
                        .state = code.state(),
                        .reason = if (finding.call.len == 0)
                            try fmt.allocPrint(
                                l.keep,
                                "not proved, {d} inputs tried, so the program checks it at every exit",
                                .{finding.tried},
                            )
                        else
                            try fmt.allocPrint(l.keep, "{s} fails for {s}", .{
                                if (finding.law) "law" else "postcondition",
                                finding.call,
                            }),
                        .at = .{
                            .crate = c,
                            .place = finding.origin.place,
                            .token = @backingInt(finding.origin.token),
                        },
                    });
                }
                if (l.faults.items.len == before) l.checked += 1 else if (watched) l.watched += 1;
            },
            .typed => |fs| {
                try l.in_body.append(l.keep, d);
                for (fs) |f| if (f.body != d) try l.in_body.append(l.keep, f.body);
                for (fs) |f| try l.faults.append(l.keep, .{
                    .cause = .{ .typed = f.code },
                    .fixes = if (f.code == .end_error)
                        try l.endFix(d, f.left)
                    else if (f.replacement != .empty)
                        try l.fieldFix(c, f)
                    else
                        &.{},
                    .state = f.code.state(),
                    .codes = try typedCodes(l.keep, f.code),
                    .reason = if (f.code == .literal_panic) l.q.text(f.name) else @tagName(f.code),
                    .at = if (fieldAt(c, f)) |at| .{
                        .crate = c,
                        .place = at,
                        .token = @backingInt(c.ast(at.buffer).as(.expr_struct_field, at.node).name),
                    } else .{ .crate = c, .place = f.origin.place, .token = @backingInt(f.origin.token) },
                    .implied_by = if (f.implied_by == Def.none) null else .{
                        .crate = l.q.db.crates.forReport(f.implied_by.crate),
                        .place = l.q.db.crates.forReport(f.implied_by.crate).column(f.implied_by, .place),
                    },
                    .left = f.left,
                    .record_hint = f.record_hint,
                    .right = if (f.code == .ambiguous_method and f.name != .empty and !f.member)
                        l.q.text(f.name)
                    else
                        f.right,
                    .field = if (f.member) l.q.text(f.name) else "",
                    .wrapper = f.wrapper,
                    .copy = if (f.capture != null and c.options.edition == .blaze2027)
                        try flows.cloneInfo(l.scratch.allocator(), l.ts, &l.q, &l.cache, d, f.capture.?, f.origin)
                    else
                        null,
                });
            },
            .flow => |f| {
                try l.in_body.append(l.keep, d);
                try l.faults.append(l.keep, .{
                    .cause = .{ .flow = f.code },
                    .field = try l.candidates(c, f),
                    .copy = f.copy,
                    .state = f.code.state(),
                    .codes = try flowCodes(l.keep, f.code),
                    .left = if (f.code == .head_temporary)
                        try headText(l.keep, c, f.origin)
                    else if (providerFault(f))
                        try l.provider(c, f.related, f.through)
                    else
                        "",
                    .right = if (f.lengths) |pair|
                        try lengthGuard(l.keep, c, f.origin, .{ pair.left, pair.right })
                    else if (f.code == .index_may_be_outside)
                        try indexGuard(l.keep, c, f.origin)
                    else if (providerFault(f))
                        try l.provider(c, f.taken, f.moved_name)
                    else
                        "",
                    .through = if (f.through == .empty) "" else l.q.text(f.through),
                    .look_param = f.look_param,
                    .operation = f.operation,
                    .limit = if (f.code == .arithmetic_may_overflow or
                        f.code == .divisor_may_be_zero or
                        f.code == .index_may_be_outside)
                    blk: {
                        var text: ArrayList(u8) = .empty;
                        try @import("items/effects.zig").describeLimit(
                            &l.q,
                            d,
                            @import("effect.zig").bit(.panic),
                            &text,
                            l.keep,
                        );
                        break :blk text.items;
                    } else "",
                    .related = if (f.related) |at|
                        .{ .crate = c, .place = at.place, .token = @backingInt(at.token) }
                    else
                        null,
                    .reason = @tagName(f.code),
                    .at = .{ .crate = c, .place = f.origin.place, .token = @backingInt(f.origin.token) },
                });
            },
        }
    }
};
const check = @This();

/// The condition that a caller has to test. A side that is no simple name is called by its position.
fn lengthGuard(a: A, c: *const Crate, o: defs.Origin, pair: [2]u32) !S {
    const tree = c.ast(o.place.buffer);
    const n = o.place.node;
    var sides: [2]S = .{ "left", "right" };
    if (n != .none) {
        for (pair, &sides) |pos, *name| {
            var arg = switch (tree.get(n)) {
                .expr_call => |x| if (pos < x.args.len) tree.list(x.args)[pos] else continue,
                .expr_method => |x| if (pos == 0)
                    x.receiver
                else if (pos <= x.args.len)
                    tree.list(x.args)[pos - 1]
                else
                    continue,
                else => continue,
            };
            if (tree.tag(arg) == .expr_mode) arg = tree.as(.expr_mode, arg).value;
            if (tree.tag(arg) == .expr_path) {
                const token = @backingInt(tree.token(arg));
                name.* = try builtin.stringify(a, c.view(o.place.buffer), token, token + 1);
            } else {
                const text = try headText(a, c, .{
                    .place = .{ .buffer = o.place.buffer, .node = arg },
                    .token = tree.token(arg),
                });
                if (text.len != 0) name.* = text;
            }
        }
    }
    return fmt.allocPrint(a, "{s}.len() == {s}.len()", .{ sides[0], sides[1] });
}

/// Only repeat simple names in a guard. Evaluating a call twice could change the index.
fn indexGuard(a: A, c: *const Crate, o: defs.Origin) !S {
    const tree = c.ast(o.place.buffer);
    const n = o.place.node;
    if (n == .none or tree.tag(n) != .expr_index) return "";
    const x = tree.as(.expr_index, n);
    const v = c.view(o.place.buffer);
    if (tree.tag(x.value) != .expr_path or tree.tag(x.index) != .expr_path) return "";
    const base_token = @backingInt(tree.token(x.value));
    const at = @backingInt(tree.token(x.index));
    if (at != base_token + 2 or v.tokens.tags[at + 1] != .r_bracket) return "";
    const stringify = builtin.stringify;
    return fmt.allocPrint(a, "{s} < {s}.len()", .{
        try stringify(a, v, at, at + 1),
        try stringify(a, v, base_token, base_token + 1),
    });
}

/// A call and every projection on it start at the same token. Stop at the
/// call's own closing delimiter, before the part that the arm needs.
fn headText(a: A, c: *const Crate, o: defs.Origin) !S {
    const tree = c.ast(o.place.buffer);
    const n = o.place.node;
    if (n == .none) return "";
    const v = c.view(o.place.buffer);
    const first = @backingInt(tree.token(n));
    const tag = tree.tag(n);
    var i = first;
    var skip: usize = 0;
    if (tag == .expr_method) {
        i = @backingInt(tree.as(.expr_method, n).name) + 1;
    } else if (tag == .expr_call) {
        var callee = tree.as(.expr_call, n).callee;
        while (tree.tag(callee) == .expr_call) {
            skip += 1;
            callee = tree.as(.expr_call, callee).callee;
        }
        if (tree.tag(callee) == .expr_method) {
            i = @backingInt(tree.as(.expr_method, callee).name) + 1;
            skip += 1;
        } else if (tree.tag(callee) == .expr_paren) {
            skip += 1;
        } else if (tree.tag(callee) != .expr_path) return "";
    } else if (tag != .expr_struct and tag != .block and tag != .expr_tuple and tag != .expr_array) return "";
    const brace = tag == .expr_struct or tag == .block;
    var angles: usize = 0;
    while (i < v.tokens.tags.len) : (i += 1) {
        const t = v.tokens.tags[i];
        if (t == .lt) angles += 1;
        if (t == .gt) angles -|= 1;
        if (t == .shr) angles -|= 2;
        if (t != .l_paren and t != .l_brace and t != .l_bracket) continue;
        const end = v.mate(i);
        if (end <= i) return "";
        if (angles == 0 and
            (if (brace) t == .l_brace else if (tag == .expr_array) t == .l_bracket else t == .l_paren))
        {
            if (skip == 0) return builtin.stringify(a, v, first, end + 1);
            skip -= 1;
        }
        i = end;
    }
    return "";
}

/// Called now and then while bodies are checked, with those checked since the last time, which are all that their
/// crates have. No question runs then.
pub const Pause = struct {
    of: *anyopaque,
    call: *const fn (*anyopaque, []const Def) void,

    /// The lanes wait for each other at a pause, which costs little beside this many bodies.
    const bodies_between = 2048;

    /// Where the crate ends in which the next pause is due. `defs` go crate by crate.
    fn after(defs_: []const Def, start: usize) usize {
        var end = @min(defs_.len, start + bodies_between);
        while (end < defs_.len and defs_[end].crate == defs_[end - 1].crate) end += 1;
        return end;
    }
};

const Shared = struct {
    db: *Database,
    lanes: []Lane,
    defs: []const Def,
    /// By crate number.
    refused: []std.atomic.Value(bool),

    /// Asks one question about a definition, and records what it read if it found nothing.
    fn one(s: *Shared, lane: usize, i: usize, comptime ask: reads.Ask) void {
        const l = &s.lanes[lane];
        if (l.out_of_memory) return;
        const d = s.defs[i];
        const before = l.q.faults.items.len;
        const faults = l.faults.items.len;
        const record = l.q.reads;
        if (record) |r| r.open();
        switch (ask) {
            .answer => l.q.answer(d) catch |err| l.guard(d, err),
            .rule => {
                inline for (rules) |pass| {
                    if (!l.out_of_memory) pass(&l.q, d) catch |err| l.guard(d, err);
                }
                if (!l.out_of_memory and l.q.faults.items.len == before and l.faults.items.len == faults)
                    l.laws(d) catch |err| l.guard(d, err);
            },
            .body => l.body(d) catch |err| l.guard(d, err),
        }
        const from = if (record) |r| r.close() else reads.Ref.none;
        if (l.out_of_memory) return;
        if (l.q.faults.items.len != before or l.faults.items.len != faults) {
            return s.refused[d.crate].store(true, .monotonic);
        }
        if (record) |r| r.unit(d, ask, from);
    }

    fn answer(s: *Shared, lane: usize, i: usize) void {
        s.one(lane, i, .answer);
    }

    fn rule(s: *Shared, lane: usize, i: usize) void {
        s.one(lane, i, .rule);
    }

    fn typed(s: *Shared, lane: usize, i: usize) void {
        s.one(lane, i, .body);
    }
};

/// Every fault of `roots`, which are in build order. The library below them is not checked. A crate with a name that
/// does not resolve is not checked further, nor is one that uses it: what followed would only repeat it. `depth` is `.graph`
/// when code is made next. With `past`, only what reads something that changed since the last check is asked again. The
/// report is the same.
pub fn program(
    a: A,
    backing: A,
    db: *Database,
    roots: []const Root,
    team: Team,
    past: ?*reuse.Past,
    depth: Depth,
    pause: ?Pause,
) !Report {
    return either(a, backing, db, roots, team, past, null, depth, pause);
}

/// The same report for a program that found nothing wrong before an edit of bodies.
pub fn edited(
    a: A,
    backing: A,
    db: *Database,
    roots: []const Root,
    team: Team,
    edit: reuse.Edit,
    depth: Depth,
) !Report {
    return either(a, backing, db, roots, team, null, edit, depth, null);
}

/// Like `edited`, also recording the updated facts and read lanes of re-checked answers in `past` for downstream reuse.
pub fn editedWith(
    a: A,
    backing: A,
    db: *Database,
    roots: []const Root,
    team: Team,
    edit: reuse.Edit,
    depth: Depth,
    past: *reuse.Past,
) !Report {
    return either(a, backing, db, roots, team, past, edit, depth, null);
}

/// What a check of `db` that found nothing leaves to `edited`, and `report` is what it said. Null when it did not
/// compare or keep anything.
pub fn base(a: A, backing: A, db: *const Database, past: *const reuse.Past, report: *const Report) !?reuse.Base {
    var out = try reuse.Base.of(a, backing, past) orelse return null;
    const lower = db.base.?.definitions.len;
    var asked: std.DynamicBitSetUnmanaged = try .initEmpty(backing, out.names.len * 4);
    defer asked.deinit(backing);
    out.asked(&asked);
    var rest: ArrayList(u32) = .empty;
    for (db.definitions[lower..], 0..) |d, i| {
        if (d == Def.none) continue;
        const has = hasBody(db.crates.unkept[d.crate], d, db.crates.unkept[d.crate].row(d).kind);
        out.bodies += @intFromBool(has);
        for ([_]reads.Ask{ .answer, .rule, .body }) |ask| {
            const what = i * 4 + @backingInt(ask);
            if ((ask != .body or has) and !asked.isSet(what)) try rest.append(a, @intCast(what));
        }
    }
    out.rest = rest.items;
    out.below = report.bodies - out.bodies;
    return out;
}

/// Shared with edition upgrades. Delete tokens separately to keep comments.
pub fn countRangeFix(a: A, c: *const Crate, place: defs.Place) ![]const Fix {
    const first = c.countPrefix(place) orelse return &.{};
    if (c.sources()[@backingInt(place.buffer)].from != .file) return &.{};
    var edits: [2]Edit = undefined;
    for (&edits, 0..) |*edit, i| {
        const spot = try c.find(place, first + @as(u32, @intCast(i))) orelse return &.{};
        if (spot.expanded) return &.{};
        edit.* = .{ .file = spot.file, .start = spot.offset, .end = spot.offset + spot.len, .text = "" };
    }
    const fixes = try a.alloc(Fix, 1);
    fixes[0] = .{ .name = "write the count range directly", .kind = .sure, .edits = try a.dupe(Edit, &edits) };
    return fixes;
}

/// Offer a trial only for syntax whose two tokens are unambiguous. In
/// particular an async block could be a task or a delayed computation.
fn waitingFix(a: A, c: *const Crate, f: defs.Fault) ![]const Fix {
    const src = &c.sources()[@backingInt(f.place.buffer)];
    const i = @backingInt(f.token);
    if (src.from != .file or i >= src.tokens.tags.len or src.tokens.editionAt(i) != .blaze2027) return &.{};
    const tags = src.tokens.tags;
    if (f.place.node != .none and src.tree.tag(f.place.node) == .ty_pattern) return countRangeFix(a, c, f.place);
    const function = tags[i] == .kw_async and i + 1 < tags.len and tags[i + 1] == .kw_fn;
    const call = tags[i] == .kw_await and i > 0 and tags[i - 1] == .dot;
    if (!function and !call) return &.{};
    const spot = try c.find(f.place, i) orelse return &.{};
    if (spot.expanded or spot.len != 5) return &.{};
    const edits = try a.alloc(Edit, if (call) 2 else 1);
    if (call) {
        // A comment between the dot and keyword belongs to the caller.
        const dot = try c.find(f.place, i - 1) orelse return &.{};
        if (dot.expanded or dot.len != 1 or dot.offset >= spot.offset) return &.{};
        edits[0] = .{ .file = dot.file, .start = dot.offset, .end = dot.offset + dot.len, .text = "" };
    }
    edits[edits.len - 1] = .{ .file = spot.file, .start = spot.offset, .end = spot.offset + spot.len, .text = "" };
    const fixes = try a.alloc(Fix, 1);
    fixes[0] = .{ .name = if (call) "call directly" else "use an ordinary function", .kind = .choice, .edits = edits };
    return fixes;
}

/// Which definitions have a fault that the report shows. A constant that has no value because of one that stands in it
/// says nothing new, and neither does an item about a fault that its body shows. The body around a constant can give it
/// its type, so one without a name fails too where another in that body does.
const Repeats = struct {
    q: *Database.Worker,
    in_body: IdMap(Def, void) = .empty,
    /// Those with a fault at the item.
    at_item: IdMap(Def, void) = .empty,
    /// Those that are cut because of one of the others. The report shows that one. If it stands around the cut, it can
    /// come from the cut and has to stay, so such a cut is not here.
    cut: IdMap(Def, void) = .empty,

    /// All lanes are done.
    fn init(a: A, lanes: []Lane) A.Error!Repeats {
        var r: Repeats = .{ .q = &lanes[0].q };
        for (lanes) |*lane| {
            for (lane.in_body.items) |d| try r.in_body.put(a, d, {});
            for (lane.faults.items) |f| if (f.cause == .item) try r.at_item.put(a, f.def, {});
        }
        for (lanes) |*lane| {
            for (lane.faults.items) |f| {
                if (f.cause != .cut or !r.shows(f.from) or f.from == f.def or encloses(r.q, f.from, f.def)) continue;
                try r.cut.put(a, f.def, {});
            }
        }
        return r;
    }

    fn shows(r: Repeats, d: Def) bool {
        return r.in_body.contains(d) or r.at_item.contains(d);
    }

    fn told(r: Repeats, f: Fault) bool {
        if (f.from == Def.none) return false;
        if (f.from == f.def) return r.in_body.contains(f.def);
        return (r.shows(f.from) or r.cut.contains(f.from)) and encloses(r.q, nearestNamed(r.q, f.def), f.from);
    }
};

fn either(
    a: A,
    backing: A,
    db: *Database,
    roots: []const Root,
    team: Team,
    past: ?*reuse.Past,
    edit: ?reuse.Edit,
    depth: Depth,
    pause: ?Pause,
) !Report {
    var out: ArrayList(Fault) = .empty;
    const states = try a.alloc(
        struct { root: bool = false, whole: bool = true, open: bool = true, lost: bool = false },
        db.offsets.len,
    );
    @memset(states, .{});
    var targets: ArrayList(Def) = .empty;
    var all: ArrayList(Def) = .empty;
    var total: usize = 0;
    var known: usize = 0;
    // Of an edited program, its own bodies, and those in crates that are not open.
    var own: usize = 0;
    var closed: usize = 0;
    for (roots) |root| {
        const c = root.crate;
        const state = &states[@backingInt(c.options.id)];
        state.* = .{ .root = true, .whole = root.whole, .lost = c.lost };
        if (!root.whole) try out.append(a, .{
            .cause = .script,
            .state = .gap,
            .reason = "build script output",
            .left = root.why,
            .at = .{ .crate = c, .place = .{ .buffer = @fromBackingInt(0), .node = .none } },
        });
        for (c.options.deps) |dep| {
            const below = states[@backingInt(dep.crate.options.id)];
            state.whole = state.whole and below.whole;
            state.open = state.open and below.open;
            state.lost = state.lost or below.lost;
        }
        for (c.faults()) |problem| {
            if (problem.code.state() == .gap) {
                state.whole = false;
            }
        }
        for (c.faults()) |problem| {
            state.open = false;
            // As rustc, which stops there: names are missing because their file is.
            if (state.lost and (problem.code != .syntax or !c.lost)) continue;
            // Only this crate's script can supply its env! values. Its refusal is already reported.
            if (!root.whole and problem.code == .missing_env) continue;
            try out.append(a, .{
                .cause = .{ .names = problem.code },
                .fixes = if (problem.code == .syntax and
                    (mem.startsWith(u8, problem.text, "write record") or
                        mem.startsWith(u8, problem.text, "write `type ")))
                blk: {
                    const src = &c.sources()[@backingInt(problem.place.buffer)];
                    if (src.from != .file) break :blk &.{};
                    break :blk try recordFix(a, &src.tokens, src.from.file, false);
                } else if (problem.code == .syntax) try waitingFix(a, c, problem) else &.{},
                .state = problem.code.state(),
                .codes = if (problem.choices) |choices| switch (choices) {
                    .type_name => &.{412},
                    .value => &.{425},
                    .prefix => &.{433},
                    .macro => &.{},
                } else if (problem.first != null) &.{428} else nameCodes(problem.code),
                .right = if (problem.choices != null) problem.text else "",
                .reason = if (problem.word.len != 0)
                    problem.word
                else if (problem.text.len != 0)
                    problem.text
                else
                    @tagName(problem.code),
                .at = .{ .crate = c, .place = problem.place, .token = @backingInt(problem.token) },
                .related = if (problem.first) |definition|
                    .{ .crate = c, .place = c.column(definition, .place) }
                else
                    null,
                .certain = state.whole and problem.code.state() == .wrong,
            });
        }
        if (state.open and c.resolved != c.total) return error.UnreportedPath;
        if (edit != null) {
            if (!state.whole) return error.GapInEditedProgram;
            if (!state.open) {
                for (db.definitions[db.offsets[@backingInt(c.options.id)]..][0..c.rows.len]) |definition| {
                    closed += @intFromBool(definition != Def.none and
                        hasBody(c, definition, c.column(definition, .kind)));
                }
            }
            continue;
        }
        for (c.rows.items(.kind), 0..) |kind, i| {
            const definition = try Def.init(c.options.id, @intCast(i));
            const has = hasBody(c, definition, kind);
            total += @intFromBool(has);
            if (root.known) {
                known += @intFromBool(has);
                continue;
            }
            if (!state.open) continue;
            try all.append(a, definition);
            if (has) try targets.append(a, definition);
        }
    }
    const clean = try a.alloc(bool, roots.len);
    for (roots, clean) |root, *yes| {
        const state = states[@backingInt(root.crate.options.id)];
        yes.* = state.whole and state.open;
    }
    if (edit) |change| {
        known = change.base.below;
        own = change.base.bodies;
        for (change.added) |definition| {
            own += @intFromBool(hasBody(
                db.crates.unkept[definition.crate],
                definition,
                db.crates.unkept[definition.crate].column(definition, .kind),
            ));
        }
        for (change.gone) |definition| {
            own -= @intFromBool(hasBody(
                db.crates.unkept[definition.crate],
                definition,
                db.crates.unkept[definition.crate].column(definition, .kind),
            ));
        }
        total = known + own;
    } else if (all.items.len == 0 and (past == null or past.?.also == null)) {
        return .{ .faults = out.items, .bodies = total, .checked = known, .clean = clean, .runs = clean };
    }
    const refused = try a.alloc(std.atomic.Value(bool), db.offsets.len);
    @memset(refused, .init(false));
    // What is missing in a crate that is not open could be the reason for anything.
    const all_open = for (states) |state| {
        if (!state.open) break false;
    } else true;
    const keeping = past != null and (all_open or past.?.also != null);
    db.replays = keeping or edit != null;
    defer db.replays = false;
    const lanes = try a.alloc(Lane, team.size());
    var ready: usize = 0;
    defer for (lanes[0..ready]) |*lane| {
        bodies.stored.release(&lane.q);
        lane.local.deinit();
        lane.scratch.deinit();
        lane.tables.deinit();
    };
    for (lanes, 0..) |*lane, i| {
        // Lanes allocate at the same time, so each has an arena of its own in the session's.
        const keep = try a.create(@import("../fast/arena.zig"));
        keep.* = .init(a);
        lane.* = .{
            .q = db.worker(keep.allocator(), @intCast(i)),
            .keep = keep.allocator(),
            .scratch = .init(backing),
            .tables = .init(backing),
            .depth = depth,
        };
        lane.q.query_scratch = backing;
        if (keeping) {
            lane.reads = .{
                .a = lane.keep,
                .offsets = db.offsets,
                .below = if (db.base) |b| b.definitions.len else 0,
                .width = reuse.width,
            };
            lane.q.reads = &lane.reads;
        }
        try lane.local.init(backing);
        lane.ts = .{ .global = db.types.global, .local = &lane.local };
        ready += 1;
    }
    var shared: Shared = .{ .db = db, .lanes = lanes, .defs = all.items, .refused = refused };
    // One impl that nobody can place hides what is wrong everywhere. Those of a crate that is not open say nothing new,
    // and no crate that is asked stands above it.
    var open: ArrayList(Def) = .empty;
    for (db.definitions[if (db.base) |b| b.definitions.len else 0..]) |definition| {
        if (definition != Def.none and states[definition.crate].open) try open.append(a, definition);
    }
    lanes[0].q.buildIndexOf(open.items) catch |err| {
        if (err == error.OutOfMemory) return err;
        try lanes[0].queries();
        if (lanes[0].faults.items.len == 0) return err;
    };
    // What the index refused can be missing anywhere.
    const indexed = db.indexed and lanes[0].q.faults.items.len == 0;
    const workers = try a.alloc(*Database.Worker, lanes.len);
    for (workers, lanes) |*w, *lane| w.* = &lane.q;
    var kept: ?reuse.Reuse = if (keeping and indexed and all_open and edit == null)
        try .start(a, backing, db, past.?, team)
    else
        null;
    if (kept) |*past_answers| {
        try past_answers.verify(workers, team);
        past.?.facts = past_answers.facts;
        past.?.world = past_answers.key;
    }
    var edited_reuse: ?reuse.Reuse = null;
    const left: ?[3][]const Def = if (edit) |change| blk: {
        var past_answers: reuse.Reuse = try .after(a, backing, db, change);
        var asked = try past_answers.left(change, workers, team);
        const fact_parts = @import("facts.zig").parts;
        for (change.gone) |definition| {
            const pos = past_answers.facts.position(definition).?;
            change.base.names[pos] = 0;
            @memset(change.base.digests[pos * fact_parts ..][0..fact_parts], 0);
        }
        edited_reuse = past_answers;
        for (&asked, [_]reads.Ask{ .answer, .rule, .body }) |*list, ask| {
            var some: ArrayList(Def) = .empty;
            for (list.*) |definition| if (states[definition.crate].open) try some.append(a, definition);
            for (change.added) |definition| {
                const c = db.crates.unkept[definition.crate];
                if (states[definition.crate].open and
                    (ask != .body or hasBody(c, definition, c.column(definition, .kind))))
                {
                    try some.append(a, definition);
                }
            }
            list.* = some.items;
        }
        break :blk asked;
    } else null;
    if (kept != null or left != null) {
        // Whoever asks again hears of what went wrong here.
        db.told.clearRetainingCapacity();
        for (lanes) |*lane| lane.q.faults.clearRetainingCapacity();
    }
    var report: Report = .{ .bodies = total, .checked = known, .clean = clean };
    inline for (.{
        reads.Ask.answer,
        reads.Ask.rule,
        reads.Ask.body,
    }, .{ Shared.answer, Shared.rule, Shared.typed }) |ask, func| {
        const every: []const Def = if (ask == .body) targets.items else all.items;
        shared.defs = if (left) |x| x[@backingInt(ask)] else if (kept) |*past_answers| blk: {
            var some: ArrayList(Def) = .empty;
            for (every) |definition| if (!past_answers.stands(definition, ask)) try some.append(a, definition);
            past.?.counts.asked[@backingInt(ask)] = some.items.len;
            break :blk some.items;
        } else every;
        if (ask == .body) report.checked += (if (edit != null) own - closed else every.len) - shared.defs.len;
        // Only bodies ask a lane's solver. Filling its large tables costs more than an edit's few bodies.
        if (ask == .body) {
            for (lanes) |*lane| {
                const wide = shared.defs.len > 64 * lanes.len;
                if (wide) lane.cache.wide = try .create(lane.tables.allocator());
                if (keeping) lane.cache.sources = try .create(lane.tables.allocator(), if (wide) .wide else .small);
            }
        }
        const whole = shared.defs;
        defer shared.defs = whole;
        var start: usize = 0;
        while (start != whole.len and (ask != .rule or db.indexed)) {
            const end = if (ask == .body and pause != null) Pause.after(whole, start) else whole.len;
            shared.defs = whole[start..end];
            team.each(shared.defs.len, &shared, func);
            // No pause, reuse or later pass should observe an incomplete batch.
            for (lanes) |*lane| if (lane.out_of_memory) return error.OutOfMemory;
            if (end != whole.len) pause.?.call(pause.?.of, shared.defs);
            start = end;
        }
    }
    if (past) |p| {
        if (p.also) |also| {
            const heard = try a.alloc(usize, lanes.len);
            for (heard, lanes) |*n, *lane| n.* = lane.q.faults.items.len;
            if (kept == null) {
                lanes[0].q.buildWholeIndex() catch |err| if (err == error.OutOfMemory) return err;
                if (keeping) {
                    kept = try .start(a, backing, db, p, team);
                    // Each question of the check was asked again.
                    kept.?.old.units = &.{};
                    try kept.?.verify(workers, team);
                    p.facts = kept.?.facts;
                    p.world = kept.?.key;
                }
            }
            try also.run(
                also.of,
                db,
                if (kept) |*past_answers| .{ .reuse = past_answers, .reads = &lanes[0].reads } else null,
            );
            // The check says nothing about what another one asked.
            for (heard, lanes) |n, *lane| lane.q.faults.shrinkRetainingCapacity(n);
        }
    }
    if (kept) |*past_answers| {
        const all_reads = try a.alloc(*const reads.Reads, lanes.len);
        for (all_reads, lanes) |*to, *lane| {
            lane.reads.finish();
            lane.q.reads = null;
            to.* = &lane.reads;
        }
        if (all_open and indexed) {
            if (past.?.shared) |seed| {
                past.?.shared_left = try past_answers.saveShared(a, all_reads, workers, team, seed);
            }
        }
        past.?.left = try past_answers.save(a, all_reads, workers, team);
        past.?.bodies = shared.defs;
        past.?.lanes = all_reads;
        past.?.counts.compared = past_answers.compared;
    } else if (edited_reuse) |*past_answers| {
        if (keeping and indexed and all_open) {
            const all_reads = try a.alloc(*const reads.Reads, lanes.len);
            for (all_reads, lanes) |*to, *lane| {
                lane.reads.finish();
                lane.q.reads = null;
                to.* = &lane.reads;
            }
            past.?.facts = past_answers.facts;
            past.?.lanes = all_reads;
        }
    }
    for (lanes) |*lane| try lane.queries();
    const repeats: Repeats = try .init(a, lanes);
    var told: std.StringHashMapUnmanaged(void) = .empty;
    const Spot = struct { crate: u32, buffer: u32, node: u32 };
    var spots: IdMap(Spot, void) = .empty;
    var cuts: ArrayList(Fault) = .empty;
    const unsettled = try a.alloc(bool, db.offsets.len);
    @memset(unsettled, false);
    for (lanes) |*lane| {
        report.checked += lane.checked;
        report.watched += lane.watched;
        report.typed_ns += lane.typed_ns;
        report.flow_ns += lane.flow_ns;
        for (lane.faults.items) |problem| {
            const site = problem.at.?;
            if (problem.cause == .item) {
                if (repeats.told(problem)) continue;
                // A body that two lanes read gives its reason to both.
                const key = try fmt.allocPrint(a, "{d} {d} {d} {s}", .{
                    site.crate.options.id,
                    site.place.buffer,
                    site.place.node,
                    problem.reason,
                });
                if ((try told.getOrPut(a, key)).found_existing) continue;
            }
            if (problem.watched) {
                unsettled[@backingInt(site.crate.options.id)] = true;
            } else {
                refused[@backingInt(site.crate.options.id)].store(true, .monotonic);
            }
            if (problem.cause == .cut) {
                try cuts.append(a, problem);
                continue;
            }
            try spots.put(
                a,
                .{
                    .crate = @backingInt(site.crate.options.id),
                    .buffer = @backingInt(site.place.buffer),
                    .node = @backingInt(site.place.node),
                },
                {},
            );
            var fault = problem;
            const crate = states[@backingInt(site.crate.options.id)];
            fault.certain = problem.state == .wrong and crate.root and crate.whole and switch (problem.cause) {
                .names, .typed, .flow => true,
                // Without a number it can be a rule of our own that broke.
                .item => problem.codes.len != 0,
                .script, .failed, .cut => false,
            };
            try out.append(a, fault);
        }
    }
    for (cuts.items) |problem| {
        const location = problem.at.?;
        if (!(try spots.getOrPut(a, .{
            .crate = @backingInt(location.crate.options.id),
            .buffer = @backingInt(location.place.buffer),
            .node = @backingInt(location.place.node),
        })).found_existing) {
            try out.append(a, problem);
        }
    }
    const running = try a.alloc(bool, roots.len);
    for (roots, clean, running) |root, *yes, *runs| {
        const c = @backingInt(root.crate.options.id);
        runs.* = yes.* and indexed and !refused[c].load(.monotonic);
        yes.* = runs.* and !unsettled[c];
    }
    report.runs = running;
    report.faults = out.items;
    return report;
}

/// Item queries write rustc's code in the reason, unless a body they need gave it: see `Within`.
fn numbered(a: A, reason: S) A.Error![]const u16 {
    if (reason.len < 5 or reason[0] != 'E' or (reason.len > 5 and std.ascii.isAlphanumeric(reason[5]))) return &.{};
    const n = fmt.parseUnsigned(u16, reason[1..5], 10) catch return &.{};
    return a.dupe(u16, &.{n});
}

fn nameCodes(code: defs.Code) []const u16 {
    return switch (code) {
        .syntax,
        .unresolved_macro,
        .no_rule_matched,
        .recursion_limit,
        .invalid_attribute,
        .compile_error,
        .missing_library,
        .missing_env,
        .gap,
        => &.{},
        .unresolved_import => &.{ 432, 433, 463 },
        .unresolved_path, .unresolved_unstable => &.{
            261,
            405,
            408,
            411,
            412,
            416,
            423,
            424,
            425,
            426,
            433,
            531,
            532,
            573,
            574,
            576,
        },
        .outer_parameter => &.{401},
        .outer_label => &.{767},
        .outer_local => &.{434},
        .constant_local => &.{435},
        .shadowed => &.{530},
        .no_module => &.{577},
        .unrelated_module => &.{742},
        .dependent_parameter => &.{770},
        .module_arguments => &.{109},
        .needless_visibility => &.{449},
        .parameter_pattern => &.{ 130, 561, 642 },
        .dotted_range => &.{783},
        .malformed_attribute => &.{539},
        .attribute_arguments => &.{565},
        .attribute_count => &.{805},
        .attribute_twice => &.{538},
        .attribute_alignment => &.{589},
        .attribute_reason => &.{452},
        .attribute_since => &.{542},
        .attribute_feature => &.{546},
        .lifetime_name => &.{ 262, 637 },
        .ambiguous => &.{659},
        .private => &.{ 603, 616, 624, 364, 365 },
        .duplicate => &.{ 428, 403, 415, 416, 252, 254, 255, 259, 260, 496 },
        .missing_file => &.{583},
        .refused_file => &.{},
        .feature_gate => &.{658},
    };
}

fn typedCodes(a: A, code: typed_tree.Code) A.Error![]const u16 {
    return switch (code) {
        .gap, .other, .member_escapes, .opaque_parameters => &.{},
        else => a.dupe(u16, &.{@backingInt(code)}),
    };
}

fn flowCodes(a: A, code: FlowCode) A.Error![]const u16 {
    return switch (code) {
        .lifetime => &.{ lifetime, 521, 621, 700, 310, 309 },
        else => a.dupe(u16, &.{@backingInt(code)}),
    };
}

test "rust.check a fault of an item has the number that its reason starts with" {
    const t = testing;
    for ([_]struct { S, []const u16 }{
        .{ "E0204", &.{204} },        .{ "E0072: Item", &.{72} }, .{ "mismatched_types u8", &.{} },
        .{ "GapOpenInstance", &.{} }, .{ "other", &.{} },         .{ "E02045", &.{} },
    }) |case| {
        const got = try numbered(t.allocator, case[0]);
        defer t.allocator.free(got);
        try t.expectEqualSlices(u16, case[1], got);
    }
}

test "rust.check a repeated body fault keeps its code, type and evaluation context" {
    const Kept = @import("state.zig").Kept;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try @import("session.zig").Session.init(a, &.{});
    var db = try session.queries(1);
    var q = db.worker(a, 0);
    const d = Def.fromRaw(0);
    const left = "K<\"a while evaluating b\">";
    for ([_]struct { BodyCode, S, S, []const S }{
        .{ .{ .typed = .mismatched_types }, "", "", &.{} },
        .{ .{ .typed = .integer_out_of_range }, "u8", "", &.{} },
        .{ .{ .typed = .mismatched_types }, "&mut i64", "`X`", &.{"X"} },
        .{ .{ .typed = .mismatched_types }, left, "`X`", &.{"X"} },
        .{ .{ .typed = .no_method }, "&str", "`f` while evaluating `X`", &.{ "f", "X" } },
        .{ .{ .typed = .no_method }, "", "`f`", &.{"f"} },
        .{ .{ .flow = .mismatched }, "", "", &.{} },
        .{ .{ .flow = .moved }, "", "`two`", &.{"two"} },
    }) |case| {
        const code, const ty_text, const context, const calls = case;
        var kept = switch (code) {
            inline else => |c| try Kept.inBody(&q, d, c, ty_text),
        };
        for (calls) |name| kept = try kept.during(&q, a, name);
        try testing.expectEqual(error.Reported, q.repeat(d, kept));
        const found = q.behind(error.Reported).?.kept();
        try testing.expectEqualDeep(
            Within{ .code = code, .left = ty_text, .evaluated = context },
            Within.read(&q, found.within).?,
        );
    }
    for ([_]S{ "moved", "bound lifetimes of a trait", "E0204" }) |reason| {
        try testing.expectEqual(error.Reported, q.fail(d, reason));
        try testing.expectEqual(null, q.behind(error.Reported).?.within);
    }
}

test "rust.check a check pauses only where a crate ends" {
    const t = testing;
    var defs_: [3 * Pause.bodies_between]Def = undefined;
    // The first ends early, the second goes past the place where a pause is due, and the last two are small.
    const ends = [_]usize{ 5, Pause.bodies_between + 9, Pause.bodies_between + 12, defs_.len };
    var crate: u32 = 0;
    for (&defs_, 0..) |*d, i| {
        crate += @intFromBool(i == ends[crate]);
        d.* = try .init(@fromBackingInt(crate), @intCast(i));
    }
    try t.expectEqual(ends[1], Pause.after(&defs_, 0));
    try t.expectEqual(ends[3], Pause.after(&defs_, ends[1]));
    try t.expectEqual(3, Pause.after(defs_[0..3], 0));
}

fn checkUnderPressure(backing: A) !void {
    // Rebuild the session each time so interning and cached queries cannot
    // remove an allocation from the next replay. Scratch uses backing directly.
    var arena = heap.ArenaAllocator.init(backing);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try @import("session.zig").Session.init(a, &.{});
    const input = struct {
        fn read(_: A, _: S) !S {
            return @import("mono/mod.zig").fixture_items ++
                \\#[lang="copy"] trait Copy {}
                \\#[lang="drop"] trait Drop {}
                \\struct Point { x: i32 }
                \\fn choose(p: Point, b: bool) -> i32 { if b { p.x } else { 0 } }
            ;
        }
    };
    const c = try session.add(.{
        .symbols = session.symbols,
        .id = @fromBackingInt(0),
        .name = "small",
        .file = "small.rs",
        .read = input.read,
        .edition = .rust2024,
    });
    var db = try session.queries(1);
    var q = db.worker(a, 0);
    try testing.expect(q.failed(db.definitions[0], error.OutOfMemory) == error.OutOfMemory);
    try testing.expectEqual(0, q.faults.items.len);
    const report = try program(a, backing, &db, &.{.{ .crate = c }}, .{}, null, .flow, null);
    try testing.expectEqual(0, report.status());
    try testing.expectEqual(1, report.checked);
}

test "rust.check allocation failure through names, types, bodies and flow" {
    try testing.checkAllAllocationFailures(testing.allocator, checkUnderPressure, .{});
}
