test {
    _ = @import("../scratch.zig");
    _ = tt;
    _ = imports;
    _ = modules;
    _ = @import("cfg.zig");
    _ = @import("transcribe.zig");
    _ = @import("builtin.zig");
    _ = @import("format.zig");
}

const std = @import("std");
const ids = @import("../ids.zig");
const paths = @import("../paths.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("defs.zig");
const tt = @import("tt.zig");
const imports = @import("imports.zig");
const discovery_mod = @import("found.zig");
const modules = @import("modules.zig");
const files_mod = @import("files.zig");
const attrs_mod = @import("attrs.zig");
const builtin = @import("builtin.zig");
const proc_mod = @import("proc.zig");
const entry = @import("../syntax/entry.zig");
const Lane = @import("../scratch.zig").Lane;
const exact = @import("../scratch.zig").exact;
const Tokens = @import("../syntax/tokens.zig").Tokens;
const A = std.mem.Allocator;
const Def = ids.Def;
const Place = defs.Place;
const Symbol = ids.Symbol;
const Str = []const u8;
pub const Symbols = tt.Symbols;
const collect = @import("collect.zig");
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
pub const Dependency = struct { name: Str, crate: *const Crate };
pub const Proc = struct {
    call: Place,
    tokens: Tokens,
    /// Non-null for additive derive outputs. Symbols belong to this session.
    derive_helpers: ?[]const Symbol = null,
};
pub const Printed = struct {
    dir: Str,
    /// Empty leaves the path below `dir`.
    as: Str,

    pub fn file(p: Printed, a: A, path: Str) !Str {
        const below = paths.below(p.dir, path) orelse return path;
        const rest = try paths.slashed(a, below);
        if (p.as.len == 0) return rest;
        defer a.free(rest);
        return mem.concat(a, u8, &.{ p.as, "/", rest });
    }
};

/// All that a crate is given beside its text. `settings.zig` splits it into what the later stages read, which is in the
/// key of what they answer, and what only the expansion reads.
pub const Options = struct {
    symbols: *Symbols,
    file: Str,
    name: Str,
    id: ids.Crate,
    read: modules.Read,
    /// The text of `file`, when nobody shall read it.
    source: ?Str = null,
    edition: ids.Edition,
    /// Requested by blaze check --rust-version. Does not change cfg(version).
    rust_version: ?[3]u16 = null,
    limit: @import("../effect.zig").PackageLimit = .{},
    /// It is to run, so it needs a `main`.
    program: bool = false,
    proc_macro_target: bool = false,
    /// For declarations of another system's macros, whether each writer used Blaze, in registration order.
    face_writers: ?[]const bool = null,
    /// What `file!()` and `Location` print for a file below a directory. Null prints the path as it was read.
    printed: ?Printed = null,
    deps: []const Dependency = &.{},
    prelude: ?Def = null,
    libraries: []const *const Crate = &.{},
    /// Built with `--test`: its `main` runs its tests.
    harness: bool = false,
    /// Threads that read and parse this crate's files ahead of its walk.
    queue: ?*files_mod.Queue = null,
    unit: u32 = 0,
    cfg: @import("cfg.zig").Set = .{},
    env: []const builtin.Env = &.{},
    overflowing: @import("../package/model.zig").Overflowing = .wrong,
    /// Unpacked from a registry's archive. A program can hold a package under test and the published copy of the same
    /// version, which a dev-dependency needs, and their types differ.
    published: bool = false,
    outputs: []const Proc = &.{},
    /// The system libraries that its build script wanted and that are not here: the crate can be checked, not linked.
    without: []const Str = &.{},
    /// What its build script asked to be linked, and where to look, as it wrote them.
    links: []const Str = &.{},
    link_dirs: []const Str = &.{},
    /// Without one, a call of a procedural macro stays a gap.
    expander: ?proc_mod.Expander = null,
    /// Shared by the crates one thread builds in turn. A crate without one makes its own in its arena.
    lane: ?*Lane = null,
    /// A later check can replace bodies here; see `splice.zig`.
    again: bool = false,
    /// Where the text of its files is found once the crate is built: here, or by reading the file again.
    shown: enum { kept, read } = .kept,
};
const Item = struct { name: Symbol, def: Def };

pub const Lack = struct { crate: Str, library: Str };

/// The system libraries that `roots` and all that they depend on would need to be linked and that are not here. Each
/// is named once, with the crate nearest to it.
pub fn without(a: A, roots: []const *const Crate) ![]const Lack {
    const Walk = struct {
        a: A,
        seen: std.AutoHashMapUnmanaged(*const Crate, void) = .empty,
        found: std.StringArrayHashMapUnmanaged(Str) = .empty,

        fn visit(w: *@This(), c: *const Crate) !void {
            if ((try w.seen.getOrPut(w.a, c)).found_existing) return;
            for (c.options.deps) |dep| try w.visit(dep.crate);
            for (c.unkeyed.without) |library| {
                const slot = try w.found.getOrPut(w.a, library);
                if (!slot.found_existing) slot.value_ptr.* = c.options.name;
            }
        }
    };
    var w: Walk = .{ .a = a };
    for (roots) |c| try w.visit(c);
    const out = try a.alloc(Lack, w.found.count());
    for (out, w.found.keys(), w.found.values()) |*to, library, crate| to.* = .{ .crate = crate, .library = library };
    return out;
}

const Map = @import("../map.zig").Map;
const List = std.ArrayList;
const Slice = struct { start: usize = 0, len: usize = 0 };
const Key = struct { owner: Def, name: Symbol };
const Text = @import("text.zig").Text;
const Sparse = @import("../../store/sparse.zig").Sparse;

pub const Spot = struct {
    file: Str,
    text: *const Text,
    offset: u32,
    /// Bytes of the token there.
    len: usize,
    expanded: bool,

    pub fn line(s: Spot) u32 {
        return s.text.line(s.offset);
    }
};

/// A test by the path that a filter knows. `how` is all that its attributes ask of the harness, but for places.
pub const Case = struct { path: []const u8, how: []const u8, ignored: bool };

/// `staged_api`: the crate is the standard library. `generic_const_exprs`: what a constant inside a type knows.
/// The other two: what a header says beyond its words, which blaze-2027 always has.
const meanings = [_][]const u8{ "staged_api", "generic_const_exprs", "blaze_implied_bounds", "blaze_anon_params" };

pub const Crate = struct {
    pub const unsaved = .{ "scratch", "work", "files", "reader", "raw", "splice" };
    /// Other crates point to it.
    pub const pointed = .{"table"};
    a: A,
    /// Both are valid only while the crate is being built.
    scratch: *@import("../scratch.zig").Scratch,
    work: A,
    files: *files_mod.Files,
    options: @import("settings.zig").Settings,
    /// Only for the stage that expands. No key has it, and `settings.zig` says who else may read it.
    unkeyed: @import("settings.zig").Unkeyed,
    symbols: *Symbols,
    table: imports.Table,
    discovery: ?*discovery_mod.Cache = null,
    found_paths: Map(Place, Str) = .empty,
    /// Some type here is `blaze::linear` or `blaze::must_handle`.
    obligations: bool = false,
    /// An active Rust attribute asks for a lint error we cannot yet report.
    unchecked_lints: bool = false,
    /// It declares `blaze_code_of`, which reads the bodies of closures when instances are made.
    quotes: bool = false,
    bytes: usize = 0,
    /// One of its files has no tree, so what else it seems to lack says nothing.
    lost: bool = false,
    /// Names the text of the files that macros read inside another macro's arguments. No buffer shows that text.
    included: [32]u8 = @splat(0),
    /// Files whose very text an `include` macro gave.
    raw: List(Str) = .empty,
    total: usize = 0,
    resolved: usize = 0,
    buffers: List(defs.Source) = .empty,
    /// Of each buffer: where the other end of each delimiter is.
    mates: List(@FieldType(tt.View, "mates")) = .empty,
    /// Of the buffers that were read from a file, by the crate or by `include!`.
    texts: Map(ids.Buffer, Text) = .empty,
    rows: std.MultiArrayList(defs.Row) = .empty,
    /// Without `places` once the crate is built: those are in `written`. Most definitions share one.
    metadata: List(*attrs_mod.Attrs) = .empty,
    written: Sparse(u32) = .{},
    writings: []const []const Place = &.{},
    langs: List(Item) = .empty,
    diagnostics: List(Item) = .empty,
    given_traits: List(Def) = .empty,
    issues: List(defs.Fault) = .empty,
    builtins: builtin.State = .{},
    direct: Map(ids.Span, Def) = .empty,
    /// The `main` that runs the tests.
    harness: Def = .none,
    /// What it runs, by path.
    tests: []const Def = &.{},
    /// Beside `tests`.
    cases: []const Case = &.{},
    outputs: Map(Place, Place) = .empty,
    /// The keys of `outputs`. Nearly every node is asked about, and hardly any has one.
    called: defs.Inactive = .empty,
    /// The attributes of an item that a macro replaced and that had derives, with every `cfg_attr` replaced by what it
    /// gave.
    replaced: Map(Place, []const Place) = .empty,
    provided: Map(Place, *const Proc) = .empty,
    /// By file: what `line!()` and `column!()` in it gave.
    lines: Map(ids.Buffer, List(Line)) = .empty,
    inactive: defs.Inactive = .empty,
    params: Map(Key, Def) = .empty,
    owners: defs.Places = .{},
    edges: []Def = &.{},
    ranges: []Slice = &.{},
    traits: Map(Def, []const Def) = .empty,
    /// By crate number: the crates whose definitions this one can name.
    foreign: List(?*const Crate) = .empty,
    /// Which of `foreign` a program of this crate holds: not what a crate of procedural macros uses to run.
    loaded: List(bool) = .empty,
    /// A call in it changed what the macros of a crate remember, so the answer of each call can follow from those
    /// before it.
    remembered: bool = false,
    /// It has procedural macros, so a crate that uses it gets nothing else of it.
    procedural: bool = false,
    matchers: Map(Arm, @import("match.zig").Matcher) = .empty,
    emitted: @import("builtin/scope.zig").Emitted = .{},
    /// Where the walk that expands macros now is, for the macros that a builtin expands in its own arguments.
    reader: @import("builtin/scope.zig").Reader = .items,
    eager_discovery: bool = false,
    current: Snapshot = .{},
    /// What `sites` is to a definition, for each item that has none, and for the end of each module that is no block
    /// and of each impl. Only for a crate that `options.again` keeps.
    stops: Map(Place, Snapshot) = .empty,
    /// The items that their attributes left out, so that nobody read them. For a crate that is read `again`.
    left: List(Place) = .empty,
    ends: Map(Def, Snapshot) = .empty,
    frames: List(Frame) = .empty,
    sites: List(Snapshot) = .empty,
    history: Map(Key, List(Change)) = .empty,
    contexts: List(ids.Mark) = .empty,
    /// The invocation and context of each variable named by a token, also after a body edit.
    variables: List(Tokens.Origin) = .empty,
    /// Valid only while the crate is being built.
    macros: proc_mod.State = .{},
    /// While the body of a function is replaced in a crate that is done.
    splice: ?*@import("splice.zig").Splice = null,

    /// The token of the file where the call or test stands, and its number.
    pub const Line = struct {
        token: u32,
        what: What,
        is: u32,
        pub const What = enum { line, column, harness_line, harness_column };
    };
    const plain: attrs_mod.Attrs = .{};
    pub const Snapshot = struct { end: usize = 0, parent: ?usize = null };
    const Frame = struct { start: usize, caller: Snapshot };
    pub const Arm = struct { def: Def, at: u32 };
    const Change = struct { revision: usize, def: ?Def };

    /// Has no definition. It stands for a number that a session does not use.
    pub fn empty(a: A, symbols: *Symbols) !Crate {
        const o: Options = .{
            .symbols = symbols,
            .file = "",
            .name = "",
            .id = @fromBackingInt(0),
            .read = unread,
            .edition = .rust2015,
        };
        return .{
            .a = a,
            .scratch = undefined,
            .work = a,
            .files = undefined,
            .options = try .of(a, o),
            .unkeyed = .of(o),
            .symbols = symbols,
            .table = undefined,
        };
    }

    /// The crate's own module. An empty crate has none.
    pub fn rootModule(c: *const Crate) ?Def {
        return if (c.rows.len == 0) null else c.table.root;
    }

    fn unread(_: A, _: Str) anyerror!Str {
        return error.NoSource;
    }

    /// Whether something in the crate follows from where the tokens of this file stand. Not for one from an image,
    /// where nobody knows it.
    pub fn placed(c: *const Crate, file: ids.Buffer) bool {
        return c.lines.contains(file) or c.texts.getPtr(file).?.placed.?.load(.monotonic);
    }

    /// Makes what `other` declares readable, and its impls count here.
    pub fn borrow(c: *Crate, other: *const Crate) !void {
        try c.know(other);
        if (other.procedural) return;
        for (other.loaded.items, 0..) |yes, i| c.loaded.items[i] = c.loaded.items[i] or yes;
        c.loaded.items[@backingInt(other.options.id)] = true;
    }

    /// As for rustc, a dependency counts only once a path names it: a test sees no impl of a dev-dependency that
    /// only another test uses.
    fn know(c: *Crate, other: *const Crate) !void {
        if (other.symbols != c.symbols or other.options.id == c.options.id) return error.InvalidDependency;
        const id = @backingInt(other.options.id);
        if (id < c.foreign.items.len) {
            if (c.foreign.items[id]) |prev| {
                if (prev != other) return error.InvalidDependency;
                return;
            }
        }
        const len = @max(id + 1, c.foreign.items.len, other.foreign.items.len);
        try c.foreign.appendNTimes(c.a, null, len - c.foreign.items.len);
        try c.loaded.appendNTimes(c.a, false, len - c.loaded.items.len);
        c.foreign.items[id] = other;
        for (other.foreign.items, c.foreign.items[0..other.foreign.items.len]) |x, *to| {
            if (x) |crate| {
                to.* = crate;
            }
        }
        try c.table.borrow(&other.table);
    }

    /// Whether the impls of `other` count here: it is this crate, one that it uses, or a library.
    pub fn sees(c: *const Crate, other: ids.Crate) bool {
        if (c.loads(other)) return true;
        for (c.options.libraries) |lib| if (lib.options.id == other) return true;
        return false;
    }

    /// Only probing a trait outside the loaded crates can draw in an
    /// unmentioned dependency. Ordinary goals keep their original viewer.
    pub fn seesForTrait(c: *const Crate, other: ids.Crate) bool {
        if (c.sees(other)) return true;
        for (c.options.deps) |dep| {
            if (!dep.crate.procedural and dep.crate.loads(other)) return true;
        }
        return false;
    }

    /// Whether rustc would load the crate of `d` here. One session holds the crates of many programs, and their
    /// impls for `[T]` or `str` are all in one index: a crate without `alloc` has no `to_vec`.
    pub fn links(c: *const Crate, d: Def) bool {
        return c.loads(d.owner());
    }

    pub fn loads(c: *const Crate, other: ids.Crate) bool {
        const i = @backingInt(other);
        return other == c.options.id or (i < c.loaded.items.len and c.loaded.items[i]);
    }

    pub fn externalCrate(c: *Crate, name: Symbol) !?Def {
        if (name == c.table.self_kw) return c.table.root;
        if (try c.table.@"extern"(name)) |root| return root;
        for (c.options.libraries) |lib| {
            if (lib.column(lib.table.root, .name) != name) continue;
            try c.borrow(lib);
            return lib.table.root;
        }
        return null;
    }

    pub fn mark(c: *Crate, boundary: Def, name: Symbol, d: ?Def) !void {
        const e = try c.history.getOrPut(c.work, .{ .owner = boundary, .name = name });
        if (!e.found_existing) e.value_ptr.* = .empty;
        c.current.end += 1;
        try e.value_ptr.append(c.work, .{ .revision = c.current.end, .def = d });
    }

    pub fn textual(c: *const Crate, owner: Def, name: Symbol) ?Def {
        var pos = owner;
        var scope_id = c.scope(owner);
        while (scope_id != c.table.root) {
            if (c.column(scope_id, .name) == .empty) {
                if (c.previous(scope_id, pos, name)) |d| return d;
                pos = c.column(scope_id, .parent);
            }
            scope_id = c.scope(c.column(scope_id, .parent));
        }
        return c.previous(.none, pos, name);
    }

    fn previous(c: *const Crate, boundary: Def, pos: Def, name: Symbol) ?Def {
        const site = c.sites.items[pos.index];
        return c.emitted.lookup(c, c.scope(pos), name, site, c.atSite(boundary, name, site));
    }

    pub fn reopen(c: *Crate, caller: Snapshot) !void {
        const frame = c.frames.items.len;
        try c.frames.append(c.work, .{ .start = c.current.end, .caller = caller });
        c.current.parent = frame;
    }

    pub fn atSite(c: *const Crate, boundary: Def, name: Symbol, site: Snapshot) ?Def {
        const events = (c.history.get(.{ .owner = boundary, .name = name }) orelse return null).items;
        var cursor = site;
        while (true) {
            var lo: usize = 0;
            var hi = events.len;
            while (lo < hi) {
                const mid = lo + (hi - lo) / 2;
                if (events[mid].revision <= cursor.end) lo = mid + 1 else hi = mid;
            }
            if (lo == 0) return null;
            const latest = events[lo - 1];
            const frame = c.frames.items[cursor.parent orelse return latest.def];
            if (latest.revision > frame.start) return latest.def;
            cursor = frame.caller;
        }
    }

    pub fn home(c: *const Crate, d: Def) *const Crate {
        return if (d.owner() == c.options.id) c else c.foreign.items[d.crate].?;
    }

    pub fn count(c: *const Crate) usize {
        return c.rows.len;
    }

    pub fn row(c: *const Crate, d: Def) defs.Row {
        return c.home(d).rows.get(d.index);
    }

    /// One field of the row, without a copy of the rest.
    pub inline fn column(
        c: *const Crate,
        d: Def,
        comptime field: std.meta.FieldEnum(defs.Row),
    ) @FieldType(defs.Row, @tagName(field)) {
        return c.home(d).rows.items(field)[d.index];
    }

    pub fn children(c: *const Crate, d: Def) []const Def {
        const h = c.home(d);
        const r = h.ranges[d.index];
        return h.edges[r.start..][0..r.len];
    }

    pub fn attrs(c: *const Crate, d: Def) []const Place {
        const h = c.home(d);
        return if (h.written.get(d.index)) |i| h.writings[i] else h.metadata.items[d.index].places;
    }

    pub fn askedOf(c: *const Crate, d: Def) attrs_mod.AskedSet {
        return c.home(d).metadata.items[d.index].asked;
    }

    pub fn gated(c: *const Crate, item: Def) bool {
        return c.needs(item) != null;
    }

    /// Everything in our language may change, so a `.bl` crate names no feature: it may use whatever a feature allows.
    /// What changes the meaning of code that is right without it belongs to the form of the crate and is still named.
    pub fn enables(c: *const Crate, feature: Symbol) bool {
        if (c.options.edition.isBlaze() or paths.isBlazeFile(c.options.file)) {
            const name = c.text(feature);
            for (meanings) |m| {
                if (mem.eql(u8, name, m)) break;
            } else return true;
        }
        return mem.findScalar(Symbol, c.metadata.items[0].features.items, feature) != null;
    }

    /// The feature that this crate must enable to use the item, and has not.
    pub fn needs(c: *const Crate, item: Def) ?Symbol {
        if (item.owner() == c.options.id) return null;
        const feature = c.unstable(item) orelse return null;
        return if (c.enables(feature)) null else feature;
    }

    /// The feature that the item is behind, enabled or not.
    pub fn unstable(c: *const Crate, item: Def) ?Symbol {
        return switch (c.stability(item)) {
            .unstable => |feature| feature,
            else => null,
        };
    }

    pub fn stability(c: *const Crate, item: Def) attrs_mod.Stability {
        const h = c.home(item);
        var d = item;
        while (d != Def.none) : (d = h.column(d, .parent)) {
            const declared = h.metadata.items[d.index].stability;
            if (declared != .inherited) return declared;
        }
        return .inherited;
    }

    pub fn sources(c: *const Crate) []const defs.Source {
        return c.buffers.items;
    }

    pub fn view(c: *const Crate, b: ids.Buffer) tt.View {
        return .{
            .tokens = c.buffers.items[@backingInt(b)].tokens,
            .symbols = c.symbols,
            .buffer = b,
            .mates = c.mates.items[@backingInt(b)],
        };
    }

    pub fn ast(c: *const Crate, b: ids.Buffer) *const tree.Tree {
        return &c.sources()[@backingInt(b)].tree;
    }

    pub fn itemEnd(c: *const Crate, scratch: A, p: Place) !u32 {
        return (try @import("extent.zig").of(scratch, c.ast(p.buffer), c.view(p.buffer), p.node)).end;
    }

    pub fn symbol(c: *const Crate, p: Place, t: tree.Token) Symbol {
        return c.view(p.buffer).tokens.text.at(@backingInt(t));
    }

    pub fn intern(c: *const Crate, s: Str) !Symbol {
        return try c.symbols.intern(s);
    }

    pub fn text(c: *const Crate, s: Symbol) Str {
        return c.symbols.get(s);
    }

    pub fn langItems(c: *const Crate) []const Item {
        return c.langs.items;
    }

    pub fn diagnosticItems(c: *const Crate) []const Item {
        return c.diagnostics.items;
    }

    /// The nearest include supplies the file, but all calls count toward the recursion limit.
    pub fn enclosingFile(
        c: *const Crate,
        buffer: ids.Buffer,
    ) error{ExpansionTraceOrder}!struct { file: Str, depth: u32 } {
        var at = buffer;
        var before = c.sources().len;
        var included: ?Str = null;
        var depth: u32 = 0;
        while (@backingInt(at) < before) {
            before = @backingInt(at);
            switch (c.sources()[before].from) {
                .file => |file| return .{ .file = included orelse file, .depth = depth },
                .call => |call| {
                    if (included == null) {
                        if (c.texts.getPtr(at)) |text_| included = text_.file;
                    }
                    depth += 1;
                    at = call.buffer;
                },
            }
        }
        return error.ExpansionTraceOrder;
    }

    /// Where a person wrote a token. An argument of a macro is at its own place, and what a macro
    /// adds is at its call, which another macro can have added in turn.
    /// `added`: the walk reached a call, so the token stands at that call.
    pub const Whence = struct { at: ids.Span, added: bool };

    pub fn whence(
        c: *const Crate,
        buffer: ids.Buffer,
        token: u32,
    ) error{ InvalidOffset, ExpansionTraceOrder }!Whence {
        var at: ids.Span = .{ .buffer = buffer, .token = token };
        var added = false;
        var before: usize = std.math.maxInt(usize);
        while (true) {
            // A macro can call itself as deep as `recursion_limit` says. Each buffer comes from an older one, so this
            // ends.
            if (@backingInt(at.buffer) >= before) return error.ExpansionTraceOrder;
            before = @backingInt(at.buffer);
            if (@backingInt(at.buffer) >= c.sources().len) return error.InvalidOffset;
            const src = &c.sources()[@backingInt(at.buffer)];
            if (src.from != .call or c.texts.contains(at.buffer)) return .{ .at = at, .added = added };
            if (src.tokens.origin.len()) |n| {
                if (at.token >= n) return error.InvalidOffset;
                const o = src.tokens.origin.at(at.token);
                if (o.followsSpan() and o.span.olderThan(at.buffer)) {
                    if (o.provenance == .invocation) added = true;
                    at = o.span;
                    continue;
                }
            }
            added = true;
            const site = src.from.call;
            at = .{ .buffer = site.buffer, .token = @backingInt(c.ast(site.buffer).token(site.node)) };
        }
    }

    /// The location of a macro input, or null when it stands at the call.
    pub fn findOrigin(c: *const Crate, o: Tokens.Origin) !?Spot {
        if (!o.followsSpan()) return null;
        var spot = try c.find(.{ .buffer = o.span.buffer, .node = .none }, o.span.token) orelse return null;
        if (o.provenance == .invocation) spot.expanded = true;
        return spot;
    }

    /// Where a person finds `place`, or its token `first`.
    pub fn find(c: *const Crate, place: Place, first: ?u32) !?Spot {
        const token = first orelse
            if (place.node != .none) @backingInt(c.ast(place.buffer).token(place.node)) else return null;
        const found = c.whence(place.buffer, token) catch |err| return if (err == error.InvalidOffset) null else err;
        const at = found.at;
        const src = &c.sources()[@backingInt(at.buffer)];
        const written = c.texts.getPtr(at.buffer) orelse return null;
        const starts = src.tokens.starts orelse return null;
        if (at.token >= starts.len() or starts.at(at.token) >= written.len) return null;
        return .{
            .file = written.file,
            .text = written,
            .offset = starts.at(at.token),
            .len = c.view(at.buffer).word(at.token).len,
            .expanded = found.added,
        };
    }

    pub fn faults(c: *const Crate) []const defs.Fault {
        return c.issues.items;
    }

    pub fn proc(c: *const Crate, p: Place) ?Tokens {
        return (c.provided.get(p) orelse return null).tokens;
    }

    /// Whether `#[cfg]` keeps the node. A macro called as an element or as the
    /// last expression of a block is gone when what it gives is.
    pub fn active(c: *const Crate, p: Place) bool {
        var at = p;
        while (true) {
            if (c.inactive.contains(at)) return false;
            if (at.node == .none) return true;
            const written = c.ast(at.buffer);
            switch (written.tag(at.node)) {
                .expr_macro, .expr_text => at = c.output(at) orelse return true,
                inline .expr_attrs, .stmt_expr => |tag| at.node = written.as(tag, at.node).value,
                // What a macro was given as `$e:expr` keeps its `#[cfg]`. Written parentheses hide it.
                .expr_paren => {
                    if (c.view(at.buffer).tokens.tags[@backingInt(written.token(at.node))] != .open_none) return true;
                    at.node = written.as(.expr_paren, at.node).value;
                },
                else => return true,
            }
        }
    }

    pub fn output(c: *const Crate, p: Place) ?Place {
        return if (c.called.contains(p)) c.outputs.get(p) else null;
    }

    pub fn expansion(c: *const Crate, p: Place) ?ids.Buffer {
        return (c.output(p) orelse return null).buffer;
    }

    pub fn lookup(c: *const Crate, m: Def, ns: defs.Namespace, s: Symbol) ?defs.Res {
        return c.table.lookup(m, ns, s);
    }

    pub fn path(c: *const Crate, p: Place) ?defs.Partial {
        return c.owners.path(p) orelse c.table.imported(p);
    }

    /// The two removable tokens in a count refinement. Resolve before
    /// deciding, even when a user has named a parameter or alias usize.
    pub fn countPrefix(c: *const Crate, p: Place) ?u32 {
        const tr = c.ast(p.buffer);
        if (p.node == .none or tr.tag(p.node) != .ty_pattern) return null;
        const x = tr.as(.ty_pattern, p.node);
        if (x.ty == .none or x.pat == .none or tr.tag(x.ty) != .ty_path or tr.tag(x.pat) != .pat_range) return null;
        const first = @backingInt(tr.token(x.ty));
        const lower_token = @backingInt(tr.token(x.pat));
        if (lower_token != first + 2) return null;
        const tokens = &c.sources()[@backingInt(p.buffer)].tokens;
        if (tokens.tags[lower_token] != .int_lit or tokens.tags[lower_token + 1] == .dot_dot_dot) return null;
        const base = tr.as(.ty_path, x.ty).path;
        const found = c.path(.{ .buffer = p.buffer, .node = base }) orelse return null;
        if (found.unresolved != 0 or found.res != .prim or found.res.prim != .usize) return null;
        return first;
    }

    /// The type aliases whose `impl Trait` the item at `p` gives a value, as `#[define_opaque]` says.
    pub fn definesOpaque(c: *const Crate, p: Place) []const Def {
        return c.builtins.attributes.opaque_defs.get(p) orelse &.{};
    }

    /// The items that give the `impl Trait` of `alias` a value.
    pub fn opaqueOwners(c: *const Crate, alias: Def) []const Def {
        return (c.builtins.attributes.opaque_owners.get(alias) orelse return &.{}).items;
    }

    pub fn traitsInScope(c: *const Crate, p: Place) []const Def {
        return c.traits.get(c.scopeAt(p) orelse return &.{}) orelse &.{};
    }

    /// The module, or block with items, whose names the item or block at `p` sees.
    pub fn scopeAt(c: *const Crate, p: Place) ?Def {
        return c.scope(c.owners.get(p) orelse return null);
    }

    pub fn macroPathRefused(c: *Crate, p: Place, path_node: tree.Index, d: Def, attribute: bool) !bool {
        const t = c.ast(p.buffer);
        const parts = t.list(t.as(.path, path_node).segments);
        const token = t.token(parts[parts.len - 1]);
        return c.macroRefused(p, c.view(p.buffer), @backingInt(token), d, attribute);
    }

    fn standardMacro(c: *const Crate, d: Def) bool {
        for (c.options.libraries) |lib| {
            if (lib.options.id == d.owner()) {
                inline for (.{ "core", "alloc", "std" }) |name| if (mem.eql(u8, lib.options.name, name)) return true;
            }
        }
        return false;
    }

    /// A captured argument can be emitted more than once. Diagnose its written name once.
    pub fn macroRefused(c: *Crate, p: Place, v: tt.View, token: u32, target: ?Def, attribute: bool) !bool {
        if (!@import("../edition.zig").enabled(.no_user_macros, v.tokens.editionAt(token))) return false;
        if (target) |d| if (c.standardMacro(d)) return false;
        const span = v.origin(token).span;
        if ((try c.macros.refused.getOrPut(c.work, span)).found_existing) return true;
        const message: Str = if (target == null)
            "blaze-2027 has no user macros. Use a generic function for a value, inline for with reflection for fields, or a comptime function for a table."
        else if (attribute)
            "blaze-2027 has no user macros. Use fn main() for an entry point or #[test] for a plain test. Wrap other attributes and derives in a Rust-edition crate."
        else
            "blaze-2027 has no user macros. Use a function, a tagged generic type or a typed literal. For formatting, pass the allocator and core::format_args!(...) to a function. For comparisons, use core::assert_eq! or core::assert_ne!.";
        // Nested eager expansion has no syntax tree. A captured name still points to its input.
        const site: tree.Token = if (span.buffer == p.buffer)
            @fromBackingInt(span.token)
        else if (v.tokens.tags.ptr == c.view(p.buffer).tokens.tags.ptr)
            @fromBackingInt(token)
        else
            c.ast(p.buffer).token(p.node);
        try c.issues.append(c.a, .{ .place = p, .token = site, .code = .compile_error, .text = message });
        return true;
    }

    pub fn fault(c: *Crate, p: Place, code: defs.Code, msg: Str) !void {
        try c.issues.append(c.a, .{ .place = p, .token = c.ast(p.buffer).token(p.node), .code = code, .text = msg });
    }

    /// Refuse the predicates that a `cfg` at `p` asked without the feature for them.
    pub fn gate(c: *Crate, p: Place, asked: *const @import("cfg.zig").Needs) !void {
        var each = @constCast(asked).iterator();
        while (each.next()) |x| {
            const token: tree.Token = @fromBackingInt(x.value.*);
            const name = @tagName(x.key);
            const feature = try c.symbols.intern(name);
            if (c.enables(feature) or @import("stability.zig").allowed(c, p, token, feature)) continue;
            // An item's attributes can be read more than once.
            for (c.issues.items) |f| {
                if (f.code == .feature_gate and std.meta.eql(f.place, p) and f.token == token) break;
            } else try c.issues.append(c.a, .{ .place = p, .token = token, .code = .feature_gate, .text = name });
        }
    }

    pub fn record(c: *Crate, p: Place, r: defs.Partial) !void {
        const old = try c.owners.record(c.work, p, c.ast(p.buffer).len(), r);
        const tag = c.ast(p.buffer).tag(p.node);
        if (tag == .path or tag == .use_tree) {
            if (old == null) c.total += 1 else if (old.?.res != .err) c.resolved -= 1;
            if (r.res != .err) c.resolved += 1;
        }
    }

    pub fn scope(c: *const Crate, d: Def) Def {
        const rows = c.home(d).rows;
        const kinds = rows.items(.kind);
        const parents = rows.items(.parent);
        var cur = d;
        while (kinds[cur.index] != .module) cur = parents[cur.index];
        return cur;
    }

    /// Whether `x` comes after `y`, both of one crate, when it is read from nothing: what stands in no body first, and
    /// then what each body has, in the order of those. An edited body gives its items higher numbers.
    pub fn follows(c: *const Crate, x: Def, y: Def) bool {
        const depth = .{ c.bodiesAround(x), c.bodiesAround(y) };
        if (depth[0] != depth[1]) return depth[0] > depth[1];
        var at = .{ x, y };
        for (0..depth[0]) |_| {
            const next = .{ c.bodyOf(at[0]).?, c.bodyOf(at[1]).? };
            if (next[0] == next[1]) break;
            at = next;
        }
        return at[0].index > at[1].index;
    }

    fn bodiesAround(c: *const Crate, d: Def) usize {
        var n: usize = 0;
        var at = d;
        while (c.bodyOf(at)) |of| : (n += 1) at = of;
        return n;
    }

    /// The definition whose body declares `d`, or what `d` stands in.
    fn bodyOf(c: *const Crate, d: Def) ?Def {
        const h = c.home(d);
        const kinds = h.rows.items(.kind);
        const parents = h.rows.items(.parent);
        const words = h.rows.items(.name);
        var at = d;
        while (kinds[at.index] != .module or words[at.index] != .empty) {
            at = parents[at.index];
            if (at == Def.none) return null;
        }
        // The crate itself.
        if (at.index == 0) return null;
        // Blocks and closures are read with what is around them.
        while (true) : (at = parents[at.index]) switch (kinds[at.index]) {
            .module => if (words[at.index] != .empty) return at,
            .closure, .anon_const, .opaque_type => {},
            else => return at,
        };
    }

    pub fn candidate(c: *const Crate, owner: Def, name: Symbol, ns: defs.Namespace) ?defs.Res {
        return c.candidateThrough(owner, name, ns, &.{});
    }

    fn candidateThrough(c: *const Crate, owner: Def, name: Symbol, ns: defs.Namespace, route: []Def) ?defs.Res {
        const rows = c.home(owner).rows;
        const kinds = rows.items(.kind);
        const parents = rows.items(.parent);
        var d = owner;
        // A body can still name its generics. An item declared inside it cannot.
        while (kinds[d.index] == .module and rows.items(.name)[d.index] == .empty and d != c.table.root) {
            if (c.table.blockBinding(d, ns, name)) {
                return if (c.table.resolveThrough(d, ns, &.{name}, .scope, route)) |r| r.res else null;
            }
            d = parents[d.index];
        }
        while (kinds[d.index] != .module) : (d = parents[d.index]) {
            if (c.params.get(.{ .owner = d, .name = name })) |param| {
                if ((kinds[param.index] == .param_const) == (ns == .values)) return .{ .def = param };
            }
            if (name == @import("../symbols.zig").known("Self") and hasSelf(kinds[d.index]))
                return if (ns == .values) .{ .self_constructor = d } else .{ .self_type = d };
        }
        if (c.table.resolveThrough(d, ns, &.{name}, .scope, route)) |r| return r.res;
        if (ns == .types and !mem.eql(u8, c.text(name), "never")) {
            if (std.meta.stringToEnum(@import("defs.zig").Prim, c.text(name))) |prim| return .{ .prim = prim };
            // The type of no value has a name where `!` separates a value from its errors.
            if (name == @import("../symbols.zig").known("Never") and
                @import("../edition.zig").enabled(.signature, c.options.edition))
            {
                return .{ .prim = .never };
            }
            return defs.integerName(c.text(name));
        }
        return null;
    }

    fn hasSelf(kind: defs.Kind) bool {
        return switch (kind) {
            .trait, .trait_alias, .impl, .struct_, .union_, .enum_ => true,
            else => false,
        };
    }

    /// Whether an item around `owner` has the parameter, which no item inside may name.
    pub fn outerParameter(c: *const Crate, owner: Def, name: Symbol, ns: defs.Namespace) bool {
        const rows = c.home(owner).rows;
        const kinds = rows.items(.kind);
        const parents = rows.items(.parent);
        var d = owner;
        while (d != c.table.root) : (d = parents[d.index]) {
            if (c.params.get(.{ .owner = d, .name = name })) |param| {
                if ((kinds[param.index] == .param_const) == (ns == .values)) return true;
            }
            if (name == @import("../symbols.zig").known("Self") and hasSelf(kinds[d.index])) return true;
        }
        return false;
    }

    /// Whether a function around the item of `owner` binds the name before that item, in a block still open there.
    /// Only a name that means nothing asks.
    fn outerLocal(c: *Crate, owner: Def, name: Symbol) A.Error!bool {
        const rows = c.home(owner).rows;
        const parents = rows.items(.parent);
        const places = rows.items(.place);
        var item = owner;
        while (item != c.table.root) : (item = parents[item.index]) {
            if (!c.isBlock(parents[item.index])) continue;
            var body = parents[item.index];
            while (c.isBlock(body)) body = parents[body.index];
            if (body != c.table.root and try c.binds(places[body.index], places[item.index], name)) return true;
        }
        return false;
    }

    fn isBlock(c: *const Crate, d: Def) bool {
        const r = c.row(d);
        return d != c.table.root and r.kind == .module and r.name == .empty;
    }

    fn binds(c: *Crate, body: Place, item: Place, name: Symbol) A.Error!bool {
        if (body.buffer != item.buffer) return false;
        const t = c.ast(body.buffer);
        const v = c.view(body.buffer);
        const tags = v.tokens.tags;
        const item_tok = @backingInt(t.token(item.node));
        var first = @backingInt(t.token(body.node));
        var root = body.node;
        if (t.tag(body.node) == .item_fn) {
            const f = t.as(.item_fn, body.node);
            if (f.body != .none) {
                const blk_start = @backingInt(t.token(f.body));
                if (item_tok >= blk_start) {
                    if (try paramsBind(c, body.buffer, t, v, f.params, name)) return true;
                    first = blk_start;
                    root = f.body;
                }
            }
        }
        if (item_tok <= first) return false;
        const top = c.scratch.mark();
        defer c.scratch.rewind(top);
        const a = c.scratch.allocator();
        var hits: List(u32) = .empty;
        var i = item_tok;
        var closed: usize = 0;
        while (i > first) {
            i -= 1;
            switch (tags[i]) {
                .eof => break,
                .r_brace => closed += 1,
                .l_brace => closed -|= 1,
                else => if (closed == 0 and v.tokens.text.at(i) == name) try hits.append(a, i),
            }
        }
        if (hits.items.len == 0) return false;
        // Spliced bodies live exclusively in `t.grown`, so skip `t.kept` when `root` was spliced.
        if (t.grown) |g| {
            if (hasPatBindInSlice(t, g.rows.items(.tag), t.kept.tags.len, hits.items)) return true;
        }
        return @backingInt(root) < t.kept.tags.len and hasPatBindInSlice(t, t.kept.tags, 0, hits.items);
    }

    fn paramsBind(
        c: *Crate,
        buffer: ids.Buffer,
        t: *const tree.Tree,
        v: tt.View,
        params: tree.List,
        name: Symbol,
    ) A.Error!bool {
        const list = t.list(params);
        if (list.len == 0) return false;
        const top = c.scratch.mark();
        defer c.scratch.rewind(top);
        const a = c.scratch.allocator();
        var work: List(tree.Index) = .empty;
        for (list) |param| {
            if (t.tag(param) != .param or !c.active(.{ .buffer = buffer, .node = param })) continue;
            const pat = t.as(.param, param).pat;
            if (pat != .none) try work.append(a, pat);
        }
        while (work.pop()) |pat| {
            switch (t.get(pat)) {
                .pat_bind => |x| {
                    if (v.tokens.text.at(@backingInt(x.name)) == name) return true;
                    if (x.sub != .none) try work.append(a, x.sub);
                },
                .pat_field => |x| {
                    if (c.active(.{ .buffer = buffer, .node = pat }) and x.pat != .none) try work.append(a, x.pat);
                },
                inline .pat_ref, .pat_deref, .pat_box, .pat_paren, .pat_guard => |x| {
                    if (x.pat != .none) try work.append(a, x.pat);
                },
                inline .pat_tuple, .pat_slice, .pat_tuple_struct => |x| try work.appendSlice(a, t.list(x.elems)),
                .pat_struct => |x| try work.appendSlice(a, t.list(x.fields)),
                .pat_or => |x| try work.appendSlice(a, t.list(x.alts)),
                else => {},
            }
        }
        return false;
    }

    /// `hits` holds strictly descending token indices where `name` appeared at open brace depth.
    fn hasPatBindInSlice(
        t: *const tree.Tree,
        node_tags: []const tree.Tag,
        base: usize,
        hits: []const u32,
    ) bool {
        debug.assert(hits.len != 0);
        const max_hit = hits[0];
        const min_hit = hits[hits.len - 1];
        debug.assert(max_hit >= min_hit);
        var at: usize = 0;
        while (mem.findScalarPos(tree.Tag, node_tags, at, .pat_bind)) |idx| {
            at = idx + 1;
            const node: tree.Index = @fromBackingInt(@as(u32, @intCast(base + idx)));
            const tok = @backingInt(t.as(.pat_bind, node).name);
            if (tok < min_hit or tok > max_hit) continue;
            if (containsDescending(hits, tok)) return true;
        }
        return false;
    }

    fn containsDescending(hits: []const u32, target: u32) bool {
        var lo: usize = 0;
        var hi: usize = hits.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            const v = hits[mid];
            if (v == target) return true;
            if (v > target) lo = mid + 1 else hi = mid;
        }
        return false;
    }

    /// Whether this constructor takes nothing.
    pub fn unit(c: *const Crate, constructor: Def) bool {
        const from = c.home(constructor);
        const at = from.row(constructor).place;
        const t = from.ast(at.buffer);
        return switch (t.get(at.node)) {
            inline .item_struct, .item_union, .variant => |x| t.tag(x.data) == .data_unit,
            else => false,
        };
    }

    pub fn segments(c: *const Crate, p: Place, buf: []Symbol) []Symbol {
        const t = c.ast(p.buffer);
        const list = t.list(t.as(.path, p.node).segments);
        for (list, 0..) |n, i| buf[i] = c.symbol(p, t.token(n));
        return buf[0..list.len];
    }

    /// Where the path at `p` begins.
    pub fn start(c: *const Crate, p: Place) imports.Start {
        const t = c.ast(p.buffer);
        const q = t.as(.path, p.node);
        if (q.global != .yes) return .scope;
        const colons = if (q.qself == .none)
            @backingInt(t.token(p.node))
        else
            @backingInt(t.token(t.list(q.segments)[0])) - 1;
        return c.absolute(c.view(p.buffer).tokens.editionAt(colons));
    }

    /// Where a path begins after a `::` of `edition`.
    pub fn absolute(c: *const Crate, edition: ids.Edition) imports.Start {
        if (edition != .rust2015) return .@"extern";
        return if (c.options.edition == .rust2015) .root else .root_or_extern;
    }

    /// Where a `use` begins, by its first prefix. Edition 2015 writes no `::` for the root.
    pub fn useStart(c: *const Crate, p: Place) imports.Start {
        const t = c.ast(p.buffer);
        const q = t.as(.path, p.node);
        if (q.global == .yes or q.segments.len == 0) return c.start(p);
        return if (c.view(p.buffer).tokens.editionAt(@backingInt(t.token(t.list(q.segments)[0]))) == .rust2015)
            c.absolute(.rust2015)
        else
            .scope;
    }

    /// The expansion that wrote a block's first token.
    fn wrote(c: *const Crate, block: Def) ids.Context {
        const at = c.column(block, .place);
        return c.view(at.buffer).tokens.context(@backingInt(c.ast(at.buffer).token(at.node)));
    }

    /// The name under which `scope` keeps what `token` declares or looks for. A name that an opaque
    /// macro writes into its caller's block is seen only by the same expansion, so the caller never
    /// meets it and two calls in one block do not collide. A block that the expansion wrote whole
    /// needs no mark.
    pub fn hygienic(c: *Crate, scope_id: Def, p: Place, token: tree.Token) !Symbol {
        const name = c.symbol(p, token);
        const ctx = c.view(p.buffer).tokens.context(@backingInt(token));
        if (ctx == .root or @backingInt(ctx) > c.contexts.items.len or scope_id == c.table.root) return name;
        const outer = c.row(scope_id);
        if (outer.kind != .module or outer.name != .empty) return name;
        if (collect.transparency(c, c.contexts.items[@backingInt(ctx) - 1].macro) != .@"opaque") return name;
        if (c.wrote(scope_id) == ctx) return name;
        var buf: [256]u8 = undefined;
        const word = c.text(name);
        // No source can write a space in a name.
        const marked = std.fmt.bufPrint(&buf, "{s} {d}", .{ word, @backingInt(ctx) }) catch
            return c.intern(try std.fmt.allocPrint(c.a, "{s} {d}", .{ word, @backingInt(ctx) }));
        return c.intern(marked);
    }

    pub fn invalidateFound(c: *const Crate) void {
        if (c.discovery) |cache| cache.index = null;
    }

    pub fn candidates(
        c: *const Crate,
        module: Def,
        name: Symbol,
        ns: defs.Namespace,
        prefix: bool,
        a: A,
    ) A.Error![]const discovery_mod.Found {
        return discovery_mod.candidates(c, module, name, ns, prefix, a);
    }

    pub fn foundTraits(c: *const Crate, parents: []const Def, module: Def, a: A) A.Error![]const discovery_mod.Found {
        return discovery_mod.traits(c, parents, module, a);
    }

    pub fn canFind(c: *const Crate, d: Def) bool {
        return discovery_mod.eligible(c, d);
    }

    pub fn foundMacro(c: *Crate, module: Def, seg: []const Symbol, p: Place, sort: imports.Sort) A.Error!?defs.Res {
        const r = try discovery_mod.resolve(c, module, seg, .macros, p, sort) orelse return null;
        return if (r.unresolved == 0) r.res else null;
    }

    pub fn resolvePath(
        c: *Crate,
        owner: Def,
        p: Place,
        begin: imports.Start,
        ns: defs.Namespace,
        first: ?defs.Res,
        discover: bool,
    ) !defs.Partial {
        try c.owners.put(c.work, p, c.ast(p.buffer).len(), owner);
        const t = c.ast(p.buffer);
        const q = t.as(.path, p.node);
        var small: [16]Symbol = undefined;
        const seg = c.segments(p, if (q.segments.len <= small.len) &small else try c.a.alloc(Symbol, q.segments.len));
        if (seg.len == 0) return .{ .res = .err };
        if (q.qself != .none and q.trait_len == 0) {
            return .{ .res = .{ .qualified = .{ .buffer = p.buffer, .node = q.qself } }, .unresolved = q.segments.len };
        }
        const global = begin != .scope;
        var scope_id = c.scope(owner);
        const tok = t.token(t.list(q.segments)[0]);
        const v = c.view(p.buffer);
        if (c.direct.get(.{ .buffer = p.buffer, .token = @backingInt(tok) })) |target| {
            return .{ .res = .{ .def = target } };
        }
        const ctx = v.tokens.context(@backingInt(tok));
        if (ctx != .root and @backingInt(ctx) <= c.contexts.items.len) {
            const d = c.contexts.items[@backingInt(ctx) - 1].macro;
            const h = c.home(d);
            if (collect.transparency(c, d) == .@"opaque") {
                // What this expansion wrote into the blocks around precedes its definition site.
                var around = scope_id;
                while (!global and
                    around != c.table.root and
                    c.column(around, .name) == .empty) : (around = c.scope(c.column(around, .parent)))
                {
                    const written = seg[0];
                    seg[0] = try c.hygienic(around, p, tok);
                    defer seg[0] = written;
                    const own = seg[0] != written or c.wrote(around) == ctx;
                    if (own and c.table.blockBinding(around, if (seg.len > 1) .types else ns, seg[0])) {
                        if (c.table.resolve(around, ns, seg, .scope)) |result| return result;
                    }
                }
                if (first) |local| return .{ .res = local };
                scope_id = h.scope(d);
                if (!global and ns == .types and seg.len == 1 and c.table.resolve(scope_id, ns, seg, .scope) == null) {
                    if (std.meta.stringToEnum(defs.Prim, c.text(seg[0]))) |prim| {
                        if (prim != .never) return .{ .res = .{ .prim = prim } };
                    }
                }
            }
        }
        if (ctx != .root and
            @backingInt(ctx) <= c.contexts.items.len and
            v.tokens.tags[@backingInt(tok)] == .kw_crate)
        {
            const root = c.home(c.contexts.items[@backingInt(ctx) - 1].macro).table.root;
            if (seg.len == 1) return .{ .res = .{ .def = root } };
            if (c.table.fromRoot(scope_id, root, ns, seg)) |r| return r;
            try c.fault(p, .unresolved_path, c.text(seg[1]));
            return .{ .res = .err };
        }
        var local: [16]Def = undefined;
        const route: []Def = if (c.options.rust_version == null)
            &.{}
        else if (seg.len <= local.len)
            local[0..seg.len]
        else
            try c.work.alloc(Def, seg.len);
        if (!global and scope_id == c.scope(owner)) {
            const head = route[0..@min(1, route.len)];
            if (head.len != 0) head[0] = Def.none;
            if (first orelse c.candidateThrough(owner, seg[0], if (seg.len > 1) .types else ns, head)) |r| {
                if (seg.len == 1 or r != .def or !c.table.isModule(r.def)) {
                    if (head.len != 0) try @import("stability.zig").checkPath(c, p, seg[0..1], head);
                    return .{ .res = r, .unresolved = @intCast(seg.len - 1) };
                }
            }
        }
        if (c.table.resolveThrough(scope_id, ns, seg, begin, route)) |r| {
            if (route.len != 0) try @import("stability.zig").checkPath(c, p, seg, route);
            return r;
        }
        const problem = c.table.problem(scope_id, ns, seg, begin);
        if (problem == null and !global and seg.len > 1 and ns != .macros) {
            if (std.meta.stringToEnum(@import("defs.zig").Prim, c.text(seg[0]))) |prim| {
                if (prim != .never) return .{ .res = .{ .prim = prim }, .unresolved = @intCast(seg.len - 1) };
            }
        }
        const outer = !global and c.outerParameter(owner, seg[0], if (seg.len > 1) .types else ns);
        const in_constant = c.row(owner).kind == .const_ or
            c.row(owner).kind == .static or
            c.row(owner).kind == .enum_ or
            c.reader == .body and c.reader.body.constants != 0;
        const code: defs.Code = problem orelse if (outer)
            .outer_parameter
        else if (!global and seg.len == 1 and ns == .values and try c.outerLocal(owner, seg[0]))
            if (in_constant) .constant_local else .outer_local
        else
            .unresolved_path;
        if (discover and
            code == .unresolved_path and
            !global and
            c.options.edition == .blaze2027 and
            ns != .macros and
            scope_id == c.scope(owner))
        {
            if (try discovery_mod.resolve(c, scope_id, seg, ns, p, null)) |r| return r;
        }
        if (code == .unresolved_path and seg.len > 1 and ns != .macros) {
            const lost = c.absent(scope_id, seg, begin);
            if (lost.unstable) {
                const whole = try c.a.alloc(Str, seg.len);
                for (whole, seg) |*text_, s| text_.* = c.text(s);
                try c.fault(p, .unresolved_unstable, try mem.join(c.a, "::", whole));
            } else try c.fault(p, code, c.text(seg[lost.at]));
            return .{ .res = .err };
        }
        try c.fault(p, code, c.text(seg[0]));
        return .{ .res = .err };
    }

    /// The first segment of an unresolved path that is not there, and whether the module before it is another crate's
    /// and unstable.
    fn absent(
        c: *Crate,
        scope_id: Def,
        seg: []const Symbol,
        begin: imports.Start,
    ) struct { at: usize, unstable: bool = false } {
        var n = seg.len - 1;
        while (n != 0) : (n -= 1) {
            const r = c.table.resolve(scope_id, .types, seg[0..n], begin) orelse continue;
            if (r.unresolved != 0 or r.res != .def) continue;
            return .{ .at = n, .unstable = r.res.def.owner() != c.options.id and c.unstable(r.res.def) != null };
        }
        return .{ .at = 0 };
    }

    pub fn add(c: *Crate, r: defs.Row, m: attrs_mod.Attrs) !Def {
        if (c.splice) |s| if (try s.next(c, r, m)) |d| return d;
        const d = try Def.init(c.options.id, @intCast(c.rows.len));
        try c.rows.append(c.work, r);
        try c.sites.append(c.work, c.current);
        try c.metadata.append(c.work, if (std.meta.eql(m, plain)) @constCast(&plain) else own: {
            const own = try c.work.create(attrs_mod.Attrs);
            own.* = m;
            // The crate is complete already.
            if (c.splice != null) own.asked = attrs_mod.asked(c.buffers.items, m.places);
            break :own own;
        });
        if (m.procedural != null) c.procedural = true;
        if (m.lang) |s| try c.langs.append(c.a, .{ .name = s, .def = d });
        if (m.diagnostic) |s| try c.diagnostics.append(c.a, .{ .name = s, .def = d });
        if (r.kind == .trait and m.given != null) try c.given_traits.append(c.a, d);
        try c.owners.put(c.work, r.place, c.ast(r.place.buffer).len(), d);
        if (c.splice) |s| try s.added.append(c.work, d);
        return d;
    }

    pub fn parse(c: *Crate, v: tt.View, src: Str, from: @FieldType(defs.Source, "from"), kind: entry.Entry) !Place {
        var tokens = v;
        tokens.buffer = try c.nextBuffer();
        const top = c.scratch.mark();
        defer c.scratch.rewind(top);
        const a = c.scratch.allocator();
        const parser = @import("../syntax/parse.zig");
        var parsed = if (kind == .file or
            kind == .items or
            kind == .impl_items or
            kind == .trait_items or
            kind == .foreign_items)
            try parser.parseFull(a, &tokens.tokens)
        else
            try parser.parse(a, &tokens.tokens, kind, 0);
        // Fragment parsing leaves nested functions as outlines. Complete their
        // bodies in the same tree so every place keeps its buffer and index.
        if (kind == .stmts or kind == .whole_expr or kind == .called_expr or kind == .whole_ty or kind == .whole_pat) {
            for (0..parsed.tree.len()) |i| {
                const n: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
                if (parsed.tree.tag(n) != .lazy_body) continue;
                const range = parsed.tree.as(.lazy_body, n).body;
                var state: parser.Parser = .{
                    .a = a,
                    .tokens = &tokens.tokens,
                    .tree = parsed.tree,
                    .pos = @backingInt(range.start),
                    .current = .l_brace,
                    .full = true,
                };
                defer state.scratch.deinit(a);
                const body = @import("../syntax/stmts.zig").block(&state, .plain, .none) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    error.Syntax => {
                        try (try state.tree.more(a)).errors.append(a, .{
                            .token = state.at(),
                            .message = state.message,
                        });
                        parsed.tree = state.tree;
                        continue;
                    },
                };
                if (state.pos != @backingInt(range.end)) return error.InvalidBodyRange;
                const rows = &state.tree.grown.?.rows;
                rows.set(i, rows.get(@backingInt(body)));
                rows.len -= 1;
                parsed.tree = state.tree;
            }
        }
        return c.source(
            .{
                .view = tokens,
                .src = src,
                .tree = try parsed.tree.exact(c.a, attrs_mod.conditional(&parsed.tree, tokens)),
                .node = parsed.node,
            },
            from,
        );
    }

    /// The id `source` will give the next buffer. Nothing may add a buffer before that call: spans written
    /// against this id name the expansion that is about to be parsed.
    pub fn nextBuffer(c: *const Crate) error{TooManyBuffers}!ids.Buffer {
        const n = std.math.cast(u32, c.buffers.items.len) orelse return error.TooManyBuffers;
        return @fromBackingInt(n);
    }

    /// The next buffer of this crate.
    pub fn source(c: *Crate, parsed: files_mod.Parsed, from: @FieldType(defs.Source, "from")) !Place {
        var tokens = parsed.view;
        const id = try c.nextBuffer();
        // A call already wrote spans against the id `parse` peeked. A file was indexed as buffer 0.
        if (from == .call) debug.assert(parsed.view.buffer == id);
        tokens.buffer = id;
        if (from == .file)
            debug.assert(tokens.tokens.matchesNamedFile(from.file))
        else if (c.texts.getPtr(id)) |written|
            debug.assert(tokens.tokens.matchesNamedFile(written.file));
        tokens.tokens = try tokens.tokens.keep(c.a);
        const kept = parsed.tree;
        const src = parsed.src;
        const p: Place = .{ .buffer = tokens.buffer, .node = parsed.node };
        try c.buffers.append(c.work, .{ .tokens = tokens.tokens, .tree = kept, .from = from });
        try c.mates.append(c.work, tokens.mates);
        if (from == .file) try c.texts.put(c.a, tokens.buffer, try .of(c.a, from.file, src));
        try c.owners.addBuffer(c.work, kept.capacity());
        c.bytes += src.len;
        c.lost = c.lost or parsed.lost;
        for (kept.faults()) |e| {
            try c.issues.append(c.a, .{ .place = p, .token = e.token, .code = .syntax, .text = e.message });
        }
        if (from == .call) {
            try c.outputs.put(c.work, from.call, p);
            try c.called.put(c.a, from.call, {});
        }
        return p;
    }

    /// Leave the lane: what later stages read moves to `c.a` at its exact size.
    fn settle(c: *Crate) !void {
        try c.table.settle(c.a);
        try c.owners.settle(c.a);
        c.rows = try exact(defs.Row, c.a, c.rows, 0);
        const all = c.metadata.items;
        var n: usize = 0;
        for (all) |m| n += @intFromBool(m.places.len != 0);
        const writings = try c.a.alloc([]const Place, n);
        var places: Sparse(u32).Builder = try .init(c.a, all.len, n);
        for (all, 0..) |m, i| {
            if (m.places.len != 0) {
                writings[places.count] = m.places;
                places.put(@intCast(i), places.count);
                m.asked = attrs_mod.asked(c.buffers.items, m.places);
            }
        }
        c.written = places.finish();
        c.writings = writings;
        c.metadata = .fromOwnedSlice(try attrs_mod.Attrs.share(c.a, c.work, all));
        c.buffers = .fromOwnedSlice(try c.a.dupe(defs.Source, c.buffers.items));
        const mates = try c.a.dupe(tt.View.Mates, c.mates.items);
        if (c.files.texts == .own) {
            @memset(mates, .{});
            // Other crates call them.
            const rows = c.rows.slice();
            for (rows.items(.kind), rows.items(.place)) |kind, place| {
                if (kind == .macro) {
                    const to = &mates[@backingInt(place.buffer)];
                    if (to.near.groups == 0) to.* = try c.mates.items[@backingInt(place.buffer)].copy(c.a);
                }
            }
        } else for (mates, c.buffers.items) |*to, *from| {
            // That of a file lies there already.
            if (from.from == .call) to.* = try to.copy(c.a);
        }
        c.mates = .fromOwnedSlice(mates);
        try c.inactive.settle(c.a, c.options.again);
        c.outputs = try c.outputs.clone(c.a);
        c.params = try c.params.clone(c.a);
        c.matchers = .empty;
        if (c.options.again) {
            c.sites = .fromOwnedSlice(try c.a.dupe(Snapshot, c.sites.items));
            c.frames = .fromOwnedSlice(try c.a.dupe(Frame, c.frames.items));
            c.history = try c.history.clone(c.a);
            var changes = c.history.valueIterator();
            while (changes.next()) |x| x.* = .fromOwnedSlice(try c.a.dupe(Change, x.items));
        } else {
            c.sites = .empty;
            c.frames = .empty;
            c.history = .empty;
        }
        if (c.files.texts == .own) {
            var texts = c.texts.iterator();
            while (texts.next()) |e| {
                if (c.buffers.items[@backingInt(e.key_ptr.*)].from == .file) {
                    e.value_ptr.bytes = null;
                }
            }
        }
        c.macros = .{};
        c.scratch = undefined;
        c.files = undefined;
        c.work = undefined;
    }

    pub fn givenTraits(c: *const Crate, a: A) ![]const Def {
        var result: List(Def) = .empty;
        try result.appendSlice(a, c.given_traits.items);
        for (c.foreign.items) |other| {
            const lib = other orelse continue;
            if (c.sees(lib.options.id)) try result.appendSlice(a, lib.given_traits.items);
        }
        return result.items;
    }

    fn finish(c: *Crate) !void {
        // Blocks add definitions and imports while their bodies are walked.
        var lexical = heap.ArenaAllocator.init(c.scratch.child);
        defer lexical.deinit();
        var next: usize = 0;
        while (next < c.rows.len) : (next += 1) {
            try @import("late.zig").resolve(lexical.allocator(), c, try Def.init(c.options.id, @intCast(next)));
            _ = lexical.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
        }
        try c.endImports();
        var named = c.table.named.keyIterator();
        while (named.next()) |root| if (root.owner() != c.options.id) try c.borrow(c.home(root.*));
        c.ranges = try c.a.alloc(Slice, c.rows.len);
        @memset(c.ranges, .{});
        c.edges = try c.a.alloc(Def, c.rows.len - 1);
        const parents = c.rows.items(.parent);
        for (parents[1..]) |p| c.ranges[p.index].len += 1;
        var pos: usize = 0;
        var recipes: ?[]const Def = null;
        for (c.ranges, 0..) |*r, i| {
            const meta = c.metadata.items[i];
            if (meta.no_given.len != 0 and c.rows.items(.kind)[i] != .constructor) {
                if (recipes == null) recipes = try c.givenTraits(c.work);
                for (meta.no_given) |blocked| {
                    for (recipes.?) |tr| {
                        if (c.column(tr, .name) == blocked) break;
                    } else try c.fault(c.rows.items(.place)[i], .invalid_attribute, c.text(blocked));
                }
            }
            r.start = pos;
            pos += r.len;
            r.len = 0;
            if (c.rows.items(.kind)[i] == .module) try c.scoped(try Def.init(c.options.id, @intCast(i)));
        }
        for (parents[1..], 1..) |p, i| {
            const r = &c.ranges[p.index];
            c.edges[r.start + r.len] = try Def.init(c.options.id, @intCast(i));
            r.len += 1;
        }
    }

    /// Notes the traits that the module or block `d` has in scope, once those around it are noted.
    pub fn scoped(c: *Crate, d: Def) !void {
        const own = c.row(d);
        var traits_list: List(Def) = .empty;
        for (c.table.names(d)) |key| {
            if (key.ns != .types) continue;
            const res = c.table.resolve(d, .types, &.{key.name}, .scope) orelse continue;
            if (res.res == .def and c.column(res.res.def, .kind) == .trait) try traits_list.append(c.a, res.res.def);
        }
        if (d.index != 0 and own.name == .empty) {
            const inherited = c.traits.get(c.scope(own.parent)).?;
            if (traits_list.items.len == 0) return c.traits.put(c.a, d, inherited);
            var seen: Map(Def, void) = .empty;
            defer seen.deinit(c.a);
            for (traits_list.items) |item| try seen.put(c.a, item, {});
            for (inherited) |item| {
                if (!seen.contains(item)) {
                    try traits_list.append(c.a, item);
                }
            }
        } else if (c.table.prelude) |prelude| {
            if (!c.table.withoutPrelude(d)) {
                for (c.table.names(prelude)) |key| {
                    if (key.ns != .types) continue;
                    const res = c.lookup(prelude, .types, key.name) orelse continue;
                    if (res == .def and
                        c.column(res.def, .kind) == .trait and
                        mem.indexOfScalar(Def, traits_list.items, res.def) == null)
                    {
                        try traits_list.append(c.a, res.def);
                    }
                }
            }
        }
        try c.traits.put(c.a, d, traits_list.items);
    }

    /// Ends the solving of imports, and notes on the place of each what it names.
    pub fn endImports(c: *Crate) !void {
        try c.table.finish();
        for (c.table.uses.items) |u| {
            try c.record(u.use.place, c.table.imported(u.use.place).?);
            if (u.resolved != null and u.use.route.len != 0)
                try @import("stability.zig").checkPath(c, u.use.place, u.use.path, u.use.route);
        }
        try c.issues.appendSlice(c.a, c.table.faults.items);
    }
};

/// All buffers and query results live in the caller's crate arena.
pub fn build(a: A, o: Options) !Crate {
    const root = try Def.init(o.id, 0);
    var own: Lane = .init(a);
    defer own.deinit();
    const lane = o.lane orelse &own;
    defer lane.work.reset(0);
    const work = lane.work.allocator();
    // Another thread may still hold a file of this crate when the crate is done.
    const files = try a.create(files_mod.Files);
    files.* = .{
        .a = a,
        .texts = if (o.shown == .kept) .{ .kept = a } else .{ .own = .{ .arena = .init(lane.scratch.child) } },
        .symbols = o.symbols,
        .edition = o.edition,
        .cfg = o.cfg,
        .read = o.read,
        .queue = o.queue,
        .unit = o.unit,
    };
    var c: Crate = .{
        .a = a,
        .scratch = &lane.scratch,
        .work = work,
        .files = files,
        .options = try .of(a, o),
        .unkeyed = .of(o),
        .symbols = o.symbols,
        .table = try .init(work, o.symbols, root),
    };
    c.table.prelude = o.prelude;
    if (o.edition == .blaze2027) {
        c.discovery = try a.create(discovery_mod.Cache);
        c.discovery.?.* = .{};
    }
    for (o.deps) |dep| {
        const other = dep.crate;
        try c.know(other);
        try c.table.external(try c.intern(dep.name), other.table.root);
    }
    for (o.outputs) |*out| try c.provided.put(a, out.call, out);
    defer files.texts.leave();
    defer files.over.store(true, .monotonic);
    const first = try files_mod.parse(a, files.texts.allocator(), c.scratch, o.symbols, .{
        .path = o.file,
        .bytes = o.source orelse try o.read(files.texts.allocator(), o.file),
        .edition = o.edition,
        .docs = .unspelled,
    });
    try files.ask(c.scratch, &first, .root(o.file));
    const p = try c.source(first, .{ .file = o.file });
    const node = c.ast(p.buffer).as(.root, p.node);
    // A crate that its own `#![cfg]` turns off is an empty one, with the library and a test harness as any other.
    const on = try attrs_mod.read(&c, p, node.attrs);
    if (on == null) try c.inactive.put(work, p, {});
    _ = try c.add(
        .{ .parent = Def.none, .kind = .module, .name = try c.intern(o.name), .vis = .public, .place = p },
        on orelse .{},
    );
    {
        const flags = on orelse @as(@typeInfo(@TypeOf(on)).optional.child, .{});
        c.table.old_macros = o.edition == .rust2015;
        c.table.open_items = o.edition == .blaze2027;
        c.table.modules.getPtr(root).?.bare = flags.no_implicit_prelude;
        if (!flags.no_core) {
            for (o.libraries) |lib| {
                const meta = lib.metadata.items[0];
                if (flags.no_std and !meta.no_core) continue;
                // Only an explicit prelude import designates a provider.
                const prelude_def = lib.table.prelude orelse continue;
                if (prelude_def.owner() != lib.options.id) continue;
                try c.borrow(lib);
                const provider = lib.column(lib.table.root, .name);
                try c.table.external(provider, lib.table.root);
                // Edition 2015 use paths begin at the injected extern in the root.
                if (o.edition == .rust2015 and flags.no_std == meta.no_core)
                    try c.table.define(root, .types, provider, lib.table.root, .{ .restricted = root });
                {
                    const parent = lib.column(prelude_def, .parent);
                    const edition = try c.intern(o.edition.prelude());
                    if (lib.lookup(parent, .types, edition)) |r| {
                        if (r != .def) return error.InvalidPrelude;
                        c.table.prelude = r.def;
                        c.table.macro_prelude = lib.table.root;
                    } else try c.fault(p, .gap, "edition prelude");
                }
            }
        }
        try collect.run(&c, p, if (on == null) .{} else node.items);
    }
    try c.finish();
    if (o.proc_macro_target and
        !c.macros.refused_proc and
        @import("../edition.zig").enabled(.no_user_macros, o.edition))
        try c.fault(
            p,
            .compile_error,
            "blaze-2027 has no user macros. Put the proc-macro target in a small Rust-edition crate.",
        );
    try c.settle();
    return c;
}

test "rust.names crate resolves an expanded item in a signature and a parameter in a body" {
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return "macro_rules! make { ($x:ident) => {pub struct $x;} } make!(A); fn f(x:A){let _ = <A>::member; x}";
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(Symbols);
    try syms.init(a);
    const c = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.read,
        .edition = .rust2021,
    });
    for (c.faults()) |f| debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try testing.expectEqual(0, c.faults().len);
    try testing.expectEqual(2, c.sources().len);
    try testing.expectEqual(3, c.children(c.table.root).len);
    try testing.expectEqual(5, c.resolved);
    const s = try c.intern("A");
    try testing.expectEqual(defs.Kind.struct_, c.column(c.lookup(c.table.root, .types, s).?.def, .kind));
    try testing.expectEqual(defs.Kind.constructor, c.column(c.lookup(c.table.root, .values, s).?.def, .kind));
}

test "rust.names prelude, module attributes, opaque expressions and exported constructors" {
    const fixture = struct {
        fn read(_: A, file: Str) anyerror!Str {
            if (mem.eql(u8, file, "src/lib.rs")) return
            \\#[cfg_attr(enabled,path="other.rs")] mod nested;
            \\#[prelude_import] use crate::nested::*;
            \\#[cfg(disabled)] mod absent; mod off;
            \\macro_rules! pick { ($x:expr) => { $x } }
            \\mod user { pub fn pass(x:Arg)->Arg { pick!(x) } }
            ;
            if (mem.eql(u8, file, "src/off.rs")) return "#![cfg(disabled)] mod missing;";
            if (mem.eql(u8, file, "src/other.rs")) return
            \\macro_rules! make { ($v:vis,$name:ident) => { $v struct $name; } }
            \\make!(pub,Arg);
            ;
            return error.FileNotFound;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(Symbols);
    try syms.init(a);
    const c = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
        .cfg = .{ .flags = &.{"enabled"} },
    });
    for (c.faults()) |f| debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try testing.expectEqual(0, c.faults().len);
    try testing.expectEqual(5, c.sources().len);
    try testing.expect(c.lookup(c.table.root, .types, try c.intern("off")) == null);
    try testing.expectEqual(c.total, c.resolved);
    try testing.expect(c.lookup(c.table.prelude.?, .values, try c.intern("Arg")) != null);
}

test "rust.names a const closure and an unstable cfg need their feature" {
    const fixture = struct {
        threadlocal var text: Str = "";

        fn read(_: A, _: Str) anyerror!Str {
            return text;
        }
    };
    const plain = "fn f() { let x = const || {}; }";
    inline for (.{
        .{ ids.Edition.rust2024, plain, 1 },
        .{ ids.Edition.rust2024, "#![feature(const_closures)] " ++ plain, 0 },
        .{ ids.Edition.blaze, plain, 0 },
        .{ ids.Edition.rust2024, "fn f() { let x = const { || {} }; }", 0 },
        .{
            ids.Edition.rust2024,
            "#[cfg(version(\"1.42\"))] fn f() {} #[cfg(any(true, target(os = \"x\")))] fn g() {}",
            2,
        },
        .{
            ids.Edition.rust2024,
            "#[cfg(not(version(\"1.42\")))] fn f() {} struct A { #[cfg_attr(false, x)] a: u8, #[cfg(fmt_debug = \"full\")] b: u8 }",
            2,
        },
        .{
            ids.Edition.rust2024,
            "macro_rules! m { () => { #[cfg(target_object_format = \"elf\")] fn f() {} } } m!{}",
            1,
        },
        .{ ids.Edition.rust2024, "#[cfg(ub_checks)] fn f() {} #[cfg(overflow_checks)] fn g() {}", 2 },
        .{ ids.Edition.rust2024, "#[cfg(false)] mod a { #[cfg(version(\"1.42\"))] fn f() {} }", 0 },
        .{ ids.Edition.rust2024, "#![feature(cfg_version)] #[cfg(version(\"1.42\"))] fn f() {}", 0 },
        .{
            ids.Edition.rust2024,
            "#![cfg_attr(version(\"1.42\"), feature(cfg_version))] #[cfg(version(\"1\"))] fn f() {}",
            0,
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(Symbols);
        try syms.init(a);
        fixture.text = case[1];
        const c = try build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = "lib.rs",
            .read = fixture.read,
            .edition = case[0],
        });
        try testing.expectEqual(case[2], c.faults().len);
        for (c.faults()) |f| try testing.expectEqual(defs.Code.feature_gate, f.code);
    }
}

test "rust.names a feature that a crate writes needs its gate" {
    const fixture = struct {
        threadlocal var text: Str = "";

        fn read(_: A, _: Str) anyerror!Str {
            return text;
        }
    };
    const t = testing;
    // Every verdict is rustc's.
    for ([_]struct { Str, ?Str }{
        .{ "#[coverage(off)] fn f(){}", "coverage_attribute" },
        .{ "#[sanitize(address=\"off\")] fn f(){}", "sanitize" },
        .{ "#[optimize(size)] fn f(){}", null },
        .{ "#[rustc_dummy] fn f(){}", "rustc_attrs" },
        .{ "#[cfg(false)] #[marker] trait A{}", null },
        .{ "#[cfg(false)] mod a{auto trait A{}}", null },
        .{ "auto trait A{}", "auto_traits" },
        .{ "#[used(linker)] static A:u8=1;", "used_with_arg" },
        .{ "#[used] static A:u8=1;", null },
        .{ "#[doc(cfg(unix))] fn a(){}", "doc_cfg" },
        .{ "#[cfg_attr(docsrs,doc(cfg(unix)))] fn a(){}", null },
        .{ "#[repr(transparent)] union U{a:u8}", "transparent_unions" },
        .{ "#[repr(transparent)] struct U{a:u8}", null },
        .{ "extern \"C\"{type A;}", "extern_types" },
        .{ "extern \"vectorcall\" fn f(){}", "abi_vectorcall" },
        .{ "trait T{type A=u8;}", "associated_type_defaults" },
        .{ "fn g(){#[track_caller] || {};}", "closure_track_caller" },
        .{ "fn h(){} fn g(){h(#[track_caller] || {});}", "closure_track_caller" },
        .{ "#![feature(stmt_expr_attributes)] fn g(){let _=#[track_caller] async {};}", "closure_track_caller" },
        .{ "fn g(){#[track_caller] async move {};}", "closure_track_caller" },
        .{ "#[track_caller] async fn g(){}", null },
        .{ "fn g(){let _=#[allow(unused)] 1;}", "stmt_expr_attributes" },
        .{ "fn g(){let _=(#[allow(unused)] 1);}", "stmt_expr_attributes" },
        .{ "fn g(){let _=||#[allow(unused)] 1;}", "stmt_expr_attributes" },
        .{ "fn g()->u8{#[allow(unused)] 1}", null },
        .{
            "fn f(x:u8)->u8{x} fn g(){f(#[allow(unused)] 1); let _=[#[allow(unused)] 1]; let _=(#[allow(unused)] 1,2);}",
            null,
        },
        .{ "macro_rules! m{($e:expr)=>{$e}} fn g(){let _=m!(#[allow(unused)] 1);}", "stmt_expr_attributes" },
        .{
            "macro_rules! m{($e:expr)=>{$e}} fn h(x:u8){} fn g(){h(m!(m!(#[allow(unused)] 1))); m!(#[allow(unused)] 1);}",
            null,
        },
        .{ "macro_rules! m{($e:expr)=>{if true {$e} else {1}}} fn g()->u8{m!(#[allow(unused)] {1})}", null },
        .{ "macro_rules! m{($e:expr)=>{($e)}} fn g(){let _=m!(#[allow(unused)] 1);}", "stmt_expr_attributes" },
        .{ "macro_rules! m{($e:expr)=>{$e}} fn g(){let _=m!(#[allow(unused)] 1u8).count_ones();}", null },
        .{ "macro_rules! m{($e:expr)=>{$e}} fn g(){let _=m!(#[allow(unused)] (1,2)).0;}", "stmt_expr_attributes" },
        .{ "fn h(x:u8){} fn g()->u8{h(match 1{#![allow(unused)] _=>1}); match 1{#![allow(unused)] _=>1}}", null },
        .{ "fn g(){let _=match 1{#![allow(unused)] _=>1};}", "stmt_expr_attributes" },
        .{ "macro_rules! concat{($($t:tt)*)=>{\"\"}} #[doc=concat!(a,keyword)] fn a(){}", null },
        .{ "#[doc(alias=\"keyword\")] fn a(){}", null },
        .{ "fn g(x:&[u8]){match x{[..3,..]=>{},_=>{}}}", null },
        .{ "fn g(x:&[u8]){match x{[3..]=>{},_=>{}}}", "half_open_range_patterns_in_slices" },
        .{ "fn f(x:f16){}", "f16" },
        .{ "fn f(){let x=1f16;}", "f16" },
        .{ "fn f(){let x=0x1f16;}", null },
        .{ "struct f128; fn g(x:f128){}", null },
        .{ "fn f(){let _=for<'a> |x:&'a u8|->(){};}", "closure_lifetime_binder" },
    }) |case| {
        for ([_]ids.Edition{ .rust2021, .blaze }) |edition| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            errdefer debug.print("{s}\n", .{case[0]});
            for ([_]bool{ false, true }) |enabled| {
                const syms = try a.create(Symbols);
                try syms.init(a);
                fixture.text = if (enabled)
                    try std.fmt.allocPrint(a, "#![feature({s})] {s}", .{ case[1] orelse continue, case[0] })
                else
                    case[0];
                var c = try build(a, .{
                    .symbols = syms,
                    .id = @fromBackingInt(0),
                    .name = "sample",
                    .file = "lib.rs",
                    .read = fixture.read,
                    .edition = edition,
                });
                try @import("gates.zig").check(a, &c);
                var got: ?Str = null;
                for (c.faults()) |f| {
                    if (f.code == .feature_gate) {
                        got = f.text;
                    }
                }
                const want = if (enabled or edition == .blaze) null else case[1];
                if (want) |w| {
                    try t.expectEqualStrings(w, got orelse return error.Accepted);
                } else {
                    try t.expectEqual(null, got);
                }
            }
        }
    }
}

test "rust.names builtin dispatch uses declared keys and ignores local shadows" {
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return
            \\#[lang="panic"] pub fn fail(s:&str)->! {loop {}}
            \\#[rustc_builtin_macro(assert)] macro_rules! check { () => {} }
            \\#[rustc_builtin_macro(module_path)] macro_rules! location { () => {} }
            \\mod nested { fn f(fail:bool){check!(fail);let _=location!();} }
            ;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(Symbols);
    try syms.init(a);
    const c = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    for (c.faults()) |f| debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try testing.expectEqual(0, c.faults().len);
    try testing.expectEqual(3, c.sources().len);
    try testing.expectEqualStrings("\"sample::nested\"", c.view(@fromBackingInt(2)).word(0));
    var seen = false;
    const buf: ids.Buffer = @fromBackingInt(1);
    for (0..c.ast(buf).len()) |idx| {
        const result = c.path(.{ .buffer = buf, .node = @fromBackingInt(@as(u32, @intCast(idx))) }) orelse continue;
        if (result.res == .def) {
            try testing.expectEqual(c.langItems()[0].def, result.res.def);
            seen = true;
        }
    }
    try testing.expect(seen);
}

test "rust.names explicit sysroot externs and hygienic macro roots preserve visibility" {
    const fixture = struct {
        fn read(_: A, file: Str) !Str {
            if (mem.eql(u8, file, "legacy")) {
                return "#![no_std] use provider::X; mod sub {use provider::X; fn f(_:X, _:provider::X) {}}";
            }
            if (mem.eql(u8, file, "provider")) return
            \\#![no_core] pub struct X; pub mod pre { pub mod rust_2015 {} pub mod rust_2021 {} }
            \\#[prelude_import] use crate::pre::rust_2021::*;
            \\#[macro_export] macro_rules! leaf { () => { 1 } }
            \\#[macro_export] macro_rules! outer { () => { $crate::leaf!() } }
            \\pub mod deep { pub trait T {} }
            \\#[macro_export] macro_rules! uses { ($i:ident) => { use $crate::deep::*; use $crate::{deep::T as $i, X}; } }
            ;
            return
            \\extern crate provider as lib;
            \\mod inner {
            \\    fn local() {}
            \\    macro_rules! call { ($($_:tt)*) => { fn inside() { $crate::inner::local() } inside(); } }
            \\    fn check() { call!(1, 2); crate::lib::outer!(); }
            \\    mod used { crate::lib::uses!(Named); fn both<A: T + Named>(_: X) {} }
            \\}
            \\pub struct U<const N: isize>; const K: isize = 1;
            \\macro_rules! one { ($n:ident $e:literal) => { type $n = U<$e>; } }
            \\macro_rules! two { ($a:ident $b:ident $e:expr) => { type $a = U<$e>; one!($b $e); } }
            \\macro_rules! any { ($n:ident $e:expr) => { type $n = U<$e>; } }
            \\two!(A B -1); two!(C D 2); any!(E { 1 + 1 }); any!(F K);
            ;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(Symbols);
    try syms.init(a);
    const lib = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "provider",
        .file = "provider",
        .read = fixture.read,
        .edition = .rust2021,
    });
    const c = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(1),
        .name = "client",
        .file = "client",
        .read = fixture.read,
        .edition = .rust2021,
        .libraries = &.{&lib},
    });
    try testing.expectEqual(0, c.faults().len);
    const legacy = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(1),
        .name = "legacy",
        .file = "legacy",
        .read = fixture.read,
        .edition = .rust2015,
        .libraries = &.{&lib},
    });
    try testing.expectEqual(0, legacy.faults().len);
    try testing.expectEqual(11, c.sources().len);
}

test "rust.names no_implicit_prelude leaves the crates and the compiler's macros, in the modules inside too" {
    const t = testing;
    const fixture = struct {
        var text: Str = "";

        fn read(_: A, file: Str) !Str {
            if (!mem.eql(u8, file, "provider")) return text;
            return
            \\#![no_core] pub struct X; #[rustc_builtin_macro] pub macro line(){} #[macro_export] macro_rules! own { () => { 1 } }
            \\pub mod pre { pub mod rust_2015 { pub use crate::{X, line}; } pub mod rust_2021 { pub use crate::{X, line}; } pub mod rust_2024 { pub use crate::{X, line}; } }
            \\#[prelude_import] use crate::pre::rust_2021::*;
            ;
        }
    };
    const inside = "#![no_std] mod m { #![no_implicit_prelude] pub mod n { ";
    inline for (.{
        // The number of faults in edition 2021 and in 2015, as rustc counts errors.
        .{ "#![no_std] #![no_implicit_prelude] const A: ::provider::X = line!();", 0, 0 },
        .{ "#![no_std] #![no_implicit_prelude] const A: X = line!();", 1, 1 },
        .{ "#![no_std] #![no_implicit_prelude] fn f() { own!() }", 1, 1 },
        .{ "#![no_std] #![no_implicit_prelude] #[macro_use] extern crate provider as p; fn f() { own!() }", 1, 0 },
        .{ inside ++ "const A: ::provider::X = line!(); } } const B: X = own!();", 0, 0 },
        .{ inside ++ "const A: X = line!(); } }", 1, 1 },
        .{ inside ++ "fn f() { own!() } } }", 1, 1 },
    }) |row| {
        inline for (.{
            ids.Edition.rust2021,
            ids.Edition.rust2015,
            ids.Edition.blaze,
        }, .{ row[1], row[2], row[1] }) |edition, faults| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const syms = try a.create(Symbols);
            try syms.init(a);
            defer syms.deinit();
            const lib = try build(a, .{
                .symbols = syms,
                .id = @fromBackingInt(0),
                .name = "provider",
                .file = "provider",
                .read = fixture.read,
                .edition = .rust2021,
            });
            fixture.text = row[0];
            const c = try build(a, .{
                .symbols = syms,
                .id = @fromBackingInt(1),
                .name = "client",
                .file = "client",
                .read = fixture.read,
                .edition = edition,
                .libraries = &.{&lib},
            });
            errdefer for (c.faults()) |f| debug.print("{s}: {s} {s}\n", .{ row[0], @tagName(f.code), f.text });
            try t.expectEqual(faults, c.faults().len);
        }
    }
}

test "rust.names a path begins where the edition of the macro that wrote it says" {
    const t = testing;
    const fixture = struct {
        var call: Str = "";

        fn read(a: A, file: Str) !Str {
            if (!mem.eql(u8, file, "m")) {
                return mem.concat(a, u8, &.{ "pub struct Own; mod inner { m::", call, "!(); }" });
            }
            return
            \\pub struct X;
            \\#[macro_export] macro_rules! dep { () => { fn d(_: ::m::X) {} } }
            \\#[macro_export] macro_rules! own { () => { fn o(_: ::Own) {} } }
            \\#[macro_export] macro_rules! use_dep { () => { mod ud { use m::X; fn f(_: X) {} } } }
            \\#[macro_export] macro_rules! use_own { () => { mod uo { use Own; fn f(_: Own) {} } } }
            \\#[macro_export] macro_rules! near { () => { mod n { mod k { pub struct N; } use k::N; fn f(_: N) {} } } }
            \\#[macro_export] macro_rules! own_in { () => { mod v { pub mod w { pub(in inner::v) struct N; } fn f(_: w::N) {} } } }
            ;
        }
    };
    const Old = enum { neither, caller, macro, both };
    // Whether rustc accepts it, by which of the two crates is of edition 2015.
    inline for (.{
        .{ "dep", .{ .neither = true, .caller = true, .macro = true, .both = false } },
        .{ "own", .{ .neither = false, .caller = false, .macro = true, .both = true } },
        .{ "use_dep", .{ .neither = true, .caller = true, .macro = true, .both = false } },
        .{ "use_own", .{ .neither = false, .caller = false, .macro = true, .both = true } },
        .{ "own_in", .{ .neither = false, .caller = false, .macro = true, .both = true } },
        .{ "near", .{ .neither = true, .caller = true, .macro = false, .both = false } },
    }) |row| {
        inline for (comptime std.enums.values(Old)) |old| {
            var arena = heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const syms = try a.create(Symbols);
            try syms.init(a);
            fixture.call = row[0];
            const of = [_]ids.Edition{ .rust2021, .rust2015 };
            const m = try a.create(Crate);
            m.* = try build(a, .{
                .symbols = syms,
                .id = @fromBackingInt(0),
                .name = "m",
                .file = "m",
                .read = fixture.read,
                .edition = of[@intFromBool(old == .macro or old == .both)],
            });
            try t.expectEqual(0, m.faults().len);
            const c = try build(a, .{
                .symbols = syms,
                .id = @fromBackingInt(1),
                .name = "c",
                .file = "c",
                .read = fixture.read,
                .edition = of[@intFromBool(old == .caller or old == .both)],
                .deps = &.{.{ .name = "m", .crate = m }},
            });
            t.expectEqual(@field(row[1], @tagName(old)), c.faults().len == 0) catch |err| {
                debug.print("{s} with {t} of 2015\n", .{ row[0], old });
                for (c.faults()) |f| debug.print("  {t} {s}\n", .{ f.code, f.text });
                return err;
            };
        }
    }
}

test "rust.names a printed path replaces only the directory it stands for" {
    const t = testing;
    const p: Printed = .{ .dir = "/a/library", .as = "/rustc/c0/library" };
    inline for (.{
        .{ "/a/library/core/src/lib.rs", "/rustc/c0/library/core/src/lib.rs" },
        .{ "/a/library2/core.rs", "/a/library2/core.rs" },
        .{ "src/lib.rs", "src/lib.rs" },
    }) |case| {
        const got = try p.file(t.allocator, case[0]);
        defer if (got.ptr != @as(Str, case[0]).ptr) t.allocator.free(got);
        try t.expectEqualStrings(case[1], got);
    }
    const own = try (Printed{ .dir = "/a/app", .as = "" }).file(t.allocator, "/a/app/src/main.rs");
    defer t.allocator.free(own);
    try t.expectEqualStrings("src/main.rs", own);
}

test "rust.names file!() is the printed path wherever it stands, and an include starts at the real one" {
    const t = testing;
    const fixture = struct {
        fn read(_: A, file: Str) !Str {
            if (mem.eql(u8, file, "/a/app/src/text")) return "included";
            if (!mem.eql(u8, file, "/a/app/src/lib.rs")) return error.FileNotFound;
            return
            \\#[rustc_builtin_macro] pub macro file(){}
            \\#[rustc_builtin_macro] pub macro concat($($t:tt)*){}
            \\#[rustc_builtin_macro] pub macro include_str($t:tt){}
            \\const A:&str=file!(); const B:&str=concat!("<",file!()); const C:&str=concat!("<",include_str!("text"));
            ;
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(Symbols);
    try syms.init(a);
    defer syms.deinit();
    const c = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "/a/app/src/lib.rs",
        .printed = .{ .dir = "/a/app", .as = "" },
        .read = fixture.read,
        .edition = .rust2021,
    });
    try t.expectEqual(0, c.faults().len);
    for ([_]Str{ "\"src/lib.rs\"", "\"<src/lib.rs\"", "\"<included\"" }) |want| {
        for (0..c.sources().len) |i| {
            const v = c.view(@fromBackingInt(@as(u32, @intCast(i))));
            if (v.tokens.tags.len == 2 and mem.eql(u8, v.word(0), want)) break;
        } else return error.TestExpectedEqual;
    }
}

test "rust.names an unresolved path names the segment that is not there, and an unstable module of another crate" {
    const t = testing;
    const fixture = struct {
        fn read(_: A, file: Str) !Str {
            if (mem.eql(u8, file, "provider")) {
                return "#[unstable(feature = \"inner\", issue = \"none\")] pub mod inner { pub fn here() {} #[stable(feature = \"x\", since = \"1\")] pub mod kept {} } pub mod open {}";
            }
            return
            \\#![feature(inner)]
            \\mod own { pub mod deep {} }
            \\fn a() { provider::inner::here(); }
            \\fn b() { provider::inner::gone(); }
            \\fn c() { provider::inner::kept::gone(); }
            \\fn d() { provider::open::gone(); }
            \\fn e() { own::deep::gone(); }
            \\fn f() { own::lost::gone(); }
            \\fn g() { lost::gone(); }
            ;
        }
    };
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(Symbols);
    try syms.init(a);
    const lib = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "provider",
        .file = "provider",
        .read = fixture.read,
        .edition = .rust2021,
    });
    const c = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(1),
        .name = "client",
        .file = "client",
        .read = fixture.read,
        .edition = .rust2021,
        .deps = &.{.{ .name = "provider", .crate = &lib }},
    });
    const want = [_]struct { defs.Code, Str }{
        .{ .unresolved_unstable, "provider::inner::gone" },
        .{ .unresolved_path, "gone" },
        .{ .unresolved_path, "gone" },
        .{ .unresolved_path, "gone" },
        .{ .unresolved_path, "lost" },
        .{ .unresolved_path, "lost" },
    };
    var found: usize = 0;
    for (c.faults()) |f| {
        if (f.code != .unresolved_path and f.code != .unresolved_unstable) continue;
        errdefer debug.print("{d}: {t} {s}\n", .{ found, f.code, f.text });
        try t.expectEqual(want[found][0], f.code);
        try t.expectEqualStrings(want[found][1], f.text);
        found += 1;
    }
    try t.expectEqual(want.len, found);
}

test "rust.names a .bl crate uses what is unstable without naming a feature" {
    const Files = struct {
        fn read(_: A, _: Str) !Str {
            return "pub trait P { fn p(&self); } impl<T> P for T { default fn p(&self) {} } #[blaze::anything] pub auto trait Q {} pub fn never(f: fn() -> !) { f() }";
        }
    };
    for ([_]struct { file: Str, gated: bool }{
        .{ .file = "lib.bl", .gated = false },
        .{ .file = "lib.rs", .gated = true },
    }) |case| {
        var arena: heap.ArenaAllocator = .init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(Symbols);
        try symbols.init(a);
        var c = try build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(1),
            .name = "sample",
            .file = case.file,
            .read = Files.read,
            .edition = .rust2024,
        });
        try @import("gates.zig").check(a, &c);
        try testing.expectEqual(case.gated, c.faults().len != 0);
        for (c.faults()) |f| try testing.expectEqual(defs.Code.feature_gate, f.code);
    }
}
