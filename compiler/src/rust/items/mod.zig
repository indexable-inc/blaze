const std = @import("std");
const IdMap = @import("../map.zig").Map;
const ids = @import("../ids.zig");
const defs = @import("../names/defs.zig");
const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const Symbols = @import("../symbols.zig").Symbols;
pub const query = @import("../types/query.zig");
const idx = @import("index.zig");
const Def = ids.Def;
const State = @import("../state.zig").State;
const A = std.mem.Allocator;
const Error = query.Error;
pub const check = @import("check.zig");
pub const cache = @import("../types/cache.zig");
const Memo = @import("../types/solve/root.zig").Cache;

/// The database over real crates; small tests bring a crate of their own.
pub const CrateDatabase = Database(@import("../names/crate.zig").Crate);

pub fn Database(comptime Names: type) type {
    return struct {
        const DB = @This();
        base: ?*const DB = null,
        crates: []const *const Names,
        symbols: *Symbols,
        types: ty.Types,
        definitions: []Def,
        offsets: []usize,
        memo: cache.Table,
        expected: []std.atomic.Value(u32),
        /// How often each body was checked, for tests.
        checks: if (@import("builtin").is_test) []std.atomic.Value(u32) else void,
        places: IdMap(struct { crate: u32, place: defs.Place }, Def) = .empty,
        langs: std.EnumArray(query.LangItem, ?Def) = .initFill(null),
        reverse: IdMap(Def, query.LangItem) = .empty,
        index: idx.Index = .{},
        indexed: bool = false,
        above: ?*const Above,
        /// Off in a program without linear types, which then pays nothing for them.
        obligations: bool = false,

        pub fn init(a: A, symbols: *Symbols, global: *ty.Global, crates: []const *const Names, counts: []const usize, lanes: u32, above: ?*const Above) !DB {
            return initWithBase(a, symbols, global, crates, counts, lanes, null, above);
        }

        pub fn initWithBase(a: A, symbols: *Symbols, global: *ty.Global, crates: []const *const Names, counts: []const usize, lanes: u32, base: ?*const DB, above: ?*const Above) !DB {
            if (base) |b| {
                if (!b.indexed or b.base != null or b.symbols != symbols or b.crates.len > crates.len or !std.mem.eql(*const Names, b.crates, crates[0..b.crates.len])) return error.InvalidLibraryIndex;
            }
            const offsets = try a.alloc(usize, counts.len);
            var total: usize = 0;
            for (counts, 0..) |n, i| {
                offsets[i] = total;
                if (n > 1 << 21 or i >= 1 << 11) return error.TooManyDefinitions;
                total += n;
            }
            const expected = try a.alloc(std.atomic.Value(u32), total);
            @memset(expected, .init(@backingInt(ty.Term.err)));
            const checks = if (@import("builtin").is_test) try a.alloc(std.atomic.Value(u32), total) else {};
            if (@import("builtin").is_test) @memset(checks, .init(0));
            var db: DB = .{ .above = above, .expected = expected, .checks = checks, .crates = try a.dupe(*const Names, crates), .symbols = symbols, .types = .{ .global = global }, .definitions = try a.alloc(Def, total), .offsets = offsets, .memo = try .withPrefix(a, total, lanes, if (base) |b| b.definitions.len else 0) };
            if (base) |b| {
                db.base = b;
                db.index.base = &b.index;
                for (b.crates, 0..) |_, i| {
                    const end = if (i + 1 < b.crates.len) b.offsets[i + 1] else b.definitions.len;
                    if (counts[i] != end - b.offsets[i]) return error.InvalidLibraryIndex;
                }
                @memcpy(db.definitions[0..b.definitions.len], b.definitions);
            }
            for (crates, counts, 0..) |cr, n, i| {
                if (@hasField(Names, "obligations") and cr.obligations) db.obligations = true;
                if (base == null or i >= base.?.crates.len) for (0..n) |j| {
                    const d = try Def.init(@fromBackingInt(@as(u32, @intCast(i))), @intCast(j));
                    db.definitions[offsets[i] + j] = d;
                    const r = cr.row(d);
                    // The future of an `async fn` has the place of the function, which comes first.
                    if (r.kind != .constructor) _ = try db.places.getOrPutValue(a, .{ .crate = d.crate, .place = r.place }, d);
                };
                for (cr.langItems()) |entry| {
                    const lang_item = std.meta.stringToEnum(query.LangItem, symbols.get(entry.name)) orelse continue;
                    // A foreign declaration requires this hook. Only its provider defines it.
                    const parent = cr.row(entry.def).parent;
                    if (parent != Def.none and cr.row(parent).kind == .foreign_mod) continue;
                    if (db.langs.get(lang_item) != null) return error.DuplicateLanguageItem;
                    db.langs.set(lang_item, entry.def);
                    try db.reverse.put(a, entry.def, lang_item);
                }
            }
            return db;
        }

        pub fn worker(db: *DB, a: A, lane: u32) Worker {
            return .{ .db = db, .a = a, .types = db.types, .lane = lane, .current = @fromBackingInt(0) };
        }

        /// Answers that need a checked body, given by the parts above. Null in tests of items alone.
        pub const Above = struct {
            checked: *const fn (*Worker, Def) Error!query.Stored,
            closures: *const fn (*Worker, Def) Error![]const @import("signature.zig").Closure,
            /// The value of a constant that a type names, for arguments without regions and inference variables.
            constant: *const fn (*Worker, Def, ty.Term) A.Error!query.Answer,
            /// Whether a constant's value owes no drop and no shared reference can write to it.
            inert: *const fn (*Worker, Def) Error!bool,
        };

        pub const Worker = struct {
            const Q = @This();
            db: *DB,
            a: A,
            types: ty.Types,
            lane: u32,
            current: ids.Crate,
            query_scratch: ?A = null,
            faults: std.ArrayList(cache.Fault) = .empty,
            stack: std.ArrayList(cache.Step) = .empty,
            expansion: ?struct { owner: Def, depth: usize, buffer: ids.Buffer } = null,
            projection: ?*const @import("paths.zig").Projection = null,
            /// Kept by `Above.constant` between constants.
            evaluator: ?*anyopaque = null,
            /// Scratch of an evaluator that a type created. `body/stored.zig` frees it with `checker`.
            evaluator_scratch: ?*std.heap.ArenaAllocator = null,
            /// Kept by `Above.checked` between bodies.
            checker: ?*anyopaque = null,
            /// Cycles met so far. A failure that met one is not final.
            cycles: u32 = 0,
            holding: @import("holding.zig").Holding = .{},
            memo: ?*Memo = null,

            /// Answers about items stay true for every later item of this lane.
            pub fn memory(q: *Q) std.mem.Allocator.Error!*Memo {
                if (q.memo) |m| return m;
                const m = try q.a.create(Memo);
                m.* = .{};
                q.memo = m;
                return m;
            }

            /// The program breaks a rule, or the compiler broke one of its own.
            pub fn fail(q: *Q, d: Def, reason: []const u8) Error {
                return q.report(d, .wrong, reason);
            }
            /// `reason` names a construct that this compiler does not support.
            pub fn gap(q: *Q, d: Def, reason: []const u8) Error {
                return q.report(d, .gap, reason);
            }
            pub fn failed(q: *Q, d: Def, err: anyerror) Error {
                // Its own fault says why already.
                if (err == error.Reported) return error.Reported;
                return q.report(d, .of(err), @errorName(err));
            }
            pub fn report(q: *Q, d: Def, state: State, reason: []const u8) Error {
                q.faults.append(q.a, .{ .def = d, .state = state, .reason = reason }) catch return error.OutOfMemory;
                return error.Reported;
            }
            pub fn generics(q: *Q, d: Def) Error!*const query.Generics {
                return (try cache.ask(q, d, .generics, query.Generics, @import("generics.zig").generics));
            }
            pub fn identity(q: *Q, d: Def) Error!ty.List {
                return (try cache.ask(q, d, .identity, ty.List, @import("generics.zig").identity)).*;
            }
            pub fn param(q: *Q, d: Def) Error!ty.Term {
                return (try cache.ask(q, d, .param, ty.Term, @import("generics.zig").param)).*;
            }
            pub fn predicates(q: *Q, d: Def) Error![]const ty.Pred {
                return (try cache.ask(q, d, .predicates, []const ty.Pred, @import("bounds.zig").predicates)).*;
            }
            pub fn superPredicates(q: *Q, d: Def) Error![]const ty.Pred {
                return (try cache.ask(q, d, .superPredicates, []const ty.Pred, @import("bounds.zig").superPredicates)).*;
            }
            pub fn itemBounds(q: *Q, d: Def) Error![]const ty.Pred {
                return (try cache.ask(q, d, .itemBounds, []const ty.Pred, @import("bounds.zig").itemBounds)).*;
            }
            pub fn typeOf(q: *Q, d: Def) Error!ty.Ty {
                return (try cache.ask(q, d, .typeOf, ty.Ty, @import("lower.zig").typeOf)).*;
            }
            pub fn signature(q: *Q, d: Def) Error!query.Signature {
                if (!q.db.indexed and q.kind(d) == .closure) return q.fail(d, "closure requires impl index");
                return (try cache.ask(q, d, .signature, query.Signature, @import("signature.zig").signature)).*;
            }
            pub fn closures(q: *Q, d: Def) Error![]const @import("signature.zig").Closure {
                if (!q.db.indexed) return q.fail(d, "closure requires impl index");
                const sig = @import("signature.zig");
                return (try cache.ask(q, d, .closures, []const sig.Closure, sig.closures)).*;
            }
            /// `body/stored.zig` gives it its type.
            pub fn checked(q: *Q, d: Def) Error!*const anyopaque {
                return (try cache.ask(q, d, .checked, query.Stored, @import("signature.zig").checked)).body;
            }
            pub fn callable(q: *Q, d: Def) Error!query.Callable {
                if (!q.db.indexed) return q.fail(d, "closure requires impl index");
                return (try cache.ask(q, d, .callable, query.Callable, @import("signature.zig").callable)).*;
            }
            pub fn coroutine(q: *Q, d: Def) Error!query.Coroutine {
                return (try cache.ask(q, d, .coroutine, query.Coroutine, @import("signature.zig").coroutine)).*;
            }
            pub fn adt(q: *Q, d: Def) Error!*const query.Adt {
                return (try cache.ask(q, d, .adt, query.Adt, @import("data.zig").adt));
            }
            pub fn unsizedTail(q: *Q, d: Def) Error!bool {
                return (try cache.ask(q, d, .unsizedTail, bool, @import("tail.zig").unsizedTail)).*;
            }
            pub fn inert(q: *Q, d: Def) Error!bool {
                return (try cache.ask(q, d, .inert, bool, readInert)).*;
            }
            fn readInert(q: *Q, d: Def) Error!bool {
                const above = q.db.above orelse return q.gap(d, "constant without its body");
                return above.inert(q, d);
            }
            pub fn trait(q: *Q, d: Def) Error!*const query.Trait {
                return (try cache.ask(q, d, .trait, query.Trait, @import("data.zig").trait));
            }
            /// Whether `dyn d` can exist.
            pub fn objectSafe(q: *Q, d: Def) Error!bool {
                return (try cache.ask(q, d, .objectSafe, bool, @import("object.zig").compatible)).*;
            }
            pub fn impl(q: *Q, d: Def) Error!*const query.Impl {
                return (try cache.ask(q, d, .impl, query.Impl, @import("data.zig").impl));
            }
            pub inline fn row(q: *Q, d: Def) defs.Row {
                return q.db.crates[d.crate].row(d);
            }
            pub fn kind(q: *Q, d: Def) defs.Kind {
                return q.row(d).kind;
            }
            pub fn parent(q: *Q, d: Def) ?Def {
                const p = q.row(d).parent;
                return if (p == Def.none) null else p;
            }
            pub fn name(q: *Q, d: Def) ids.Symbol {
                return q.row(d).name;
            }
            pub fn children(q: *Q, d: Def) []const Def {
                return q.db.crates[d.crate].children(d);
            }
            pub fn attrs(q: *Q, d: Def) []const defs.Place {
                return q.db.crates[d.crate].attrs(d);
            }
            pub fn gated(q: *Q, from: Def, item: Def) bool {
                return q.db.crates[from.crate].gated(item);
            }
            pub fn marks(q: *Q, d: Def) !std.EnumSet(@import("../effect.zig").Mark) {
                return @import("effects.zig").attributes(q, d);
            }
            pub fn src(q: *Q, d: Def, p: defs.Place) *const defs.Source {
                return &q.db.crates[d.crate].sources()[@backingInt(p.buffer)];
            }
            // Child queries on the same definition start at its declaration.
            pub fn bufferOf(q: *Q, d: Def) ids.Buffer {
                if (q.expansion) |e| if (e.owner == d and e.depth == q.stack.items.len) return e.buffer;
                return q.row(d).place.buffer;
            }
            pub fn macroType(q: *Q, d: Def, n: tree.Index, ctx: *@import("context.zig").Context) Error!ty.Ty {
                const out = q.db.crates[d.crate].output(.{ .buffer = q.bufferOf(d), .node = n }) orelse return q.fail(d, "unexpanded type macro");
                const saved = q.expansion;
                defer q.expansion = saved;
                q.expansion = .{ .owner = d, .depth = q.stack.items.len, .buffer = out.buffer };
                return @import("lower.zig").lower(q, d, ctx, out.node);
            }
            pub fn source(q: *Q, d: Def) *const defs.Source {
                return &q.db.crates[d.crate].sources()[@backingInt(q.bufferOf(d))];
            }
            pub fn node(q: *Q, d: Def) tree.Node {
                return q.src(d, q.row(d).place).tree.get(q.row(d).place.node);
            }
            pub fn path(q: *Q, d: Def, n: tree.Index) ?defs.Partial {
                return q.db.crates[d.crate].path(.{ .buffer = q.bufferOf(d), .node = n });
            }
            pub fn find(q: *Q, d: Def, n: tree.Index) ?Def {
                const db = if (q.db.base) |b| if (d.crate < b.crates.len) b else q.db else q.db;
                return db.places.get(.{ .crate = d.crate, .place = .{ .buffer = q.bufferOf(d), .node = n } });
            }
            pub fn lang(q: *Q, comptime item: query.LangItem) ?Def {
                return q.db.langs.get(item);
            }
            pub fn langOf(q: *Q, d: Def) ?query.LangItem {
                return q.db.reverse.get(d);
            }
            pub fn text(q: *Q, sym: ids.Symbol) []const u8 {
                return q.db.symbols.get(sym);
            }
            pub fn symbol(q: *Q, bytes: []const u8) Error!ids.Symbol {
                return q.db.symbols.intern(bytes);
            }
            pub fn definesOpaque(q: *Q, d: Def) []const Def {
                return q.db.crates[d.crate].definesOpaque(q.row(d).place);
            }
            pub fn opaqueOwners(q: *Q, alias: Def) []const Def {
                return q.db.crates[alias.crate].opaqueOwners(alias);
            }
            pub fn traitsInScope(q: *Q, p: defs.Place) []const Def {
                return q.db.crates[@backingInt(q.current)].traitsInScope(p);
            }
            pub fn buildIndex(q: *Q) Error!void {
                if (!q.db.indexed) {
                    const start = if (q.db.base) |b| b.definitions.len else 0;
                    try q.db.index.build(q, q.db.definitions[start..]);
                    q.db.indexed = true;
                }
                if (q.db.index.unplaced.items.len != 0) return error.Reported;
            }
            pub fn implsOf(q: *Q, tr: Def, k: query.SelfKey) idx.ImplIterator {
                std.debug.assert(q.db.indexed);
                return q.db.index.implsOf(tr, k);
            }
            /// A const trait keeps this method out of constants, whatever an impl does.
            pub fn keptFromConstants(q: *Q, d: Def) bool {
                return @import("data.zig").hasAttribute(q, d, "rustc_non_const_trait_method");
            }
            /// Whether the source of crate `home` can rely on the impl `d`.
            pub fn sees(q: *Q, home: ids.Crate, d: Def) bool {
                return if (comptime @hasDecl(Names, "sees")) q.db.crates[@backingInt(home)].sees(d.owner()) else true;
            }
            pub fn inherentImpls(q: *Q, k: query.SelfKey) []const Def {
                std.debug.assert(q.db.indexed);
                return q.db.index.inherentImpls(k);
            }
            pub fn traitsWithMember(q: *Q, sym: ids.Symbol) []const Def {
                std.debug.assert(q.db.indexed);
                return q.db.index.traitsWithMember(sym);
            }

            // A const argument gets its expected type at its use site after substitution.
            pub fn expectConst(q: *Q, d: Def, n: tree.Index, t: ty.Ty) Error!void {
                const target = q.find(d, n) orelse return;
                if (q.kind(target) != .anon_const) return;
                const cell = &q.db.expected[q.db.offsets[target.crate] + target.index];
                if (cell.cmpxchgStrong(@backingInt(ty.Term.err), @backingInt(t), .release, .monotonic)) |old| {
                    if (old != @backingInt(t)) return q.fail(d, "conflicting constant argument types");
                }
            }

            pub fn anonymous(q: *Q, d: Def) Error!ty.Ty {
                switch (q.row(d).const_context) {
                    .array_length => return .prim(.usize),
                    .condition => return .prim(.bool),
                    .inline_body => if (try @import("inline_const.zig").inlineConstant(q, d)) |result| return result,
                    .parameter => |parameter_def| {
                        const declared = try q.typeOf(parameter_def);
                        const flags = q.types.flags(declared);
                        if (!flags.has_param and !flags.has_region and !flags.has_alias) return declared;
                    },
                    .argument => {},
                }
                const owner = q.parent(d) orelse return q.fail(d, "anonymous constant owner");
                if (q.kind(owner) == .field) return q.typeOf(owner);
                if (q.kind(owner) == .variant) {
                    const adt_def = q.parent(owner) orelse return q.fail(d, "discriminant owner");
                    return .prim((try q.adt(adt_def)).repr.int orelse .isize);
                }
                try q.answer(owner);
                const cell = &q.db.expected[q.db.offsets[d.crate] + d.index];
                var raw = cell.load(.acquire);
                if (raw == @backingInt(ty.Term.err) and q.db.indexed) {
                    // The same checked body supplies closure signatures and
                    // the types inferred for its anonymous constants.
                    var root = owner;
                    while (q.kind(root) == .closure or q.kind(root) == .anon_const)
                        root = q.parent(root) orelse return q.fail(d, "anonymous constant enclosing body");
                    switch (q.kind(root)) {
                        .fn_, .assoc_fn, .const_, .assoc_const, .static => _ = try q.closures(root),
                        else => {},
                    }
                    raw = cell.load(.acquire);
                }
                if (raw == @backingInt(ty.Term.err)) return q.fail(d, "anonymous constant expected type");
                const result: ty.Ty = @fromBackingInt(raw);
                if (q.row(d).const_context == .inline_body and q.types.flags(result).has_region and !@import("inline_const.zig").fixed(q, result))
                    return q.gap(d, "inline constant erased regions");
                return result;
            }

            pub fn answer(q: *Q, d: Def) Error!void {
                switch (q.kind(d)) {
                    .module, .use, .extern_crate, .foreign_mod, .global_asm, .macro => return,
                    .param_lifetime, .param_impl, .param_type => {
                        _ = try q.generics(q.parent(d) orelse return q.fail(d, "parameter owner"));
                        return;
                    },
                    .anon_const => {
                        _ = try q.typeOf(d);
                        return;
                    },
                    else => {},
                }
                _ = try q.generics(d);
                _ = try q.predicates(d);
                switch (q.kind(d)) {
                    .trait, .trait_alias => {
                        _ = try q.trait(d);
                        _ = try q.superPredicates(d);
                    },
                    .struct_, .enum_, .union_ => {
                        _ = try q.adt(d);
                        _ = try q.typeOf(d);
                    },
                    .fn_, .assoc_fn, .closure => _ = try q.signature(d),
                    .constructor => {
                        if (q.types.tag(try q.typeOf(d)) == .fn_def) _ = try q.signature(d);
                    },
                    .impl => _ = try q.impl(d),
                    .assoc_type, .opaque_type => {
                        _ = try q.typeOf(d);
                        _ = try q.itemBounds(d);
                    },
                    .field, .variant, .param_const, .type_alias, .foreign_type, .static, .const_, .assoc_const => _ = try q.typeOf(d),
                    else => unreachable,
                }
            }
        };
    };
}
test {
    _ = @import("tests.zig");
}
