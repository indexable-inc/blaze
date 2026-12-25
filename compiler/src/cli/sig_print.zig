//! The two spellings of one declaration, with the same facts for text and JSON.
const std = @import("std");
const ids = @import("../rust/ids.zig");
const paths = @import("../rust/paths.zig");
const Worker = @import("../rust/session.zig").Database.Worker;
const tree = @import("../rust/syntax/tree.zig");
const ty = @import("../rust/types/ty.zig");
const query = @import("../rust/types/query.zig");
const show = @import("../rust/types/show.zig");
const facts = @import("sig_facts.zig");
const error_set = @import("../rust/items/error_set.zig");
const Def = ids.Def;
const S = []const u8;
const A = std.mem.Allocator;
const W = std.Io.Writer;
const mem = std.mem;

pub const Record = struct {
    file: S,
    line: u32,
    source: ?S = null,
    rust: S,
    effects: ?S = null,
    layout: ?S = null,
    variance: ?S = null,
    traits: ?S = null,

    pub fn before(_: void, x: Record, y: Record) bool {
        return switch (mem.order(u8, x.file, y.file)) {
            .lt => true,
            .gt => false,
            .eq => if (x.line != y.line) x.line < y.line else mem.lessThan(u8, x.rust, y.rust),
        };
    }

    pub fn print(r: Record, w: *W) !void {
        try w.print("{s}:{d}\n", .{ r.file, r.line });
        if (r.source) |source| try w.print("blaze  {s}\n", .{source});
        try w.print("rust   {s}\n", .{r.rust});
        if (r.layout) |x| try w.print("layout {s}\n", .{x});
        if (r.variance) |x| try w.print("variance {s}\n", .{x});
        if (r.traits) |x| try w.print("traits {s}\n", .{x});
    }
};

pub fn describe(a: A, dir: S, q: *Worker, d: Def) !Record {
    q.current = d.owner();
    const c = q.db.crates.unkept[d.crate];
    const place = q.column(d, .place);
    const spot = try c.find(place, null) orelse return error.MissingSourceLocation;
    if (q.kind(d) == .macro) {
        const prefix: S = if (q.node(d) == .item_macro_rules) "macro_rules!" else "macro";
        return .{
            .file = try paths.shown(a, dir, spot.file),
            .line = spot.line(),
            .rust = try std.fmt.allocPrint(a, "{s} {s}", .{ prefix, q.text(q.name(d)) }),
        };
    }
    const g = try q.generics(d);
    const fun = q.kind(d) == .fn_ or q.kind(d) == .assoc_fn;
    const sig = if (fun) try q.signature(d) else null;
    var rust: W.Allocating = .init(a);
    var p: Printer = .{
        .q = q,
        .d = d,
        .w = &rust.writer,
        .names = try Names.init(a, q, g, if (sig) |s| s.regions else 0),
    };
    if (c.options.edition == .blaze2027) try p.qualify(a);
    var rec: Record = .{ .file = try paths.shown(a, dir, spot.file), .line = spot.line(), .rust = "" };
    if (sig) |s| {
        const per_callback = try p.function(s);
        rec.effects = try facts.effects(a, q, d);
        rec.source = try p.source(a, s, rec.effects.?, per_callback);
    } else try p.data(a, &rec);
    rec.rust = rust.written();
    return rec;
}

fn region(w: *W, index: usize) W.Error!void {
    try w.print("'{c}", .{@as(u8, 'a') + @as(u8, @intCast(index % 26))});
    if (index >= 26) try w.print("{d}", .{index / 26});
}

// Early lifetimes share numbering with types and constants. Late lifetimes
// count from zero again at each binder, including nested function pointers.
const Names = struct {
    q: *Worker,
    g: *const query.Generics,
    early: []const usize,
    base: usize,
    end: usize,
    outer: ?*const Names = null,
    failure: *?anyerror,
    opaque_depth: u32 = 0,
    qualified: std.AutoHashMapUnmanaged(Def, ids.Symbol) = .empty,

    fn init(a: A, q: *Worker, g: *const query.Generics, late: u32) !Names {
        const early = try a.alloc(usize, g.count());
        var count: usize = 0;
        for (early, 0..) |*n, i| {
            n.* = count;
            if (g.at(@intCast(i)).sort == .region) count += 1;
        }
        const failure = try a.create(?anyerror);
        failure.* = null;
        return .{ .q = q, .g = g, .early = early, .base = count, .end = count + late, .failure = failure };
    }

    pub fn synthetic(s: Names, i: u32) bool {
        return i < s.g.count() and s.g.at(i).synthetic;
    }

    // show.write has only a writer error. Keep the query error for the caller.
    pub fn refuse(s: Names, err: anyerror) W.Error {
        if (s.failure.* == null) s.failure.* = err;
        return error.WriteFailed;
    }

    pub fn opaqueBounds(s: Names, w: *W, x: @FieldType(ty.Kind, "alias")) anyerror!void {
        if (s.opaque_depth == 32) return error.SignatureTooDeep;
        var scope = s;
        scope.opaque_depth += 1;
        const ts = s.q.types;
        const fold = @import("../rust/types/fold.zig");
        const bounds = try s.q.itemBounds(x.def);
        if (bounds.len == 0) return error.OpaqueSignature;
        for (bounds, 0..) |raw, i| {
            const pred = ts.get(try fold.subst(ts, raw, x.args));
            try w.writeAll(if (i == 0) "impl " else " + ");
            if (pred == .is_trait) {
                const b = pred.is_trait;
                if (b.polarity != .positive or b.constness != .not) return error.OpaqueSignature;
                const inner = try scope.bind(w, b.regions);
                const args = ts.items(b.args);
                if (args.len == 0) return error.OpaqueSignature;
                const named = try ts.make(.{ .exists_trait = .{ .trait = b.trait, .args = try ts.list(args[1..]) } });
                try show.write(w, ts, inner, named);
            } else if (pred == .outlives_ty) {
                const inner = try scope.bind(w, pred.outlives_ty.regions);
                try show.write(w, ts, inner, pred.outlives_ty.region);
            } else return error.OpaqueSignature;
        }
    }

    pub fn text(s: Names, sym: ids.Symbol) S {
        return s.q.text(sym);
    }

    pub fn name(s: Names, d: Def) ids.Symbol {
        return s.qualified.get(d) orelse s.q.name(d);
    }

    pub fn parent(s: Names, d: Def) ?Def {
        return s.q.parent(d);
    }

    pub fn lifetime(s: Names, w: *W, t: ty.Term) W.Error!void {
        const k = s.q.types.get(t);
        if (k == .re_param) {
            if (k.re_param.index >= s.early.len) return s.refuse(error.UnknownLifetime);
            return region(w, s.early[k.re_param.index]);
        }
        var at = s;
        for (0..k.re_bound.depth) |_| at = (at.outer orelse return s.refuse(error.UnknownLifetime)).*;
        try region(w, at.base + k.re_bound.index);
    }

    pub fn bind(s: *const Names, w: *W, n: u32) W.Error!Names {
        var inner = s.*;
        inner.outer = s;
        inner.base = s.end;
        inner.end += n;
        if (n != 0) {
            try w.writeAll("for<");
            for (s.end..inner.end) |i| {
                if (i != s.end) try w.writeAll(", ");
                try region(w, i);
            }
            try w.writeAll("> ");
        }
        return inner;
    }
};

const Printer = struct {
    q: *Worker,
    d: Def,
    w: *W,
    names: Names,
    tokens: std.AutoHashMapUnmanaged(u32, S) = .empty,

    fn qualify(p: *Printer, a: A) !void {
        const c = p.q.db.crates.unkept[p.d.crate];
        const buffer = p.q.bufferOf(p.d);
        var it = c.found_paths.iterator();
        while (it.next()) |entry| {
            const at = entry.key_ptr.*;
            const owner = c.owners.get(at) orelse continue;
            if (owner != p.d and p.q.parent(owner) != p.d) continue;
            const t = c.ast(at.buffer);
            if (t.tag(at.node) != .path) continue;
            const segments = t.list(t.as(.path, at.node).segments);
            const path = entry.value_ptr.*;
            const r = c.path(at) orelse continue;
            if (r.res != .def or segments.len <= r.unresolved) continue;
            if (at.buffer == buffer) try p.tokens.put(a, @backingInt(t.token(segments[0])), path);
            const rest = segments[1 .. segments.len - r.unresolved];
            var full: W.Allocating = .init(a);
            if (rest.len != 0) {
                try full.writer.writeAll(path);
                for (rest) |segment| {
                    try full.writer.print("::{s}", .{c.view(at.buffer).word(@backingInt(t.token(segment)))});
                }
            }
            const spelling_ = if (rest.len == 0) path else full.written();
            // Two spellings may have lowered to the same type.
            const hit = try p.names.qualified.getOrPut(a, r.res.def);
            if (!hit.found_existing or mem.lessThan(u8, spelling_, p.q.text(hit.value_ptr.*)))
                hit.value_ptr.* = try p.q.symbol(spelling_);
        }
    }

    fn term(p: Printer, t: ty.Term) !void {
        show.write(p.w, p.q.types, p.names, t) catch |err| return p.names.failure.* orelse err;
    }

    // Only spelling comes from tokens. The tree already delimits the item,
    // effects, visibility and patterns, including those made by a macro.
    fn spelling(p: Printer, w: *W, d: Def, start: u32, end: u32) !void {
        const v = p.q.db.crates.unkept[d.crate].view(p.q.bufferOf(d));
        for (start..end) |at| {
            const i: u32 = @intCast(at);
            if (i != start and !v.adjacent(i - 1)) try w.writeByte(' ');
            if (d == p.d) {
                if (p.tokens.get(i)) |path| {
                    try w.writeAll(path);
                    continue;
                }
            }
            if (v.tokens.tags[i] == .raw_ident) try w.writeAll("r#");
            try w.writeAll(v.word(i));
        }
    }

    fn visibility(p: Printer, d: Def, vis: tree.Index) !void {
        const q = p.q;
        if (q.db.crates.unkept[d.crate].options.edition == .blaze2027) {
            if (q.parent(d)) |owner| {
                const kind = q.kind(owner);
                if (kind == .variant or kind == .trait or (kind == .impl and q.node(owner).item_impl.trait != .none)) {
                    return;
                }
            }
            return p.w.writeAll("pub ");
        }
        if (vis == .none) return;
        const start = @backingInt(p.q.source(d).tree.token(vis));
        try p.spelling(p.w, d, start, p.afterVisibility(d, vis, start));
        try p.w.writeByte(' ');
    }

    fn afterVisibility(p: Printer, d: Def, vis: tree.Index, start: u32) u32 {
        const v = p.q.db.crates.unkept[d.crate].view(p.q.bufferOf(d));
        return if (p.q.source(d).tree.as(.visibility, vis).kind == .public) start + 1 else v.mate(start + 1) + 1;
    }

    fn source(p: Printer, a: A, sig: query.Signature, effects: S, per_callback: bool) !S {
        const q = p.q;
        const f = q.node(p.d).item_fn;
        const src = q.source(p.d);
        var start = @backingInt(src.tree.token(q.column(p.d, .place).node));
        const edition = src.tokens.editionAt(@backingInt(f.name));
        const blaze = edition.isBlaze();
        if (blaze and f.vis != .none) start = p.afterVisibility(p.d, f.vis, start);
        var out: W.Allocating = .init(a);
        const end = @backingInt(f.effects.start);
        // A written lifetime can select fewer inputs than elision would.
        // Preserve an explicit source, in particular a field projection.
        if (edition == .blaze2027 and f.from.len == 0 and f.ret != .none) {
            const from = try p.borrowedFrom(a, sig);
            if (from.len != 0) {
                var insert = if (f.using.unwrap()) |tok| @backingInt(tok) else end;
                if (f.generics != .none) {
                    const clauses_ = src.tree.list(src.tree.as(.generics, f.generics).where_);
                    if (clauses_.len != 0) insert = @backingInt(src.tree.token(clauses_[0])) - 1;
                }
                try p.spelling(&out.writer, p.d, start, insert);
                try out.writer.print(" from {s}", .{from});
                if (insert != end) try out.writer.writeByte(' ');
                start = insert;
            }
        }
        // The errors that the body says are what a caller has to know.
        if (try error_set.hole(q, p.d)) |hole| {
            const at = @backingInt(src.tree.token(hole));
            try p.spelling(&out.writer, p.d, start, at);
            if (at != start and !q.db.crates.unkept[p.d.crate].view(q.bufferOf(p.d)).adjacent(at - 1)) {
                try out.writer.writeByte(' ');
            }
            const errors = try q.errorSet(p.d);
            const one = [_]ty.Arg{.of(.ty, errors)};
            const members = if (q.lang(.error_union)) |def|
                @import("../rust/types/unions.zig").members(q.types, def, errors)
            else
                null;
            const to: Printer = .{ .q = q, .d = p.d, .w = &out.writer, .names = p.names };
            for (members orelse &one, 0..) |member, i| {
                if (i != 0) try out.writer.writeAll(" | ");
                try to.term(member.term());
            }
            start = at + 1;
        }
        try p.spelling(&out.writer, p.d, start, end);
        try out.writer.writeAll(if (blaze) " / " else " // effects: ");
        try out.writer.writeAll(effects);
        try p.promises(&out.writer, f);
        if (try facts.provider(a, q, p.d, sig.sig)) |index| {
            const params = try q.active(p.d, f.params);
            const param = src.tree.as(.param, params[index]);
            if (param.pat != .none and src.tree.tag(param.pat) == .pat_bind) {
                const v = q.db.crates.unkept[p.d.crate].view(q.bufferOf(p.d));
                const name = v.word(@backingInt(src.tree.as(.pat_bind, param.pat).name));
                try out.writer.print(" // result ends with {s}", .{name});
            }
        }
        if (per_callback) try out.writer.writeAll(" // compiled per callback");
        return out.written();
    }

    /// What the function promises after its types, which stands behind the effects.
    fn promises(p: Printer, w: *W, f: anytype) !void {
        const tr = &p.q.source(p.d).tree;
        const attrs = tr.list(f.attrs);
        const first = for (attrs) |n| {
            if (tr.tag(n) == .clause or tr.tag(n) == .condition) break n;
        } else return;
        // A condition needs a body, so without one the last clause names effects.
        const end = if (f.body != .none) tr.token(f.body) else tr.as(.clause, attrs[attrs.len - 1]).words.end;
        try w.writeByte(' ');
        try p.spelling(w, p.d, @backingInt(tr.token(first)), @backingInt(end));
    }

    fn borrowedFrom(p: Printer, a: A, sig: query.Signature) !S {
        const q = p.q;
        const ts = q.types;
        const all = ts.items(ts.get(sig.sig).sig.tys);
        const result = ts.get(all[all.len - 1].term());
        if (result != .ref or result.ref.region == ty.Term.re_static) return "";
        const wanted = result.ref.region;
        const tr = &q.source(p.d).tree;
        const params = try q.active(p.d, q.node(p.d).item_fn.params);
        const v = q.db.crates.unkept[p.d.crate].view(q.bufferOf(p.d));
        var out: W.Allocating = .init(a);
        var different = false;
        for (all[0 .. all.len - 1], 0..) |arg, i| {
            const k = ts.get(arg.term());
            if (k != .ref) continue;
            if (i == 0 and sig.has_self and k.ref.region == wanted) return "";
            if (k.ref.region != wanted) {
                different = true;
                continue;
            }
            const param = tr.as(.param, params[i]);
            if (param.pat == .none or tr.tag(param.pat) != .pat_bind) return "";
            if (out.written().len != 0) try out.writer.writeAll(", ");
            try out.writer.writeAll(v.word(@backingInt(tr.as(.pat_bind, param.pat).name)));
        }
        return if (different) out.written() else "";
    }

    fn generics(p: Printer) !void {
        const g = p.names.g;
        const args = p.q.types.items(try p.q.identity(p.d));
        var first = true;
        for (0..p.names.end) |i| {
            try p.w.writeAll(if (first) "<" else ", ");
            first = false;
            try region(p.w, i);
        }
        for (0..g.count()) |i| {
            const param = g.at(@intCast(i));
            if (param.sort == .region or (g.has_self and i == 0)) continue;
            try p.w.writeAll(if (first) "<" else ", ");
            first = false;
            if (param.sort == .const_) try p.w.writeAll("const ");
            try p.term(args[i].term());
            if (param.sort == .const_) {
                try p.w.writeAll(": ");
                try p.term(try param.constType(p.q));
            }
            if (param.default) |arg| {
                try p.w.writeAll(" = ");
                try p.term(arg.term());
            }
        }
        if (!first) try p.w.writeByte('>');
    }

    fn bounds(p: Printer) !void {
        var sep: S = " where ";
        if (p.names.g.parent != null) try p.clauses(p.q.parent(p.d) orelse return error.MissingGenericOwner, &sep);
        try p.clauses(p.d, &sep);
        const k = p.q.kind(p.d);
        if (k == .fn_ or k == .assoc_fn) {
            for (try p.q.resultOutlives(p.d)) |b| {
                try p.w.writeAll(sep);
                sep = ", ";
                try p.term(b.subject);
                try p.w.writeAll(": ");
                try p.term(b.bound);
            }
        } else if (k != .type_alias) {
            for (try p.q.inferredOutlives(p.d)) |pred| {
                if (mem.findScalar(ty.Term, try p.q.predicates(p.d), pred) != null) continue;
                try p.w.writeAll(sep);
                sep = ", ";
                try p.term(pred);
            }
        }
    }

    fn clauses(p: Printer, d: Def, sep: *S) !void {
        for (try p.q.predicates(d)) |pred| {
            if (p.q.types.tag(pred) == .const_has_type) continue;
            try p.w.writeAll(sep.*);
            sep.* = ", ";
            try p.term(pred);
            if (try p.q.predicateOrigin(d, pred)) |origin| {
                try p.w.writeAll(" /* implied by ");
                try show.path(p.w, p.q, origin);
                try p.w.writeAll(" */");
            }
        }
    }

    fn function(p: Printer, s: query.Signature) !bool {
        const q = p.q;
        const f = q.node(p.d).item_fn;
        const sig = q.types.get(s.sig).sig;
        const tr = &q.source(p.d).tree;
        const params = try q.active(p.d, f.params);
        const parts = q.types.items(sig.tys);
        const inputs = parts[0 .. parts.len - 1];
        if (inputs.len + @as(usize, @intFromBool(sig.flags.variadic)) != params.len) {
            return error.SignatureParameterCount;
        }
        try p.visibility(p.d, f.vis);
        if (s.constness == .const_) try p.w.writeAll("const ");
        if (s.is_async) try p.w.writeAll("async ");
        if (sig.flags.is_unsafe) try p.w.writeAll("unsafe ");
        if (sig.abi != .empty) try p.w.print("extern \"{s}\" ", .{q.text(sig.abi)});
        try p.w.print("fn {s}", .{q.text(q.name(p.d))});
        try p.generics();
        try p.w.writeByte('(');
        var per_callback = false;
        for (inputs, 0..) |input, i| {
            if (i != 0) try p.w.writeAll(", ");
            if (i == 0 and s.has_self) {
                try p.w.writeAll("self");
            } else {
                const param = tr.as(.param, params[i]);
                if (tr.tag(param.ty) == .ty_impl and tr.as(.ty_impl, param.ty).callback != .none) per_callback = true;
                if (param.pat == .none) try p.w.writeByte('_') else {
                    const start = @backingInt(tr.token(param.pat));
                    const end = @backingInt(tr.token(param.ty));
                    if (end <= start) return error.MissingParameterType;
                    try p.spelling(p.w, p.d, start, end - 1);
                }
            }
            try p.w.writeAll(": ");
            try p.term(input.term());
        }
        if (sig.flags.variadic) try p.w.writeAll(if (inputs.len == 0) "..." else ", ...");
        try p.w.writeByte(')');
        const result = if (s.is_async)
            try @import("../rust/items/signature.zig").declared(q, p.d)
        else
            parts[inputs.len].term();
        if (result != ty.Term.unit or f.ret != .none) {
            try p.w.writeAll(" -> ");
            try p.term(result);
        }
        try p.bounds();
        return per_callback;
    }

    fn data(p: Printer, a: A, r: *Record) !void {
        const q = p.q;
        if (q.kind(p.d) == .trait) {
            try p.visibility(p.d, q.node(p.d).item_trait.vis);
            try p.w.print("trait {s}", .{q.text(q.name(p.d))});
            try p.generics();
            return p.bounds();
        }
        if (q.kind(p.d) == .const_) {
            try p.visibility(p.d, q.node(p.d).item_const.vis);
            try p.w.print("const {s}", .{q.text(q.name(p.d))});
            try p.generics();
            try p.w.writeAll(": ");
            return p.term(try q.typeOf(p.d));
        }
        if (q.kind(p.d) == .type_alias) {
            try p.visibility(p.d, q.node(p.d).item_type.vis);
            try p.w.print("type {s}", .{q.text(q.name(p.d))});
            try p.generics();
            try p.bounds();
            try p.w.writeAll(" = ");
            try p.term(try q.typeOf(p.d));
            try p.w.writeByte(';');
            const layout = try facts.layout(a, q, p.d);
            if (layout.len != 0) r.layout = layout;
            return;
        }
        const info = try q.adt(p.d);
        if (info.kind != .union_) r.traits = try facts.traits(a, q, p.d);
        const vis = switch (info.kind) {
            .struct_ => q.node(p.d).item_struct.vis,
            .union_ => q.node(p.d).item_union.vis,
            .enum_ => q.node(p.d).item_enum.vis,
        };
        // Rust sees a public type with private fields even if the source spells pub on a field.
        try p.visibility(p.d, vis);
        const start = p.w.buffered().len;
        try p.w.writeAll(switch (info.kind) {
            .struct_ => "struct ",
            .union_ => "union ",
            .enum_ => "enum ",
        });
        try p.w.writeAll(q.text(q.name(p.d)));
        try p.generics();
        const tuple = info.kind != .enum_ and info.variants[0].shape == .tuple;
        if (!tuple) try p.bounds();
        if (info.kind == .enum_) try p.w.writeAll(" { ");
        for (info.variants, 0..) |v, i| {
            if (i != 0) try p.w.writeAll(", ");
            if (info.kind == .enum_) try p.w.writeAll(q.text(q.name(v.def)));
            try p.w.writeAll(switch (v.shape) {
                .unit => "",
                .record => " { ",
                .tuple => "(",
            });
            for (v.fields, 0..) |field, j| {
                if (j != 0) try p.w.writeAll(", ");
                if (!info.sealed) try p.visibility(field, q.node(field).field.vis);
                if (v.shape == .record) try p.w.print("{s}: ", .{q.text(q.name(field))});
                try p.term(try q.typeOf(field));
            }
            try p.w.writeAll(switch (v.shape) {
                .unit => "",
                .record => " }",
                .tuple => ")",
            });
        }
        if (tuple) try p.bounds();
        if (info.kind == .enum_) {
            try p.w.writeAll(" }");
        } else if (info.variants[0].shape != .record) {
            try p.w.writeByte(';');
        }
        const c = q.db.crates.unkept[p.d.crate];
        const place = q.column(p.d, .place);
        const first = @backingInt(c.ast(place.buffer).token(place.node));
        const keyword = if (vis == .none) first else p.afterVisibility(p.d, vis, first);
        if (info.kind != .union_ and
            c.view(place.buffer).tokens.tags[keyword + @as(u32, @intFromBool(info.sealed))] == .kw_type)
        {
            // Preserve field defaults, variant tags and the written generic bounds.
            var out: W.Allocating = .init(a);
            try p.spelling(&out.writer, p.d, keyword, try c.itemEnd(a, place));
            r.source = out.written();
        } else if (info.sealed) r.source = try std.fmt.allocPrint(a, "sealed {s}", .{p.w.buffered()[start..]});
        const layout = try facts.layout(a, q, p.d);
        if (layout.len != 0) r.layout = layout;
        if (p.names.base != 0) {
            var cache: @import("../rust/types/mod.zig").solve.Cache = .{};
            const ways = try @import("../rust/types/variance.zig").of(a, q.types, q, &cache, p.d);
            var out: W.Allocating = .init(a);
            for (p.names.early, 0..) |index, i| {
                if (p.names.g.at(@intCast(i)).sort != .region) continue;
                if (index != 0) try out.writer.writeAll(", ");
                try region(&out.writer, index);
                try out.writer.writeAll(switch (ways.at(i)) {
                    .co => " covariant",
                    .contra => " contravariant",
                    .exact => " invariant",
                    .unused => " unused",
                });
            }
            r.variance = out.written();
        }
    }
};
