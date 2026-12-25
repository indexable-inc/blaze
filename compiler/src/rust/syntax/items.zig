//! Items, members and declarations.
const P = @import("parse.zig").Parser;
const E = @import("parse.zig").Error;
const t = @import("tree.zig");
const a = @import("attrs.zig");
const paths = @import("paths.zig");
const types = @import("types.zig");
const expr = @import("expr.zig");
const stmts = @import("stmts.zig");
const hazard = @import("hazard.zig");
const I = t.Index;
const L = t.List;

/// What a list of items is the inside of.
pub const Home = enum {
    module,
    associated,
    foreign,

    /// Why the language refuses such an item there, also where a `cfg` takes it away.
    fn refuses(h: Home, kind: t.Tag) ?[]const u8 {
        return switch (h) {
            .module => null,
            .associated => switch (kind) {
                .item_fn, .item_const, .item_type, .item_macro_call, .item_reuse => null,
                else => "only functions, constants, types and macro calls can stand in a trait or an impl",
            },
            .foreign => switch (kind) {
                .item_fn, .item_static, .item_type, .item_macro_call => null,
                else => "only functions, statics, types and macro calls can stand in an `extern` block",
            },
        };
    }
};

pub fn items(p: *P, home: Home) E!L {
    const m = p.mark();
    while (p.tag() != .eof and p.tag() != .r_brace) {
        const outer = try a.attrs(p, false);
        const at = p.pos;
        const one = try itemIn(p, outer, home);
        if (home.refuses(p.tree.tag(one))) |why| {
            p.pos = at;
            p.message = why;
            return error.Syntax;
        }
        try p.push(one);
    }
    return p.finish(m);
}

fn sealWord(p: *const P) bool {
    return p.word("sealed") and p.tokens.editionAt(p.pos) == .blaze2027;
}

fn sealedItem(p: *const P) bool {
    return sealWord(p) and (p.peek(1) == .kw_type or p.peek(1) == .kw_struct or p.peek(1) == .kw_union);
}

pub fn starts(p: *P) bool {
    if (types.atPureFn(p) or sealedItem(p)) return true;
    return switch (p.tag()) {
        .kw_pub, .kw_mod, .kw_use, .kw_extern, .kw_fn, .kw_trait, .kw_impl, .kw_type, .kw_enum, .kw_struct => true,
        .kw_auto => p.peek(1) == .kw_trait,
        .kw_default, .kw_async, .kw_gen => switch (p.peek(1)) {
            .kw_fn, .kw_unsafe, .kw_extern, .kw_impl, .kw_async, .kw_gen, .kw_const, .kw_type => true,
            else => false,
        },
        .kw_static, .kw_const => switch (p.peek(1)) {
            .pipe, .pipe_pipe, .kw_move, .l_brace => false,
            else => true,
        },
        // `unsafe(bounds) {}` is a block, `unsafe(bounds) fn` an item.
        .kw_unsafe => p.peek(1) != .l_brace and (p.peek(1) != .l_paren or !grantedBlock(p)),
        .kw_macro_rules => p.peek(1) == .bang and @import("tokens.zig").isIdentLike(p.peek(2)),
        .kw_union => @import("tokens.zig").isIdentLike(p.peek(1)),
        else => (p.word("final") and p.peek(1) == .kw_fn) or
            p.word("macro") or
            (p.word("safe") and (p.peek(1) == .kw_fn or p.peek(1) == .kw_static)) or
            (p.word("reuse") and @import("tokens.zig").isIdentLike(p.peek(1))),
    };
}

const clause_order =
    "the parts of a signature stand in this order: `where`, `using`, `never`, `may`, `requires`, `ensures`";

/// What a signature promises after its types. Each is an entry of the function's `attrs`, so whoever reads
/// `#[blaze::limit(..)]` there reads `never` too.
fn clauses(p: *P) E!L {
    const mark = p.mark();
    var last: ?paths.Clause = null;
    while (paths.clauseAt(p, 0)) |clause| {
        if (last) |before| {
            if (@backingInt(clause) < @backingInt(before)) return p.fail(clause_order);
            if (clause == before) switch (clause) {
                .never => return p.fail("write one `never` with every effect, as in `never panic, alloc`"),
                .may => return p.fail("write one `may` with every effect, as in `may panic, alloc`"),
                .requires, .ensures => {},
            };
        }
        last = clause;
        const at = p.bump();
        try p.push(switch (clause) {
            .never => try p.add(at, .{ .clause = .{ .kind = .never, .words = try effectWords(p) } }),
            .may => try p.add(at, .{ .clause = .{ .kind = .may, .words = try effectWords(p) } }),
            .requires => blk: {
                const value = try condition(p);
                break :blk try p.add(at, .{ .condition = .{ .kind = .requires, .value = value, .end = p.at() } });
            },
            .ensures => blk: {
                p.entry = .yes;
                defer p.entry = .no;
                const body = try condition(p);
                const over = try p.add(at, .{ .expr_closure = .{
                    .binder = .{},
                    .flags = .{ .result = true },
                    .params = .{},
                    .ret = .none,
                    .body = body,
                } });
                break :blk try p.add(at, .{ .condition = .{ .kind = .ensures, .value = over, .end = p.at() } });
            },
        });
    }
    if (last != null and (p.tag() == .kw_where or p.tag() == .slash or paths.atUsing(p))) return p.fail(clause_order);
    return p.finish(mark);
}

/// `x: 0..100` is `x: usize requires x < 100`, and `-> 0..100` the same with `ensures`.
fn ranges(p: *P, params: L, ret: I) E!L {
    const mark = p.mark();
    for (0..params.len) |i| {
        const n = p.tree.list(params)[i];
        if (p.tree.tag(n) != .param) continue;
        const x = p.tree.as(.param, n);
        const pat = p.tree.promised(x.ty);
        if (pat == .none) continue;
        if (x.pat == .none or p.tree.tag(x.pat) != .pat_bind) {
            return p.fail("a parameter whose type is a range needs a name");
        }
        const at = p.tree.token(pat);
        const value = try p.add(at, .{ .expr_within = .{ .binding = x.pat, .pat = pat } });
        try p.push(try p.add(at, .{ .condition = .{ .kind = .requires, .value = value, .end = rangeEnd(p, x.ty) } }));
    }
    const pat = p.tree.promised(ret);
    if (pat != .none) {
        const at = p.tree.token(pat);
        const value = try p.add(at, .{ .expr_within = .{ .binding = .none, .pat = pat } });
        const over = try p.add(at, .{ .expr_closure = .{
            .binder = .{},
            .flags = .{ .result = true },
            .params = .{},
            .ret = .none,
            .body = value,
        } });
        try p.push(try p.add(at, .{ .condition = .{ .kind = .ensures, .value = over, .end = rangeEnd(p, ret) } }));
    }
    return p.finish(mark);
}

fn rangeEnd(p: *P, n: I) t.Token {
    return p.tree.as(.ty_pattern, p.tree.value(n)).bound.unwrap().?;
}

fn effectWords(p: *P) E!t.Range {
    const start = p.at();
    while (true) {
        if (!p.ident()) return p.fail("name an effect after `never` or `may`, such as `panic`, `alloc` or `block`");
        _ = p.bump();
        if (!p.eat(.comma) or p.tag() == .l_brace or p.tag() == .semi or paths.clauseAt(p, 0) != null) break;
    }
    return .{ .start = start, .end = p.at() };
}

fn condition(p: *P) E!I {
    const saved = p.setRow(null);
    defer p.row = saved;
    if (!expr.starts(p, true)) return p.fail("a condition follows `requires` and `ensures`, as in `requires n > 0`");
    // A `{` after it is the body.
    const value = try expr.rhs(p, true, 0);
    if (p.tag() == .comma) {
        return p.fail("one condition follows each `requires` and `ensures`: join two with `&&`, or repeat the word");
    }
    return value;
}

fn grantedBlock(p: *const P) bool {
    var i: u32 = 2;
    while (p.peek(i) != .r_paren) : (i += 1) if (p.peek(i) == .eof) return false;
    return p.peek(i + 1) == .l_brace;
}

fn members(p: *P, attrs: *L, home: Home) E!L {
    _ = try p.expect(.l_brace);
    attrs.* = try a.merge(p, attrs.*, try a.attrs(p, true));
    const list = try items(p, home);
    _ = try p.expect(.r_brace);
    return list;
}

pub fn item(p: *P, outer: L) E!I {
    return itemIn(p, outer, .module);
}

/// `fn f(..) yields T`. The word is a name everywhere else, and no other name can stand here.
fn atYields(p: *P) bool {
    return p.word("yields");
}

/// What each turn of a loop over a call gets. The body gives it with `yield`, and ends without a value.
fn yields(p: *P, flags: *t.FnFlags) E!I {
    if (!p.tokens.editionAt(p.pos).isBlaze()) {
        return p.fail(
            "write `gen fn f() -> T`, or move the package to Blaze 2027: this edition does not know `yields`",
        );
    }
    if (flags.is_async) return p.fail("remove async before fn: a function that yields can wait");
    if (flags.is_extern or flags.variadic) {
        return p.fail("remove extern: only a function with Rust's own convention can yield");
    }
    if (flags.is_const) return p.fail("remove const before fn: a function that yields runs only in the program");
    _ = p.bump();
    flags.is_gen = true;
    flags.yields = true;
    const each = try types.bindingType(p);
    if (p.tag() == .arrow) {
        return p.fail(
            "remove the result: a function that yields ends without a value, so yield the last one or write it into a `mut` parameter",
        );
    }
    return each;
}

fn sources(p: *P) E!L {
    _ = p.bump();
    const mark = p.mark();
    while (true) {
        if (p.tag() != .kw_self and !p.ident()) return p.fail("write a parameter or its field after `from`");
        const name = p.bump();
        const field: t.OptToken = if (p.eat(.dot)) p.opt(try p.name()) else .none;
        try p.push(try p.add(name, .{ .from_source = .{ .name = name, .field = field } }));
        if (!p.eat(.comma)) break;
    }
    return p.finish(mark);
}

fn functionBody(p: *P) E!I {
    if (p.full) return stmts.block(p, .plain, .none);
    const start = p.at();
    if (p.tag() != .l_brace) return p.fail("expected function body");
    _ = try p.group();
    return p.add(start, .{ .lazy_body = .{ .body = .{ .start = start, .end = p.at() } } });
}

fn itemIn(p: *P, outer: L, home: Home) E!I {
    try p.enter();
    defer p.leave();
    const at = p.at();
    var attrs = outer;
    if (p.word("test") and
        p.tokens.editionAt(p.pos).isBlaze() and
        (p.identAt(1) or p.peek(1) == .str_lit or p.peek(1) == .raw_str_lit))
    {
        if (home != .module) return p.fail("write a test in a module");
        _ = p.bump();
        if (!p.ident() or p.peek(1) != .l_brace) return p.fail("write a test as `test name { ... }`");
        const name = try p.name();
        const body = try functionBody(p);
        return p.add(at, .{ .item_fn = .{
            .attrs = attrs,
            .vis = .none,
            .flags = .{ .runner = true },
            .name = name,
            .abi = .none,
            .generics = .none,
            .params = .{},
            .ret = .none,
            .body = body,
        } });
    }
    const vis = try a.vis(p);
    var f: t.ItemFlags = .{};
    var ff: t.FnFlags = .{};
    var abi: t.OptToken = .none;
    var restriction: I = .none;
    var hazards: ?hazard.Set = null;
    while (true) {
        switch (p.tag()) {
            .kw_default => if (starts(p)) {
                f.is_default = true;
            } else break,
            .kw_auto => if (starts(p)) {
                f.is_auto = true;
            } else break,
            .kw_unsafe => {
                f.is_unsafe = true;
                if (p.peek(1) == .l_paren) {
                    _ = p.bump();
                    hazards = try hazard.grant(p);
                    continue;
                }
            },
            .kw_async => {
                try p.rustWaiting("remove async before fn and call it directly, any function can wait");
                ff.is_async = true;
            },
            .kw_gen => ff.is_gen = true,
            .kw_const => switch (p.peek(1)) {
                .kw_trait, .kw_impl, .kw_fn, .kw_unsafe, .kw_async, .kw_gen, .kw_extern, .kw_auto => f.is_const = true,
                else => break,
            },
            .kw_impl => {
                if (p.peek(1) != .l_paren or
                    !(p.peek(2) == .kw_in or
                        ((p.peek(2) == .kw_crate or p.peek(2) == .kw_self or p.peek(2) == .kw_super) and
                            p.peek(3) == .r_paren)))
                {
                    break;
                }
                restriction = try a.restricted(p, p.bump());
                continue;
            },
            .kw_extern => {
                _ = p.bump();
                if (p.eat(.kw_crate)) {
                    const name = if (p.tag() == .kw_self) p.bump() else try p.name();
                    const rename = try alias(p);
                    _ = try p.expect(.semi);
                    return p.add(at, .{ .item_extern_crate = .{
                        .attrs = attrs,
                        .vis = vis,
                        .name = name,
                        .rename = rename,
                    } });
                }
                ff.is_extern = true;
                if (p.tag() == .str_lit or p.tag() == .raw_str_lit) abi = p.opt(p.bump());
                if (p.tag() == .l_brace) {
                    const list = try members(p, &attrs, .foreign);
                    return p.add(at, .{ .item_foreign_mod = .{
                        .attrs = attrs,
                        .vis = vis,
                        .flags = f,
                        .abi = abi,
                        .items = list,
                    } });
                }
                continue;
            },
            else => if (p.word("final") and starts(p)) {
                ff.is_final = true;
            } else if (p.word("safe") and starts(p)) {
                f.is_safe = true;
            } else break,
        }
        _ = p.bump();
    }
    if (types.atPureFn(p)) {
        ff.pure = true;
        _ = p.bump();
    }
    if (restriction != .none and p.tag() != .kw_trait) return p.fail("expected trait after impl restriction");
    if (hazards != null and p.tag() != .kw_fn) return p.fail("only a function or a block names hazards");
    if (p.eat(.kw_fn)) {
        ff.names_hazard = f.is_unsafe and hazards != null;
        ff.is_const = f.is_const;
        ff.is_safe = f.is_safe;
        ff.is_unsafe = f.is_unsafe;
        ff.is_default = f.is_default;
        if (f.is_unsafe and hazards == null) {
            hazards = if (p.tokens.editionAt(@backingInt(at)).isBlaze())
                return p.fail(hazard.unnamed)
            else
                .{ .contract = true };
        }
        const name = try p.name();
        const g = try G.begin(p);
        var params = try types.parameters(p, &ff, if (home == .foreign) .foreign else .item, abi);
        const ret: I = if (p.eat(.arrow)) blk: {
            try types.returned(p);
            break :blk try types.signed(p);
        } else if (atYields(p)) try yields(p, &ff) else try types.failing(p, p.at(), .none);
        const from: L = if (ret != .none and
            p.word("from") and
            @import("../edition.zig").enabled(.modes, p.tokens.editionAt(p.pos))) try sources(p) else .{};
        var generics: ?I = if (p.tag() == .kw_where) try g.finish(p) else null;
        const using: t.OptToken = if (paths.atUsing(p)) p.opt(p.bump()) else .none;
        if (using != .none and ff.variadic) return p.fail("a function takes either `...` or `using` parameters");
        if (using != .none) params = try types.usingParameters(p, params);
        if (generics == null and p.tag() == .kw_where) generics = try g.finish(p);
        const effects = try types.effectRow(p);
        attrs = try a.merge(p, try a.merge(p, attrs, try ranges(p, params, ret)), try clauses(p));
        const signature = generics orelse try g.finish(p);
        const body: I = if (p.eat(.semi)) .none else try functionBody(p);
        return p.add(at, .{ .item_fn = .{
            .attrs = attrs,
            .vis = vis,
            .flags = ff,
            .name = name,
            .abi = abi,
            .hazards = hazards orelse .{},
            .generics = signature,
            .params = params,
            .ret = ret,
            .from = from,
            .effects = effects,
            .using = using,
            .body = body,
        } });
    }
    if (ff.is_async or ff.is_gen or ff.is_extern) return p.fail("expected function after qualifiers");
    if (p.eat(.kw_mod)) {
        const name = try p.name();
        const file = p.eat(.semi);
        const list: L = if (file) .{} else try members(p, &attrs, .module);
        return p.add(at, .{ .item_mod = .{
            .attrs = attrs,
            .vis = vis,
            .flags = f,
            .name = name,
            .inline_ = if (file) .file else .inline_,
            .items = list,
        } });
    }
    if (p.eat(.kw_use)) {
        const tree = try useTree(p);
        _ = try p.expect(.semi);
        return p.add(at, .{ .item_use = .{ .attrs = attrs, .vis = vis, .tree = tree } });
    }
    if (p.eat(.kw_impl)) {
        // Distinguish projected self types from parameter lists.
        const projection = p.tag() == .lt and switch (p.peek(1)) {
            .kw_const, .lifetime, .pound, .gt => false,
            else => switch (p.peek(2)) {
                .colon, .gt, .comma, .eq => false,
                else => true,
            },
        };
        const g: G = if (projection) .{ .at = p.at(), .params = .{}, .explicit = false } else try G.begin(p);
        if (p.tokens.extensions and p.ident() and p.peek(1) == .colon) {
            return p.fail("implement the trait on a wrapper type");
        }
        if (p.eat(.kw_const)) f.is_const = true;
        if (p.tag() == .bang and p.peek(1) != .l_brace and p.peek(1) != .kw_where and p.peek(1) != .kw_for) {
            f.is_negative = p.eat(.bang);
        }
        var self = try types.ty(p);
        var trait: I = .none;
        if (p.eat(.kw_for)) {
            if (p.tree.tag(self) != .ty_path) return p.fail("expected trait path");
            trait = p.tree.as(.ty_path, self).path;
            self = try types.ty(p);
        }
        const generics = try g.finish(p);
        if (paths.atUsing(p)) return p.fail("store the capability in a field of a wrapper type");
        const list = try members(p, &attrs, .associated);
        return p.add(at, .{ .item_impl = .{
            .attrs = attrs,
            .vis = vis,
            .flags = f,
            .generics = generics,
            .trait = trait,
            .self = self,
            .items = list,
        } });
    }
    if (p.tag() == .kw_static or p.tag() == .kw_const) {
        const is_static = p.tag() == .kw_static;
        const infer = !is_static and home == .module and p.tokens.editionAt(p.pos) == .blaze2027;
        _ = p.bump();
        if (is_static) f.is_mut = p.eat(.kw_mut);
        const name = try p.name();
        const g = try G.begin(p);
        const ty: I = if (infer and p.tag() == .eq) .none else blk: {
            _ = try p.expect(.colon);
            break :blk try types.ty(p);
        };
        const generics = try g.finish(p);
        const value: I = if (p.eat(.eq)) try expr.expr(p) else .none;
        _ = try p.expect(.semi);
        if (is_static) {
            if (generics != .none) return p.fail("generic static");
            return p.add(at, .{ .item_static = .{
                .attrs = attrs,
                .vis = vis,
                .flags = f,
                .name = name,
                .ty = ty,
                .value = value,
            } });
        }
        return p.add(at, .{ .item_const = .{
            .attrs = attrs,
            .vis = vis,
            .flags = f,
            .name = name,
            .generics = generics,
            .ty = ty,
            .value = value,
        } });
    }
    const sealed: t.Seal = if (sealedItem(p)) .yes else .no;
    if (sealed == .yes) _ = p.bump();
    const modern = p.tokens.editionAt(p.pos) == .blaze2027;
    if (p.tag() == .kw_trait or p.tag() == .kw_type) {
        const is_trait = p.tag() == .kw_trait;
        _ = p.bump();
        const name = try p.name();
        const g = try G.begin(p);
        const alias_trait = is_trait and p.eat(.eq);
        const bounds: L = if (alias_trait or p.eat(.colon)) try paths.bounds(p) else .{};
        if (is_trait) {
            const generics = try g.finish(p);
            if (alias_trait) {
                _ = try p.expect(.semi);
                return p.add(at, .{ .item_trait_alias = .{
                    .attrs = attrs,
                    .vis = vis,
                    .name = name,
                    .generics = generics,
                    .bounds = bounds,
                } });
            }
            const list = try members(p, &attrs, .associated);
            return p.add(at, .{ .item_trait = .{
                .attrs = attrs,
                .vis = vis,
                .impl_vis = restriction,
                .name = name,
                .flags = f,
                .generics = generics,
                .bounds = bounds,
                .items = list,
            } });
        }
        const before = p.tag() == .kw_where;
        var generics: I = if (before) try g.finish(p) else .none;
        if (modern and bounds.len == 0 and p.tag() == .l_paren) {
            const fields = try data(p, .product);
            if (!before) generics = try g.finishWhere(p, true);
            return p.add(at, .{ .item_struct = .{
                .attrs = attrs,
                .vis = vis,
                .name = name,
                .generics = generics,
                .data = fields,
                .sealed = sealed,
            } });
        }
        if (sealed == .yes) return p.fail("write a sealed type with fields in parentheses");
        if (modern and bounds.len == 0 and p.tag() == .l_brace) {
            if (!before) generics = try g.finish(p);
            const forms = try variants(p, .product);
            return p.add(at, .{ .item_enum = .{
                .attrs = attrs,
                .vis = vis,
                .name = name,
                .generics = generics,
                .variants = forms,
            } });
        }
        const ty: I = if (p.eat(.eq)) try types.ty(p) else .none;
        if (!before) generics = try g.finish(p);
        _ = try p.expect(.semi);
        return p.add(at, .{ .item_type = .{
            .attrs = attrs,
            .vis = vis,
            .name = name,
            .flags = f,
            .generics = generics,
            .bounds = bounds,
            .ty = ty,
        } });
    }
    if (p.tag() == .kw_struct or p.tag() == .kw_enum or (p.tag() == .kw_union and starts(p))) {
        const kind = p.tag();
        const style: Style = if (modern and kind != .kw_union) .upgrade else .rust;
        if (style == .upgrade) {
            if (p.changes == null) {
                if (kind == .kw_struct) {
                    return p.fail("write `type S(x: T)`, `type S(T)` or `type S()` instead of `struct`");
                }
                return p.fail("write `type E { A | B(T) | C(x: T) }` instead of `enum`");
            }
            try p.replaceToken(if (kind == .kw_struct) "struct" else "enum", "type");
        }
        _ = p.bump();
        const name = try p.name();
        const g = try G.begin(p);
        const tuple = p.tag() == .l_paren;
        const tup: I = if (tuple) try data(p, style) else .none;
        const generics = try g.finish(p);
        if (kind == .kw_enum) {
            const forms = try variants(p, style);
            return p.add(at, .{ .item_enum = .{
                .attrs = attrs,
                .vis = vis,
                .name = name,
                .generics = generics,
                .variants = forms,
            } });
        }
        const record = p.tag() == .l_brace;
        const fields = if (tuple) tup else try data(p, style);
        if (!record) {
            if (style == .upgrade) try p.replaceToken(";", if (tuple) "" else "()");
            _ = try p.expect(.semi);
        }
        if (kind == .kw_union) {
            return p.add(at, .{ .item_union = .{
                .attrs = attrs,
                .vis = vis,
                .name = name,
                .generics = generics,
                .data = fields,
                .sealed = sealed,
            } });
        }
        return p.add(at, .{ .item_struct = .{
            .attrs = attrs,
            .vis = vis,
            .name = name,
            .generics = generics,
            .data = fields,
            .sealed = sealed,
        } });
    }
    if (p.word("reuse") and p.peek(1) != .bang and p.peek(1) != .colon_colon) {
        _ = p.bump();
        const path = try paths.path(p, .expr);
        const rename = try alias(p);
        const body: I = if (p.eat(.semi)) .none else try stmts.block(p, .plain, .none);
        return p.add(at, .{ .item_reuse = .{
            .attrs = attrs,
            .vis = vis,
            .path = path,
            .rename = rename,
            .body = body,
        } });
    }
    if (p.word("macro")) {
        _ = p.bump();
        const name = try p.name();
        const start = p.at();
        if (p.tag() == .l_paren) _ = try p.group();
        if (p.tag() != .l_brace) return p.fail("expected macro definition");
        _ = try p.group();
        return p.add(at, .{ .item_macro = .{
            .attrs = attrs,
            .vis = vis,
            .name = name,
            .body = .{ .start = start, .end = p.at() },
        } });
    }
    if (vis != .none) return p.fail("expected item after visibility");
    if (p.tag() == .kw_macro_rules and starts(p)) {
        _ = p.bump();
        _ = p.bump();
        const name = try p.name();
        const braces = p.tag() == .l_brace;
        const body = try p.group();
        if (!braces) _ = try p.expect(.semi);
        return p.add(at, .{ .item_macro_rules = .{ .attrs = attrs, .name = name, .body = body } });
    }
    const path = try paths.path(p, .simple);
    _ = try p.expect(.bang);
    const braces = p.tag() == .l_brace;
    const open = p.at();
    const args = try p.group();
    if (!braces) _ = try p.expect(.semi);
    return p.add(at, .{ .item_macro_call = .{ .attrs = attrs, .path = path, .open = open, .args = args } });
}

const G = struct {
    at: t.Token,
    params: L,
    explicit: bool,

    fn begin(p: *P) E!G {
        const at = p.at();
        const explicit = p.tag() == .lt;
        return .{ .at = at, .explicit = explicit, .params = try paths.params(p) };
    }

    fn finish(g: G, p: *P) E!I {
        return g.finishWhere(p, false);
    }

    fn finishWhere(g: G, p: *P, trailing: bool) E!I {
        const at = p.at();
        const where_ = try paths.whereClause(p, trailing);
        if (!g.explicit and at == p.at()) return .none;
        return p.add(g.at, .{ .generics = .{ .params = g.params, .where_ = where_ } });
    }
};

const Style = enum { rust, upgrade, product };

fn variants(p: *P, style: Style) E!L {
    _ = try p.expect(.l_brace);
    const m = p.mark();
    while (p.tag() != .r_brace) {
        const form = try variant(p, style);
        try p.push(form);
        if (style == .upgrade) {
            const tagged = p.tree.as(.variant, form).discriminant != .none;
            if (p.tag() == .comma) {
                const last = p.peek(1) == .r_brace;
                try p.replaceToken(",", if (tagged) (if (last) ")" else ") | ") else if (last) "" else " | ");
            } else if (tagged) try p.replaceToken("}", ")}");
        }
        if (!p.eat(if (style == .product) .pipe else .comma)) break;
    }
    _ = try p.expect(.r_brace);
    return p.finish(m);
}

fn variant(p: *P, style: Style) E!I {
    const attrs = try a.attrs(p, false);
    const at = p.at();
    const vis = try a.vis(p);
    const name = try p.name();
    const fields = try data(p, style);
    // Protect old tag expressions from the new separator, including bitwise OR.
    if (style == .upgrade and p.tag() == .eq) try p.replaceToken("=", "= (");
    const value: I = if (p.eat(.eq))
        try expr.rhs(p, false, if (style == .product) expr.bit_or_prec + 1 else 0)
    else
        .none;
    return p.add(at, .{ .variant = .{
        .attrs = attrs,
        .vis = vis,
        .name = name,
        .data = fields,
        .discriminant = value,
    } });
}

fn data(p: *P, style: Style) E!I {
    const at = p.at();
    const round = p.eat(.l_paren);
    if (!round and p.tag() == .l_brace) {
        if (style == .product) return p.fail("write the fields of a form in parentheses");
        if (style == .upgrade) try p.replaceToken("{", "(");
    }
    if (!round and !p.eat(.l_brace)) return p.add(at, .{ .data_unit = .{} });
    const end: @import("tokens.zig").Tag = if (round) .r_paren else .r_brace;
    var tuple = round;
    const m = p.mark();
    while (p.tag() != end) {
        const attrs = try a.attrs(p, false);
        const start = p.at();
        const vis = try a.vis(p);
        if (style == .product and
            round and
            p.mark() == m and
            (p.namedElement(0) or p.tag() == .kw_unsafe and p.peek(2) == .colon))
        {
            tuple = false;
        }
        const flags: t.ItemFlags = .{ .is_unsafe = !tuple and p.eat(.kw_unsafe) };
        const seal_field =
            "`sealed` applies to the whole struct or union. Split it into two types to seal only some fields";
        const marked = sealWord(p);
        if (marked and !tuple and p.peek(1) != .colon) return p.fail(seal_field);
        const name: t.OptToken = if (tuple) .none else p.opt(try p.name());
        if (!tuple) _ = try p.expect(.colon);
        const ty = try types.ty(p);
        // A tuple field may itself have a type named `sealed`.
        if (tuple and marked and p.tag() != end and p.tag() != .comma and p.tag() != .eq) return p.fail(seal_field);
        const default: I = if (p.eat(.eq)) try expr.expr(p) else .none;
        try p.push(try p.add(start, .{ .field = .{
            .attrs = attrs,
            .vis = vis,
            .name = name,
            .flags = flags,
            .ty = ty,
            .default = default,
        } }));
        if (!p.eat(.comma)) break;
    }
    if (style == .upgrade and end == .r_brace) try p.replaceToken("}", ")");
    if (!p.eat(end)) return p.fail("expected closing field delimiter");
    const fields = try p.finish(m);
    return p.add(
        at,
        if (tuple) .{ .data_tuple = .{ .fields = fields } } else .{ .data_record = .{ .fields = fields } },
    );
}

fn alias(p: *P) E!t.OptToken {
    return if (p.eat(.kw_as)) p.opt(try p.name()) else .none;
}

fn useTree(p: *P) E!I {
    try p.enter();
    defer p.leave();
    const at = p.at();
    var prefix: I = .none;
    if (p.tag() == .colon_colon and (p.peek(1) == .star or p.peek(1) == .l_brace)) {
        _ = p.bump();
        prefix = try p.add(at, .{ .path = .{ .global = .yes, .qself = .none, .trait_len = 0, .segments = .{} } });
    } else if (p.tag() != .star and p.tag() != .l_brace) {
        prefix = try paths.path(p, .simple);
        if (!p.eat(.colon_colon)) {
            return p.add(at, .{ .use_tree = .{
                .prefix = prefix,
                .kind = .simple,
                .rename = try alias(p),
                .children = .{},
            } });
        }
    }
    if (p.eat(.star)) {
        return p.add(at, .{ .use_tree = .{ .prefix = prefix, .kind = .glob, .rename = .none, .children = .{} } });
    }
    _ = try p.expect(.l_brace);
    const m = p.mark();
    while (p.tag() != .r_brace) {
        try p.push(try useTree(p));
        if (!p.eat(.comma)) break;
    }
    _ = try p.expect(.r_brace);
    return p.add(at, .{ .use_tree = .{
        .prefix = prefix,
        .kind = .nested,
        .rename = .none,
        .children = try p.finish(m),
    } });
}
