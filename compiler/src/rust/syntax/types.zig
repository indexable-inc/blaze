//! Types and signatures share parameter parsing with item declarations.
const P = @import("parse.zig").Parser;
const E = @import("parse.zig").Error;
const t = @import("tree.zig");
const Tag = @import("tokens.zig").Tag;
const paths = @import("paths.zig");
const patterns = @import("patterns.zig");
const expr = @import("expr.zig");

pub fn ty(p: *P) E!t.Index {
    const at = p.at();
    const bar = p.bar;
    defer p.bar = bar;
    p.bar = false;
    return failing(p, at, try set(p));
}

/// `T ! E` once `T` is read, which is none where nothing stands before the `!`. The errors reach as far as a set can:
/// `T ! A | B` is `T ! (A | B)`.
pub fn failing(p: *P, at: t.Token, ok: t.Index) E!t.Index {
    if (p.tag() != .bang or !signature(p)) return ok;
    _ = p.bump();
    if (!opens(p, 0)) return p.fail("the type of the error follows `!`, as in `-> T ! Missing`");
    const err = if (p.bar) try maybe(p, true) else try set(p);
    if (p.tag() == .bang) return p.fail("a type has one `!`: put the inner one in parentheses, as in `(T ! A) ! B`");
    return p.add(at, .{ .ty_fails = .{ .ok = ok, .err = err } });
}

fn signature(p: *const P) bool {
    return @import("../edition.zig").enabled(.signature, p.tokens.editionAt(p.pos));
}

/// What follows `->`. `! E` would be the type `!` and a name after it.
pub fn returned(p: *P) E!void {
    if (p.tag() == .bang and signature(p) and opens(p, 1))
        return p.fail(
            "write `-> Never ! E` for a function that only gives an error, or leave the arrow out, as in `fn f() ! E`, for one that gives nothing",
        );
}

/// Whether a type can start at the token, which starts no clause of a signature.
fn opens(p: *const P, offset: u32) bool {
    if (paths.clauseAt(p, offset) != null or p.wordAt(offset, "using")) return false;
    return switch (p.peek(offset)) {
        .l_paren,
        .l_bracket,
        .amp,
        .amp_amp,
        .star,
        .bang,
        .lt,
        .colon_colon,
        .kw_Self,
        .kw_self,
        .kw_crate,
        .kw_super,
        .kw_dyn,
        .kw_impl,
        .kw_fn,
        => true,
        else => p.identAt(offset),
    };
}

/// One type and the `?` after it. Behind a reference both readings make sense, so neither is taken.
fn maybe(p: *P, plus: bool) E!t.Index {
    const at = p.at();
    var inner = try parse(p, plus);
    while (p.tag() == .question and signature(p)) {
        switch (p.tree.tag(inner)) {
            .ty_ref,
            .ty_ptr,
            => return p.fail(
                "write `(&T)?` for a reference that may be missing, or `&(T?)` for a reference to a value that may be",
            ),
            .ty_pattern => return p.fail(
                "a range cannot stand before `?` yet: write the integer type, and check the value where there is one",
            ),
            .ty_impl, .ty_dyn => return p.fail("put the type before `?` in parentheses, as in `(impl Read)?`"),
            else => {},
        }
        _ = p.bump();
        inner = try p.add(at, .{ .ty_maybe = .{ .ty = inner } });
    }
    return inner;
}

fn set(p: *P) E!t.Index {
    const at = p.at();
    const first = try maybe(p, true);
    if (p.tag() != .pipe or !p.tokens.extensions) return first;
    if (p.tree.promised(first) != .none) return p.fail("a range cannot be one of several types");
    const mark = p.mark();
    try p.push(first);
    while (p.eat(.pipe)) try p.push(try maybe(p, true));
    return p.add(at, .{ .ty_union = .{ .elems = try p.finish(mark) } });
}

// The closing bar belongs to the closure. A union here needs parentheses.
pub fn closureParam(p: *P) E!t.Index {
    const at = p.at();
    p.bar = true;
    defer p.bar = false;
    return failing(p, at, try maybe(p, true));
}

pub fn noPlus(p: *P) E!t.Index {
    return parse(p, false);
}

/// What a function type or a bound such as `Fn(A) -> T ! E` gives. The `!` and the `?` belong to it and not to what is
/// around it.
pub fn answer(p: *P) E!t.Index {
    const at = p.at();
    return failing(p, at, try maybe(p, false));
}

pub fn cast(p: *P) E!t.Index {
    const bar = p.bar;
    defer p.bar = bar;
    p.bar = true;
    return noPlus(p);
}

fn parse(p: *P, plus: bool) E!t.Index {
    try p.enter();
    defer p.leave();
    const at = p.at();
    const bound = p.bound;
    p.bound = false;
    const captured = p.tag() == .open_none;
    const base = try primary(p, plus);
    // Bounds took every `+` that they can have. A captured type is whole, and what follows it is the macro's.
    if (plus and !captured and p.begins(.plus)) return p.fail(expected_path);
    if (bound and p.tree.tag(base) == .ty_pattern) {
        return p.add(at, .{ .ty_pattern = .{
            .ty = .none,
            .pat = p.tree.as(.ty_pattern, base).pat,
            .bound = p.opt(p.at()),
        } });
    }
    if (p.tokens.extensions and p.word("via")) return p.fail("use a wrapper type instead of `via`");
    if (plus and p.word("is")) {
        // Rust has no const block at the end of `pattern_type!(u32 is 0..=9)`. A macro can get the pattern from another
        // edition, so the keyword decides.
        const reader: patterns.Reader = if (p.tokens.editionAt(p.pos).isBlaze()) .type else .any;
        _ = p.bump();
        if (p.tag() == .bang and p.wordAt(1, "null")) {
            _ = p.bump();
            return p.add(at, .{ .ty_pattern = .{
                .ty = base,
                .pat = .none,
                .non_null = @fromBackingInt(@backingInt(p.bump())),
            } });
        }
        const pat = try patterns.singleFor(p, reader);
        return p.add(at, .{ .ty_pattern = .{
            .ty = base,
            .pat = pat,
            .bound = if (bound and p.tree.tag(pat) == .pat_range) p.opt(p.at()) else .none,
        } });
    }
    return base;
}

/// Also used in generic arguments, where a lone literal is a constant.
pub fn countRange(p: *const P, offset: u32) bool {
    const digits = offset + @intFromBool(p.peek(offset) == .minus);
    return p.peek(digits) == .int_lit and
        (p.peek(digits + 1) == .dot_dot or p.peek(digits + 1) == .dot_dot_eq) and
        p.tokens.editionAt(p.pos + offset) == .blaze2027;
}

/// The type of a parameter or of an answer.
pub fn signed(p: *P) E!t.Index {
    p.bound = p.tokens.editionAt(p.pos) == .blaze2027;
    defer p.bound = false;
    return bindingType(p);
}

/// Only a binding or a return has a program point at which to measure a place.
pub fn bindingType(p: *P) E!t.Index {
    if (!countRange(p, 0) or p.tag() == .minus or p.peek(1) != .dot_dot or p.peek(3) != .dot or
        !(p.identAt(2) or p.peek(2) == .kw_self)) return ty(p);
    const at = p.at();
    const start = try p.add(at, .{ .pat_lit = .{ .value = try expr.literal(p) } });
    _ = try p.expect(.dot_dot);
    const end = try expr.rhs(p, true, 14);
    if (p.tree.tag(end) != .expr_method or p.tree.as(.expr_method, end).args.len != 0 or
        p.tree.tag(p.tree.as(.expr_method, end).receiver) != .expr_path)
        return p.fail("write a measure with no arguments, as in 0..xs.len()");
    if (p.tag() == .bang) return p.fail("a measured range cannot stand before `!` yet: write `usize ! E`");
    const pat = try p.add(at, .{ .pat_range = .{ .start = start, .end = end, .kind = .half_open } });
    return p.add(at, .{ .ty_pattern = .{ .ty = .none, .pat = pat } });
}

fn primary(p: *P, plus: bool) E!t.Index {
    const at = p.at();
    if (countRange(p, 0)) {
        const pat = try patterns.singleFor(p, .type);
        return p.add(at, .{ .ty_pattern = .{ .ty = .none, .pat = pat } });
    }
    switch (p.tag()) {
        .open_none => {
            _ = p.bump();
            const inner = try ty(p);
            _ = try p.expect(.close_none);
            return inner;
        },
        .l_brace, .l_paren => if (p.tag() == .l_paren or p.tokens.editionAt(p.pos).isBlaze()) {
            const legacy = p.tag() == .l_brace;
            if (legacy and p.changes == null) return p.fail("write record types with parentheses, as in (a: T)");
            if (!legacy and !p.namedElement(1)) return tuple(p, plus);
            if (legacy) try p.changeRecord(false, "(");
            const close: Tag = if (legacy) .r_brace else .r_paren;
            _ = p.bump();
            const mark = p.mark();
            while (p.tag() != close) {
                const name = try p.name();
                _ = try p.expect(.colon);
                const field = try ty(p);
                const default: t.Index = if (p.eat(.eq)) try expr.expr(p) else .none;
                try p.push(try p.add(name, .{ .field = .{
                    .attrs = .{},
                    .vis = .none,
                    .name = p.opt(name),
                    .flags = .{},
                    .ty = field,
                    .default = default,
                } }));
                if (!p.eat(.comma)) break;
            }
            if (legacy) try p.changeRecord(false, ")");
            _ = try p.expect(close);
            return p.add(at, .{ .ty_record = .{ .elems = try p.finish(mark) } });
        },
        .kw_const => if (p.tokens.editionAt(p.pos).isBlaze() and p.peek(1) == .l_brace) {
            _ = p.bump();
            return p.add(at, .{ .ty_const = .{ .value = try @import("stmts.zig").block(p, .plain, .none) } });
        },
        .bang => return p.add(p.bump(), .{ .ty_never = .{} }),
        .amp, .amp_amp => {
            _ = try p.expect(.amp);
            const lifetime = takeLifetime(p);
            const mutability = takeMut(p);
            return p.add(at, .{ .ty_ref = .{ .lifetime = lifetime, .mutability = mutability, .ty = try noPlus(p) } });
        },
        .star => {
            _ = p.bump();
            const mutability = takeMut(p);
            if (mutability == .not) _ = try p.expect(.kw_const);
            return p.add(at, .{ .ty_ptr = .{ .mutability = mutability, .ty = try noPlus(p) } });
        },
        .l_bracket => {
            _ = p.bump();
            const elem = try ty(p);
            if (p.eat(.r_bracket)) return p.add(at, .{ .ty_slice = .{ .elem = elem } });
            _ = try p.expect(.semi);
            const len = try expr.expr(p);
            _ = try p.expect(.r_bracket);
            return p.add(at, .{ .ty_array = .{ .elem = elem, .len = len } });
        },
        .kw_impl => {
            _ = p.bump();
            return p.add(at, .{ .ty_impl = .{ .bounds = try explicitBounds(p, plus) } });
        },
        .kw_unsafe => if (p.peek(1) == .lt) {
            _ = p.bump();
            const binder = try paths.params(p);
            return p.add(at, .{ .ty_unsafe_binder = .{ .binder = binder, .ty = try parse(p, plus) } });
        },
        .lifetime, .question, .kw_async => {
            if (p.tag() == .lifetime and !p.beginsAt(1, .plus)) {
                return p.fail("expected type, found lifetime");
            }
            return p.add(at, .{ .ty_dyn = .{ .bounds = try objectBounds(p, plus), .bare = .yes } });
        },
        else => {},
    }
    if (p.word("_")) return p.add(p.bump(), .{ .ty_infer = .{} });
    if (p.word("typeof")) {
        _ = p.bump();
        _ = try p.expect(.l_paren);
        const value = try expr.expr(p);
        _ = try p.expect(.r_paren);
        return p.add(at, .{ .ty_typeof = .{ .value = value } });
    }
    if (p.tag() == .kw_dyn or (p.word("dyn") and dynIn2015(p.peek(1)))) {
        _ = p.bump();
        if (p.tag() == .star) return p.fail("unsupported dyn* type");
        return p.add(at, .{ .ty_dyn = .{ .bounds = try explicitBounds(p, plus), .bare = .no } });
    }
    const has_binder = p.tag() == .kw_for;
    const binder = if (has_binder) try paths.binder(p) else t.List{};
    if (atPureFn(p)) return function(p, at, binder);
    switch (p.tag()) {
        .kw_unsafe, .kw_extern, .kw_fn => return function(p, at, binder),
        else => {},
    }
    const path = try paths.path(p, .ty);
    // Blaze 2027 has no macros of its own that give a type, and there `!` separates a value from its errors.
    if (!has_binder and p.tag() == .bang and !signature(p)) {
        _ = p.bump();
        const open = p.at();
        return p.add(at, .{ .ty_macro = .{ .path = path, .open = open, .args = try p.group() } });
    }
    if (has_binder or (plus and p.begins(.plus))) {
        const bound = try paths.traitBound(p, at, .{ .binder = binder, .flags = .{}, .path = path });
        return bareObject(p, plus, at, bound);
    }
    return p.add(at, .{ .ty_path = .{ .path = path } });
}

fn takeLifetime(p: *P) t.OptToken {
    return if (p.tag() == .lifetime) p.opt(p.bump()) else .none;
}

fn takeMut(p: *P) t.Mutability {
    return if (p.eat(.kw_mut)) .mut else .not;
}

fn dynIn2015(next: Tag) bool {
    return switch (next) {
        .kw_for, .kw_Self, .kw_self, .kw_super, .kw_crate, .lifetime, .question, .l_paren => true,
        else => @import("tokens.zig").isIdentLike(next),
    };
}

fn tuple(p: *P, plus: bool) E!t.Index {
    const at = p.bump();
    if (p.eat(.r_paren)) return p.add(at, .{ .ty_tuple = .{ .elems = .{} } });
    const first = try ty(p);
    if (p.tag() == .r_paren and plus and p.beginsAt(1, .plus)) {
        const bound = try parenthesizedBound(p, at, first);
        _ = p.bump();
        return bareObject(p, plus, at, bound);
    }
    if (p.eat(.r_paren)) return p.add(at, .{ .ty_paren = .{ .ty = first } });
    const mark = p.mark();
    try p.push(first);
    while (p.eat(.comma) and p.tag() != .r_paren) try p.push(try ty(p));
    _ = try p.expect(.r_paren);
    return p.add(at, .{ .ty_tuple = .{ .elems = try p.finish(mark) } });
}

const expected_path = "expected a path on the left-hand side of `+`";

fn parenthesizedBound(p: *P, at: t.Token, inner: t.Index) E!t.Index {
    if (p.tree.tag(inner) == .ty_path) {
        const path = p.tree.as(.ty_path, inner).path;
        return paths.traitBound(p, at, .{ .binder = .{}, .flags = .{}, .path = path });
    }
    if (p.tree.tag(inner) != .ty_dyn) return p.fail(expected_path);
    const object = p.tree.as(.ty_dyn, inner);
    // `(A +)` has one bound too, but the parentheses contain a list.
    if (object.bare == .no or object.bounds.len != 1 or p.tokens.tags[p.pos - 1] == .plus)
        return p.fail(expected_path);
    const bound = p.tree.list(object.bounds)[0];
    if (p.tree.tag(bound) != .bound_trait) return p.fail(expected_path);
    return bound;
}

fn bareObject(p: *P, plus: bool, at: t.Token, first: t.Index) E!t.Index {
    const bounds = if (plus) try paths.moreBounds(p, first) else try p.tree.addList(p.a, &.{first});
    return p.add(at, .{ .ty_dyn = .{ .bounds = bounds, .bare = .yes } });
}

fn explicitBounds(p: *P, plus: bool) E!t.List {
    const bounds = try objectBounds(p, plus);
    if (!plus and p.begins(.plus)) return p.fail("ambiguous `+` in a type: put the type in parentheses");
    return bounds;
}

fn objectBounds(p: *P, plus: bool) E!t.List {
    const first = try paths.singleBound(p);
    if (plus) return paths.moreBounds(p, first);
    return p.tree.addList(p.a, &.{first});
}

pub fn atPureFn(p: *const P) bool {
    return p.tokens.extensions and p.word("pure") and p.peek(1) == .kw_fn;
}

fn function(p: *P, at: t.Token, binder: t.List) E!t.Index {
    var flags: t.FnFlags = .{};
    if (atPureFn(p)) {
        _ = p.bump();
        flags.pure = true;
    }
    flags.is_unsafe = p.eat(.kw_unsafe);
    flags.is_extern = p.eat(.kw_extern);
    const abi: t.OptToken = if (flags.is_extern and (p.tag() == .str_lit or p.tag() == .raw_str_lit))
        p.opt(p.bump())
    else
        .none;
    _ = try p.expect(.kw_fn);
    const params = try parameters(p, &flags, .bare, abi);
    const start = p.at();
    const arrow = p.eat(.arrow);
    if (arrow) try returned(p);
    const ret = if (arrow) try answer(p) else try failing(p, start, .none);
    return p.add(at, .{ .ty_fn = .{ .binder = binder, .flags = flags, .abi = abi, .params = params, .ret = ret } });
}

pub const Signature = enum { bare, foreign, item };

fn explicitAbi(p: *P, abi: t.OptToken) E!Signature {
    const tok = abi.unwrap() orelse return .foreign;
    const symbols = p.tokens.symbols orelse return p.fail("missing ABI spelling");
    const literal = symbols.get(p.tokens.text.at(@backingInt(tok)));
    // Match the quoted part of ordinary and raw strings as items/signature does.
    const mem = @import("std").mem;
    const start = mem.findScalar(u8, literal, '"') orelse return p.fail("expected quoted ABI");
    const end = mem.findScalarLast(u8, literal, '"') orelse return p.fail("expected quoted ABI");
    return if (end > start and mem.eql(u8, literal[start + 1 .. end], "Rust")) .item else .foreign;
}

pub fn parameters(p: *P, flags: *t.FnFlags, context: Signature, abi: t.OptToken) E!t.List {
    var kind = context;
    var check_abi = context == .item and flags.is_extern;
    _ = try p.expect(.l_paren);
    const mark = p.mark();
    var first = true;
    while (p.tag() != .r_paren) {
        if (flags.variadic) return p.fail("variadic parameter must be last");
        const attrs = try @import("attrs.zig").attrs(p, false);
        const enabled = @import("../edition.zig").enabled(.modes, p.tokens.editionAt(p.pos));
        if (enabled and check_abi) {
            kind = try explicitAbi(p, abi);
            check_abi = false;
        }
        const modes = enabled and kind == .item;
        if (first and kind != .bare and isReceiver(p, modes)) {
            try p.push(try receiver(p, attrs, modes));
        } else {
            try p.push(try parameter(p, attrs, flags, kind, modes));
        }
        first = false;
        if (!p.eat(.comma)) break;
    }
    _ = try p.expect(.r_paren);
    return p.finish(mark);
}

/// `using a: &A, mut b: &mut B` adds parameters that callers fill by type.
pub fn usingParameters(p: *P, params: t.List) E!t.List {
    const mark = p.mark();
    for (0..params.len) |i| try p.push(p.tree.list(params)[i]);
    while (true) {
        const at = p.at();
        const mutable = p.eat(.kw_mut);
        const name = try p.name();
        const pat = try p.add(name, .{ .pat_bind = .{ .name = name, .flags = .{ .is_mut = mutable }, .sub = .none } });
        _ = try p.expect(.colon);
        try p.push(try p.add(at, .{ .param = .{ .attrs = .{}, .pat = pat, .ty = try ty(p) } }));
        if (!p.eat(.comma) or
            p.tag() == .l_brace or
            p.tag() == .semi or
            p.tag() == .kw_where or
            p.tag() == .slash or
            paths.clauseAt(p, 0) != null)
        {
            break;
        }
    }
    return p.finish(mark);
}

fn isReceiver(p: *P, modes: bool) bool {
    var i: u32 = @intFromBool(modes and p.tag() == .kw_move);
    if (p.tag() == .amp) {
        i += 1;
        if (p.peek(i) == .lifetime) i += 1;
    }
    if (p.peek(i) == .kw_mut) i += 1;
    return p.peek(i) == .kw_self and p.peek(i + 1) != .colon_colon;
}

fn receiver(p: *P, attrs: t.List, modes: bool) E!t.Index {
    const at = p.at();
    if (modes and p.tag() == .amp) {
        if (p.peek(if (p.peek(1) == .lifetime) 2 else 1) == .kw_mut) return p.fail("write `mut self`");
        return p.fail("write `self`");
    }
    const keep = modes and p.eat(.kw_move);
    const ref = p.eat(.amp);
    const lifetime = if (ref) takeLifetime(p) else t.OptToken.none;
    const mutability = takeMut(p);
    const name = try p.expect(.kw_self);
    const typed = !ref and p.eat(.colon);
    if (typed and keep) return p.fail("write `self: T` for a typed receiver");
    const typ = if (typed) try ty(p) else try p.add(name, .{ .ty_self_implicit = .{} });
    return p.add(at, .{ .param_self = .{
        .attrs = attrs,
        .by_ref = if (ref or (modes and !keep and !typed)) .yes else .no,
        .lifetime = lifetime,
        .mutability = mutability,
        .name = name,
        .ty = typ,
    } });
}

fn parameter(p: *P, attrs: t.List, flags: *t.FnFlags, kind: Signature, modes: bool) E!t.Index {
    const at = p.at();
    var pat: t.Index = .none;
    var mode: t.Mode = .rust;
    const code = kind == .item and
        !flags.is_extern and
        p.tokens.extensions and
        p.word("code") and
        p.identAt(1) and
        p.peek(2) == .colon;
    if (p.tag() != .dot_dot_dot and namedParameter(p, kind)) {
        if (code) {
            _ = p.bump();
            flags.code_params = true;
            mode = .keep;
        } else if (modes and !namedVariadic(p)) {
            mode = if (p.eat(.kw_move)) .keep else if (p.eat(.kw_mut)) .change else .look;
        }
        pat = try patterns.single(p);
        _ = try p.expect(.colon);
    }
    flags.variadic = p.eat(.dot_dot_dot);
    if (flags.variadic and mode == .keep) return p.fail("write `args: ...` without `move`");
    const typ = if (flags.variadic)
        t.Index.none
    else
        try callback(p, flags, mode, if (kind == .item and !flags.is_extern) try signed(p) else try ty(p));
    if (code and p.tree.tag(typ) != .ty_path) {
        if (p.tree.tag(typ) != .ty_impl or p.tree.as(.ty_impl, typ).callback == .none or
            p.tree.as(.ty_fn, p.tree.as(.ty_impl, typ).callback).params.len != 0)
            return p.fail("write a code parameter as `code check: fn() -> T` or use a type bounded by FnOnce() -> T");
    }
    var default: t.Index = .none;
    if (p.tokens.editionAt(@backingInt(at)).isBlaze() and p.eat(.eq)) {
        if (kind != .item or flags.is_extern or flags.variadic or code)
            return p.fail("only a value parameter of a native function can have a default");
        default = try expr.expr(p);
    }
    return p.add(at, .{ .param = .{
        .attrs = attrs,
        .pat = pat,
        .ty = typ,
        .default = default,
        .mode = if (flags.variadic) .rust else mode,
        .code = if (code) .yes else .no,
    } });
}

// A 2015 trait declaration can start a parameter with a type. Distinguish
// patterns by a top-level colon without speculatively building two subtrees.
fn namedParameter(p: *P, kind: Signature) bool {
    if (kind == .bare) {
        // Names alone are allowed; `names/late.zig` refuses the others.
        const colon: u32 = switch (p.tag()) {
            .amp, .amp_amp, .kw_mut => 2,
            else => 1,
        };
        return p.peek(colon) == .colon;
    }
    if (p.peek(1) == .colon or p.tokens.editionAt(p.pos) != .rust2015) return true;
    return parameterColon(p) != null;
}

fn namedVariadic(p: *P) bool {
    if (p.tag() != .kw_mut) return false;
    const colon = parameterColon(p) orelse return false;
    return p.peek(colon + 1) == .dot_dot_dot;
}

fn parameterColon(p: *P) ?u32 {
    var depth: u32 = 0;
    var i: u32 = 0;
    while (true) : (i += 1) {
        const tag = p.peek(i);
        switch (tag) {
            .eof => return null,
            .l_paren, .l_brace, .l_bracket, .open_none => depth += 1,
            .r_paren, .r_brace, .r_bracket, .close_none => if (depth == 0) return null else {
                depth -= 1;
            },
            .colon => if (depth == 0) return i,
            .lt, .shl, .kw_fn, .comma, .lifetime, .star => if (depth == 0) return null,
            else => {},
        }
    }
}

test "rust.syntax type forms and parameter boundaries" {
    const std = @import("std");
    const a = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const Symbols = @import("../symbols.zig").Symbols;
    const syms = try a.create(Symbols);
    defer a.destroy(syms);
    try syms.init(a);
    defer syms.deinit();
    const cases = [_]struct { []const u8, t.Tag }{
        .{ "for<'a> unsafe extern \"C\" fn(x: &'a T, *const U, ...) -> !", .ty_fn },
        .{ "for<'a> F(&'a T) -> U + G", .ty_dyn },
        .{ "dyn A<B = C> + 'a", .ty_dyn },
        .{ "impl A + use<'a, T>", .ty_impl },
        .{ "unsafe<'a> &'a T", .ty_unsafe_binder },
        .{ "T is 1..=3", .ty_pattern },
        .{ "*const T is !null", .ty_pattern },
        .{ "[&&mut T; N + 1]", .ty_array },
        .{ "(A<B<C>>,)", .ty_tuple },
        .{ "(A<B<C>>)", .ty_paren },
    };
    for (cases) |case| {
        const tokens = try @import("source.zig").lex(arena.allocator(), syms, case[0], .rust2024);
        var result = try @import("parse.zig").parse(a, &tokens, .whole_ty, 0);
        defer result.tree.deinit(a);
        if (result.tree.faults().len != 0) {
            std.debug.print("{s} at {d}: {s}\n", .{ case[0], result.end, result.tree.faults()[0].message });
            return error.TestUnexpectedResult;
        }
        try std.testing.expectEqual(case[1], result.tree.tag(result.node));
        if (case[1] == .ty_fn) {
            const f = result.tree.as(.ty_fn, result.node);
            try std.testing.expect(f.flags.is_unsafe and f.flags.is_extern and f.flags.variadic);
            try std.testing.expectEqual(1, f.binder.len);
            try std.testing.expectEqual(3, f.params.len);
            try std.testing.expectEqual(t.Tag.ty_never, result.tree.tag(f.ret));
        }
    }
}

test "rust.syntax 2015 anonymous parameters retain type and receiver syntax" {
    const std = @import("std");
    const a = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const Symbols = @import("../symbols.zig").Symbols;
    const syms = try a.create(Symbols);
    defer a.destroy(syms);
    try syms.init(a);
    defer syms.deinit();
    const tokens = try @import("source.zig").lex(
        arena.allocator(),
        syms,
        "fn f(&'a mut self, T, &U, (V, W), fn(x: Z), (x, y): (A, B));",
        .rust2015,
    );
    var result = try @import("parse.zig").parse(a, &tokens, .item, 0);
    defer result.tree.deinit(a);
    try std.testing.expectEqual(0, result.tree.faults().len);
    const tree = &result.tree;
    const params = tree.list(tree.as(.item_fn, result.node).params);
    try std.testing.expectEqual(6, params.len);
    const self = tree.as(.param_self, params[0]);
    try std.testing.expect(self.by_ref == .yes and self.mutability == .mut and self.lifetime != .none);
    const expected = [_]t.Tag{ .ty_path, .ty_ref, .ty_tuple, .ty_fn };
    for (expected, params[1..5]) |tag, idx| {
        const param = tree.as(.param, idx);
        try std.testing.expectEqual(t.Index.none, param.pat);
        try std.testing.expectEqual(tag, tree.tag(param.ty));
    }
    try std.testing.expectEqual(t.Tag.pat_tuple, tree.tag(tree.as(.param, params[5]).pat));
}

test "rust.ext_types union boundaries" {
    const std = @import("std");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(@import("../symbols.zig").Symbols);
    try syms.init(a);
    defer syms.deinit();
    const Case = struct { []const u8, @import("entry.zig").Entry, bool, ?t.Tag };
    for ([_]Case{
        .{ "pure fn(&In) -> Out", .whole_ty, true, .ty_fn },
        .{ "pure", .whole_ty, true, .ty_path },
        .{ "pure fn()", .whole_ty, false, null },
        .{ "A | B | C", .whole_ty, true, .ty_union },
        .{ "X<A | B>", .whole_ty, true, .ty_path },
        .{ "A |", .whole_ty, true, null },
        .{ "A | B", .whole_ty, false, null },
        .{ "X<A | B>", .whole_ty, false, null },
        .{ "|x: fn() -> A| x", .whole_expr, true, .expr_closure },
        .{ "|x: (A | B)| x", .whole_expr, true, .expr_closure },
        .{ "x as A | y", .whole_expr, true, .expr_binary },
    }) |case| {
        var tokens = try @import("source.zig").lex(a, syms, case[0], .rust2021);
        tokens.extensions = case[2];
        const result = try @import("parse.zig").parse(a, &tokens, case[1], 0);
        if (case[3]) |expected| {
            try std.testing.expectEqual(0, result.tree.faults().len);
            try std.testing.expectEqual(expected, result.tree.tag(result.node));
            if (expected == .ty_union) try std.testing.expectEqual(3, result.tree.as(.ty_union, result.node).elems.len);
        } else try std.testing.expect(result.tree.faults().len != 0);
    }
}

pub fn effectRow(p: *P) E!t.Range {
    const start = p.at();
    if (p.tag() == .slash and p.tokens.editionAt(p.pos).isBlaze()) {
        _ = p.bump();
        _ = try p.expect(.l_brace);
        while (p.tag() != .r_brace) {
            _ = try p.name();
            if (!p.eat(.comma)) break;
        }
        _ = try p.expect(.r_brace);
    }
    return .{ .start = start, .end = p.at() };
}

/// Only a whole parameter changes. A change parameter lends a writable pointer slot.
fn callback(p: *P, flags: *t.FnFlags, mode: t.Mode, written: t.Index) E!t.Index {
    if (mode == .rust or mode == .change or p.tree.tag(written) != .ty_fn) return written;
    const f = p.tree.as(.ty_fn, written);
    if (f.flags.is_unsafe or f.flags.is_extern or f.flags.variadic) return written;
    const at = p.tree.token(written);
    const effects = try effectRow(p);
    if (f.flags.pure or effects.start != effects.end) flags.callback_limit = true;
    const mark = p.mark();
    for (p.tree.list(f.params)) |param| try p.push(p.tree.as(.param, param).ty);
    const args = try p.add(at, .{ .paren_args = .{ .inputs = try p.finish(mark), .output = f.ret } });
    const seg = try p.add(at, .{ .segment = .{ .args = args } });
    const path = try p.add(at, .{ .path = .{
        .global = .no,
        .qself = .none,
        .trait_len = 0,
        .segments = try p.tree.addList(p.a, &.{seg}),
    } });
    const bound = try p.add(at, .{ .bound_trait = .{
        .binder = f.binder,
        .flags = .{ .callback = true, .once = mode == .keep },
        .path = path,
    } });
    return p.add(at, .{ .ty_impl = .{
        .bounds = try p.tree.addList(p.a, &.{bound}),
        .callback = written,
        .effects = effects,
    } });
}
