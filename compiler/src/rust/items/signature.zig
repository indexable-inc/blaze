const std = @import("std");
const modes = @import("../names/modes.zig");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const query = @import("../types/query.zig");
const Asked = @import("../types/asked.zig").Asked;
const Context = @import("context.zig").Context;
const elision = @import("elision.zig");
const Said = elision.Said;
const lower = @import("lower.zig");
const constrained = @import("constrained.zig");
const error_set = @import("error_set.zig");
const generics = @import("generics.zig");
const propagate = @import("coherence.zig").propagate;
const Def = ids.Def;
const Error = query.Error;
const mem = std.mem;

const no_source = "body source unavailable";

pub fn signature(q: anytype, d: Def) Error!query.Signature {
    if (q.kind(d) == .constructor) return constructor(q, d);
    // A code argument has the source of the expression the caller wrote.
    if (q.kind(d) == .closure and q.node(d) != .expr_closure) return (try q.callable(d)).signature;
    if (try error_set.hole(q, d) == null) return header(q, d, .none);
    var whole = try q.outline(d);
    // An async function gives a future, whose bounds have the errors: see `declared`.
    if (whole.suspends()) return whole;
    var sig = q.types.get(whole.sig).sig;
    const tys = try q.a.dupe(ty.Arg, q.types.items(sig.tys));
    defer q.a.free(tys);
    const last = &tys[tys.len - 1];
    last.* = .of(.ty, try error_set.filled(q.types, last.term(), try q.errorSet(d)));
    sig.tys = try q.types.list(tys);
    whole.sig = try q.types.make(.{ .sig = sig });
    return whole;
}

/// Of a function that leaves its errors to its body, with `!` for them.
pub fn outline(q: anytype, d: Def) Error!query.Signature {
    return header(q, d, try error_set.hole(q, d) orelse return q.signature(d));
}

fn header(q: anytype, d: Def, errors: tree.Index) Error!query.Signature {
    var c = Context{ .regions = (try q.generics(d)).late_regions, .shown = lower.shows(q, d), .errors = errors };
    switch (q.node(d)) {
        .item_fn => |f| {
            var flags = f.flags;
            if (@import("data.zig").hasAttribute(q, d, .rustc_comptime)) flags.is_const = true;
            var abi = f.abi;
            var owner = d;
            if (q.parent(d)) |parent| {
                if (q.kind(parent) == .foreign_mod) {
                    owner = parent;
                    abi = q.node(parent).item_foreign_mod.abi;
                    flags.is_extern = true;
                    flags.is_unsafe = !flags.is_safe;
                } else if (q.kind(parent) == .impl) {
                    // Without a trait to say it, `const impl` makes each of its functions const.
                    const block = q.node(parent).item_impl;
                    if (block.trait == .none and block.flags.is_const) {
                        if (f.flags.is_const) return q.fail(d, "redundant const in a const impl");
                        flags.is_const = true;
                    }
                }
            }
            const call = try convention(q, owner, flags.is_extern, abi);
            const enabled = call == .empty and generics.modes(q, d);
            var result = try function(q, d, &c, flags, call, f.params, f.ret, if (enabled) f.from else null);
            const tys = q.types.items(q.types.field(result.sig, .sig, .tys));
            try constrained.check(q, d, .function, tys[0 .. tys.len - 1], tys[tys.len - 1].term());
            const written = &q.source(d).tree;
            const active = try q.active(d, f.params);
            result.implicit = written.hidden(f, active);
            result.measured = f.body != .none and (written.measure(f.ret) != null or for (active) |param| {
                if (written.tag(param) == .param and written.measure(written.as(.param, param).ty) != null) break true;
            } else false);
            result.named = f.body != .none and (written.resultLength(f.ret) != null or for (active) |param| {
                if (written.tag(param) == .param and written.lengthPath(written.as(.param, param).ty) != null) {
                    break true;
                }
            } else false);
            return result;
        },
        .expr_closure => |f| {
            c.regions = f.binder.len;
            c.binder = .of(q, d, f.binder);
            // What the source leaves out, the body around the closure infers.
            const tr = &q.source(d).tree;
            if (f.ret == .none or tr.inferred(f.ret)) return (try q.callable(d)).signature;
            for (try q.active(d, f.params)) |n| {
                const written = tr.as(.param, n).ty;
                if (written == .none or tr.inferred(written)) return (try q.callable(d)).signature;
            }
            var unsaid = false;
            c.unsaid = &unsaid;
            const result = try function(
                q,
                d,
                &c,
                .{ .is_const = f.flags.is_const, .is_async = f.flags.is_async, .is_gen = f.flags.is_gen },
                .empty,
                f.params,
                f.ret,
                null,
            );
            return if (unsaid) (try q.callable(d)).signature else result;
        },
        // An `async` or `gen` block. Its body says what it gives.
        .block => return (try q.callable(d)).signature,
        else => return q.fail(d, "signature of non-function"),
    }
}

pub fn pointer(q: anytype, d: Def, c: *Context, n: tree.Index) Error!ty.Ty {
    const f = q.source(d).tree.as(.ty_fn, n);
    var nested = c.inside();
    nested.regions = f.binder.len;
    nested.binder = .of(q, d, f.binder);
    nested.shut = true;
    const result = try function(
        q,
        d,
        &nested,
        f.flags,
        try convention(q, d, f.flags.is_extern, f.abi),
        f.params,
        f.ret,
        null,
    );
    const tys = q.types.items(q.types.field(result.sig, .sig, .tys));
    try constrained.check(q, d, .pointer, tys[0 .. tys.len - 1], tys[tys.len - 1].term());
    return q.types.make(.{ .fn_ptr = .{ .regions = result.regions, .sig = result.sig } });
}

/// Every convention that Rust has a name for, and whether some system that blaze writes code for has it.
const conventions = std.StaticStringMap(bool).initComptime(.{
    .{ "C", true },                           .{ "C-unwind", true },
    .{ "system", true },                      .{ "system-unwind", true },
    .{ "cdecl", true },                       .{ "cdecl-unwind", true },
    .{ "efiapi", true },                      .{ "sysv64", true },
    .{ "sysv64-unwind", true },               .{ "win64", true },
    .{ "win64-unwind", true },                .{ "x86-interrupt", true },
    .{ "stdcall", true },                     .{ "stdcall-unwind", true },
    .{ "fastcall", true },                    .{ "fastcall-unwind", true },
    .{ "vectorcall", true },                  .{ "vectorcall-unwind", true },
    .{ "Rust", true },                        .{ "rust-call", true },
    .{ "rust-cold", true },                   .{ "rust-preserve-none", true },
    .{ "tail", true },                        .{ "custom", true },
    .{ "llvm-intrinsic", true },              .{ "rust-invalid", false },
    .{ "thiscall", false },                   .{ "thiscall-unwind", false },
    .{ "aapcs", false },                      .{ "aapcs-unwind", false },
    .{ "ptx-kernel", false },                 .{ "gpu-kernel", false },
    .{ "msp430-interrupt", false },           .{ "avr-interrupt", false },
    .{ "avr-non-blocking-interrupt", false }, .{ "riscv-interrupt-m", false },
    .{ "riscv-interrupt-s", false },          .{ "cmse-nonsecure-call", false },
    .{ "cmse-nonsecure-entry", false },
});

/// Those of them that say how `...` is passed.
const variadic = std.StaticStringMap(void).initComptime(.{
    .{"C"},      .{"C-unwind"},      .{"cdecl"}, .{"cdecl-unwind"}, .{"system"}, .{"system-unwind"},
    .{"sysv64"}, .{"sysv64-unwind"}, .{"win64"}, .{"win64-unwind"}, .{"efiapi"},
});

/// The convention that a function, a pointer or an `extern` block names: empty for Rust's own.
pub fn convention(q: anytype, d: Def, external: bool, abi: tree.OptToken) Error!ids.Symbol {
    const tok = abi.unwrap() orelse return if (external) try q.symbol("C") else .empty;
    const literal = q.text(q.source(d).tokens.text.at(@backingInt(tok)));
    const start = mem.findScalar(u8, literal, '"') orelse return q.fail(d, "ABI literal");
    const end = mem.findScalarLast(u8, literal, '"') orelse return q.fail(d, "ABI literal");
    if (end == start) return q.fail(d, "ABI literal");
    const name = literal[start + 1 .. end];
    if (mem.findScalar(u8, name, '\\') != null) return q.gap(d, "escaped ABI");
    if (!(conventions.get(name) orelse return q.fail(d, "E0703"))) return q.fail(d, "E0570");
    return if (mem.eql(u8, name, "Rust")) .empty else try q.symbol(name);
}

fn parameter(q: anytype, d: Def, c: *Context, param: tree.Index, i: usize, native: bool) Error!ty.Ty {
    const tr = &q.source(d).tree;
    return switch (tr.get(param)) {
        .param_self => |p| blk: {
            // Only an impl and a trait have a `Self` that it can lead to.
            if (i != 0 or q.kind(d) != .assoc_fn) return q.fail(d, "misplaced receiver");
            break :blk if (p.by_ref == .yes)
                try lower.reference(q, d, c, p.ty, p.lifetime, if (p.mutability == .mut) .mut else .not)
            else
                try lower.lower(q, d, c, p.ty);
        },
        .param => |p| blk: {
            if (p.ty == .none) return q.fail(d, "inferred closure parameter");
            const borrowed_input = native and
                modes.through(p.mode, tr, p.ty, modes.at(q.fact(d, .shell), q.bufferOf(d)));
            const input = if (borrowed_input)
                try lower.reference(q, d, c, p.ty, .none, if (p.mode == .change) .mut else .not)
            else
                try lower.lower(q, d, c, p.ty);
            // The caller borrows the default just as it borrows a supplied value.
            if (p.default != .none) {
                try q.expectConst(d, p.default, if (borrowed_input) q.types.field(input, .ref, .ty) else input);
            }
            break :blk input;
        },
        else => return q.fail(d, "parameter syntax"),
    };
}

/// Reads the parameters. With `carried`, what each of them says goes there, and `others` stays empty.
fn inputs(
    q: anytype,
    d: Def,
    c: *Context,
    params: []const tree.Index,
    args: []ty.Arg,
    has_self: bool,
    native: bool,
    carried: ?[]?ty.Region,
) Error!elision.Offered {
    // Rust goes by what the receiver says, Blaze 2027 by its type, whatever the convention.
    const by_type = has_self and generics.modes(q, d);
    var written: elision.SelfBorrow = .{};
    if (has_self and !by_type) c.receiver = &written;
    var said: Said = .none;
    c.input = true;
    c.said = &said;
    c.said_depth = 0;
    for (params, args, 0..) |param, *arg, i| {
        const input = try parameter(q, d, c, param, i, native);
        if (carried) |slots| {
            slots[i] = said.output();
            said = .none;
        }
        if (has_self and i == 0) {
            // Of a receiver only what its reference to Self says counts.
            said = .none;
            c.receiver = null;
        }
        arg.* = .of(.ty, input);
    }
    c.input = false;
    c.said = null;
    return .{
        .receiver = if (by_type)
            try elision.typeLends(q, d, args[0].term(), try lower.selfType(q, d))
        else
            written.lent,
        .others = said,
        .unread = written.unread,
    };
}

/// Why a method has no signature if its result leaves a lifetime out and the type of its receiver has an `impl Trait`
/// with arguments, which are not read here. Most such receivers are refused whatever these say.
fn unread(q: anytype, d: Def, receiver: ty.Ty) Error {
    if (!q.db.indexed) return q.gap(d, "a receiver with `impl Trait` in its type requires the impl index");
    const broken = @import("wf.zig").receiver(q, d, receiver) catch |err| return propagate(q, d, err);
    // What the signature implies is not known yet and could allow any receiver but a parameter.
    if (broken) |code| if (mem.eql(u8, code, "E0801") or !try q.impliedBounds(d)) return q.fail(d, code);
    return q.gap(d, "a result that leaves its lifetime out, with `impl Trait<..>` in the type of the receiver");
}

fn function(
    q: anytype,
    d: Def,
    c: *Context,
    flags: tree.FnFlags,
    abi: ids.Symbol,
    list: tree.List,
    ret: tree.Index,
    from: ?tree.List,
) Error!query.Signature {
    if (flags.variadic and !variadic.has(q.text(abi))) return q.fail(d, "E0045");
    const params = try q.active(d, list);
    const count = params.len - @as(usize, @intFromBool(flags.variadic));
    var buf: [16]ty.Arg = undefined;
    const args = if (count < buf.len) buf[0 .. count + 1] else try q.a.alloc(ty.Arg, count + 1);
    const has_self = count != 0 and q.source(d).tree.tag(params[0]) == .param_self;
    const first = c.regions;
    // With explicit sources even a moved tuple can name the sole borrow it carries.
    const carried = if (from != null and from.?.len != 0) try q.a.alloc(?ty.Region, count) else null;
    defer if (carried) |slots| q.a.free(slots);
    const offered = try inputs(q, d, c, params[0..count], args[0..count], has_self, abi == .empty, carried);
    if (offered.unread and generics.leavesOut(q, d, ret)) return unread(q, d, args[0].term());
    const named_view = if (q.source(d).tree.lengthPath(ret)) |path|
        if (q.path(d, path)) |r| r.res == .local else false
    else
        false;
    if (from) |sources| {
        if (named_view or generics.leavesOut(q, d, ret)) {
            c.output = try @import("result_regions.zig").select(
                q,
                d,
                params[0..count],
                args[0..count],
                sources,
                first,
                &c.regions,
                offered,
                carried,
            ) orelse return q.fail(d, "E0106");
        } else if (sources.len != 0) return q.fail(d, "remove from or leave a lifetime out of the result");
    } else c.output = offered.receiver.orElse(offered.others).output();
    const result_ty = if (named_view)
        try lower.reference(q, d, c, ret, .none, .not)
    else if (ret != .none)
        try lower.lower(q, d, c, ret)
    else
        ty.Term.unit;
    args[count] = .of(.ty, if (flags.suspends()) try hiddenOutput(q, d, c) else result_ty);
    if (abi != .empty) {
        for (args) |arg| {
            const part = q.types.get(arg.term());
            if (part == .tuple and part.tuple.names != .empty)
                return q.fail(d, "a structural record has no foreign ABI");
        }
    }
    return .{
        .sig = try q.types.make(.{ .sig = .{
            .tys = try q.types.list(args),
            .flags = .{ .is_unsafe = flags.is_unsafe, .variadic = flags.variadic, .pure = flags.pure },
            .abi = abi,
        } }),
        .regions = c.regions,
        .constness = if (flags.is_const) .const_ else .not,
        .has_self = has_self,
        .elided = c.output,
        .is_async = flags.is_async,
        .is_gen = flags.is_gen,
    };
}

/// The future or the walk that a call gives.
fn hiddenOutput(q: anytype, d: Def, c: *Context) Error!ty.Ty {
    for (q.children(d)) |child| {
        if (q.kind(child) == .opaque_type and q.node(child) == .item_fn) return lower.opaqueType(q, d, c, child);
    }
    return q.fail(d, "opaque definition of a function that suspends");
}

fn constructor(q: anytype, d: Def) Error!query.Signature {
    const variant = q.parent(d) orelse return q.fail(d, "constructor parent");
    const adt = if (q.kind(variant) == .variant)
        q.parent(variant) orelse return q.fail(d, "variant parent")
    else
        variant;
    const children = q.children(variant);
    var buf: [16]ty.Arg = undefined;
    const args: []ty.Arg = if (children.len < buf.len) &buf else try q.a.alloc(ty.Arg, children.len + 1);
    var count: usize = 0;
    for (children) |child| {
        if (q.kind(child) != .field) continue;
        args[count] = .of(.ty, try q.typeOf(child));
        count += 1;
    }
    args[count] = .of(.ty, try q.types.make(.{ .adt = .{ .def = adt, .args = try q.identity(adt) } }));
    return .{
        .regions = 0,
        .sig = try q.types.make(.{ .sig = .{
            .tys = try q.types.list(args[0 .. count + 1]),
            .abi = .empty,
            .flags = .{},
        } }),
        .has_self = false,
        .constness = .const_,
    };
}

pub const Closure = query.Closure;

pub fn closures(q: anytype, owner: Def) Error![]const Closure {
    const above = q.db.above orelse return q.fail(owner, no_source);
    return above.closures(q, owner);
}

pub fn opaques(q: anytype, d: Def) Error![]const Def {
    const above = q.db.above orelse return q.fail(d, no_source);
    return above.opaques(q, d);
}

pub fn checked(q: anytype, d: Def) Error!query.Stored {
    const above = q.db.above orelse return q.fail(d, no_source);
    return above.checked(q, d);
}

pub fn graph(q: anytype, d: Def) Error!query.Stored {
    const above = q.db.above orelse return q.fail(d, no_source);
    return above.graph(q, d, false);
}

pub fn graphInConst(q: anytype, d: Def) Error!query.Stored {
    const above = q.db.above orelse return q.fail(d, no_source);
    return above.graph(q, d, true);
}

pub fn revealed(q: anytype, d: Def) Error!ty.Ty {
    const above = q.db.above orelse return q.fail(d, no_source);
    return above.revealed(q, d);
}

pub fn callable(q: anytype, d: Def) Error!query.Callable {
    if (@hasField(@TypeOf(q.*), "bodies")) return q.bodies.callable(d);
    return (try closure(q, d)).value;
}

pub fn coroutine(q: anytype, d: Def) Error!query.Coroutine {
    if (@hasField(@TypeOf(q.*), "bodies")) return q.bodies.coroutine(d);
    return (try closure(q, d)).coroutine orelse q.fail(d, "not a coroutine");
}

pub fn suspended(q: anytype, owner: Def) Error![]const query.Held {
    const above = q.db.above orelse return q.fail(owner, no_source);
    return above.held(q, owner);
}

pub fn held(q: anytype, d: Def) Error!ty.List {
    const found = try record(q, d, try q.suspended(try maker(q, d)));
    try Asked.note(q.db, switch (found.types) {
        .known => |list| .{ .what = .held, .def = d, .outcome = .value, .value = list },
        .refused => .{ .what = .held, .def = d, .outcome = .fault },
    });
    return switch (found.types) {
        .known => |list| list,
        .refused => |r| q.repeat(d, r),
    };
}

/// The value of an opaque type, in the parameters of its own. The body that defines it is checked for this.
/// The record of a closure, or of the coroutine that an `async fn` makes, which is known by that function.
fn closure(q: anytype, d: Def) Error!Closure {
    return record(q, d, try q.closures(try maker(q, d)));
}

/// Whether the checked body still has the closure. A text that borrows its holes is lowered without the one it was read
/// with.
pub fn made(q: anytype, d: Def) Error!bool {
    for (try q.closures(try maker(q, d))) |x| if (x.def == d) return true;
    return false;
}

/// Whose body makes the closure.
fn maker(q: anytype, d: Def) Error!Def {
    var owner = d;
    while (q.kind(owner) == .closure) owner = q.parent(owner) orelse return q.fail(d, "closure owner");
    return owner;
}

fn record(q: anytype, d: Def, list: anytype) Error!@typeInfo(@TypeOf(list)).pointer.child {
    var lo: usize = 0;
    var hi = list.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        if (list[mid].def == d) return list[mid];
        if (list[mid].def.raw() < d.raw()) lo = mid + 1 else hi = mid;
    }
    return q.fail(d, "closure absent from checked body");
}

/// What a function says that it returns, which of an async one is what its future gives, and of one that yields what
/// each turn gets.
pub fn declared(q: anytype, d: Def) Error!ty.Ty {
    const t = try outlined(q, d);
    return if (try error_set.hole(q, d) == null) t else error_set.filled(q.types, t, try q.errorSet(d));
}

/// The same with `!` for the errors that it leaves to its body.
pub fn outlined(q: anytype, d: Def) Error!ty.Ty {
    const f = q.node(d).item_fn;
    if (f.ret == .none) return .unit;
    const sig = try q.outline(d);
    var c = Context{ .regions = sig.regions, .output = sig.elided, .errors = try error_set.hole(q, d) orelse .none };
    return lower.lower(q, d, &c, f.ret);
}
