//! Which definitions have a body to check, and which body a definition stands in.
const defs = @import("defs.zig");
const Crate = @import("crate.zig").Crate;
const Def = @import("../ids.zig").Def;

/// The definition around `d`. A block that has items is none: what it holds is inside the body, closure or constant
/// around it.
pub fn around(q: anytype, d: Def) ?Def {
    q.read(d, .shell);
    var at = q.parent(d) orelse return null;
    while (q.kind(at) == .module and q.name(at) == .empty) {
        q.read(at, .shell);
        at = switch (q.column(at, .const_context)) {
            .block => |body| body,
            else => q.parent(at) orelse return at,
        };
    }
    return at;
}

/// `d`, or for a closure and a constant without a name the nearest definition around it that has one: an item, or the
/// variant, field or parameter that the constant is for. An `impl` is such an item too, and has no name.
pub fn nearestNamed(q: anytype, d: Def) Def {
    var at = d;
    while (q.kind(at) == .closure or q.kind(at) == .anon_const) at = around(q, at) orelse break;
    return at;
}

/// Whether `inner` stands in `outer`.
pub fn encloses(q: anytype, outer: Def, inner: Def) bool {
    var at = inner;
    while (around(q, at)) |next| {
        if (next == outer) return true;
        at = next;
    }
    return false;
}

pub fn hasBody(root: *const Crate, d: Def, kind: defs.Kind) bool {
    const p = root.column(d, .place);
    return switch (kind) {
        .fn_, .assoc_fn, .const_, .assoc_const, .static => switch (root.ast(p.buffer).get(p.node)) {
            .item_fn => |x| x.body != .none,
            inline .item_const, .item_static => |x| x.value != .none,
            // Lowering says what is wrong with it.
            else => true,
        },
        .global_asm => true,
        // The default of a field, the number of a variant, and `const { .. }`: the body around that one only gives it
        // its types.
        .anon_const => root.column(d, .const_context) == .inline_body or
            root.column(d, .const_context) == .record_default or
            switch (root.column(root.column(d, .parent), .kind)) {
                .field, .variant => true,
                else => false,
            },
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
        .closure,
        .foreign_mod,
        .foreign_type,
        .macro,
        .extern_crate,
        .use,
        => false,
    };
}
