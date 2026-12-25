//! Which definitions have a body to check.
const defs = @import("defs.zig");
const Crate = @import("crate.zig").Crate;
const Def = @import("../ids.zig").Def;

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
