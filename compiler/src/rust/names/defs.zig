//! What name resolution produces for one crate. Later stages read only this
//! and the trees. Everything is immutable once the crate is resolved.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const tokens = @import("../syntax/tokens.zig");
const Def = ids.Def;

/// One parsed buffer: a file, or the output of one macro call.
pub const Source = struct {
    tokens: tokens.Tokens,
    tree: tree.Tree,
    /// For a file its path; for an expansion the call it replaces.
    from: union(enum) { file: []const u8, call: Place },
};

/// A node anywhere in the crate.
pub const Place = struct {
    buffer: ids.Buffer,
    node: tree.Index,
};

pub const Kind = enum(u8) {
    module,
    struct_,
    union_,
    enum_,
    variant,
    /// The value side of a unit or tuple struct or variant; its parent is the type.
    constructor,
    trait,
    trait_alias,
    type_alias,
    foreign_type,
    impl,
    fn_,
    const_,
    static,
    assoc_type,
    assoc_fn,
    assoc_const,
    field,
    param_type,
    param_const,
    param_lifetime,
    closure,
    /// A const block, array length, discriminant or constant argument.
    anon_const,
    opaque_type,
    /// `impl Trait` in argument position.
    param_impl,
    use,
    extern_crate,
    foreign_mod,
    global_asm,
    macro,
};

pub const Visibility = union(enum) {
    public,
    /// Visible inside this module and its descendants.
    restricted: Def,
};

/// One row per definition, in source order; a parent comes before its children.
pub const ConstContext = enum { argument, array_length, condition, inline_body };

pub const Row = struct {
    const_context: ConstContext = .argument,
    kind: Kind,
    parent: Def,
    name: ids.Symbol,
    place: Place,
    vis: Visibility,
};

pub const Namespace = enum(u2) { types, values, macros };

/// What a path or identifier means.
pub const Res = union(enum) {
    def: Def,
    arbitrary_int: struct { signed: bool, bits: u7 },
    prim: @import("../types/ty.zig").Prim,
    /// `Self` in a trait, or in an impl.
    self_type: Def,
    /// The explicit type in <T>::member. All segments await type checking.
    qualified: Place,
    /// `Self(..)` or `Self { .. }` as a value.
    self_constructor: Def,
    /// The `pat_bind`, `param_self` or closure parameter that introduced the name.
    /// All alternatives of an or-pattern name the first one.
    local: Place,
    /// `'static`, `'_` or an elided lifetime.
    static_lifetime,
    inferred_lifetime,
    /// A `for<'a>` or late-bound parameter; `depth` counts binders outwards.
    bound_lifetime: struct { depth: u32, index: u32 },
    /// A loop or block label.
    label: Place,
    tool,
    /// Reported.
    err,
};

/// A path resolves as far as modules, enums and traits reach. Bodies resolve the
/// remaining segments, such as `T::Item` and `Vec::new`, from types.
pub const Partial = struct { res: Res, unresolved: u32 = 0 };

pub fn integerName(word: []const u8) ?Res {
    if (word.len < 2 or word.len > 4 or (word[0] != 'u' and word[0] != 'i') or word[1] == '0') return null;
    var bits: u16 = 0;
    for (word[1..]) |ch| {
        if (!std.ascii.isDigit(ch)) return null;
        bits = bits * 10 + (ch - '0');
    }
    if (bits >= 128 or bits == 8 or bits == 16 or bits == 32 or bits == 64) return null;
    return .{ .arbitrary_int = .{ .signed = word[0] == 'i', .bits = @intCast(bits) } };
}

pub const Fault = struct { place: Place, token: tree.Token, code: Code, text: []const u8 };
pub const Code = enum {
    syntax,
    unresolved_import,
    unresolved_path,
    unresolved_macro,
    no_rule_matched,
    ambiguous,
    private,
    duplicate,
    missing_file,
    recursion_limit,
    invalid_attribute,
    compile_error,
    /// Valid Rust that blaze does not handle yet. `text` names the construct.
    gap,
};

/// The interface of `names.Crate`. `names/` implements it:
///
///   row(def) Row
///   children(def) []const Def                      source order
///   sources() []const Source
///   expansion(place) ?ids.Buffer                   output of a macro call or derive
///   path(place) ?Partial                           for every `path`, `use_tree` leaf, `pat_bind`, label, lifetime
///   traitsInScope(place) []const Def               for method lookup in the body at `place`
///   attrs(def) []const Place                       after cfg and cfg_attr
///   lookup(module, Namespace, Symbol) ?Res         public view, through re-exports
///   langItems() , diagnosticItems()                []const struct { name: Symbol, def: Def }
///   faults() []const Fault
pub const interface = {};
