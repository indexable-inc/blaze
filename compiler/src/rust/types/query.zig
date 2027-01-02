//! What the solver and bodies ask about definitions of any crate. Answers are
//! computed on demand, once, and never change. Regions in answers are real;
//! bodies erase them.
//!
//! Users take the implementation as a type parameter with these functions, so
//! tests can pass a table and there is no indirect call:
//!
//!   kind(def) defs.Kind
//!   parent(def) ?Def
//!   name(def) Symbol
//!   children(def) []const Def
//!   lang(comptime LangItem) ?Def
//!   langOf(def) ?LangItem
//!   generics(def) Error!*const Generics
//!   predicates(def) Error![]const ty.Pred      own ones, with implied `Sized`; not the parent's
//!   superPredicates(trait) Error![]const ty.Pred   where `Self: ..`, elaborated by the solver
//!   itemBounds(alias) Error![]const ty.Pred    bounds of an associated or opaque type
//!   typeOf(def) Error!ty.Ty                    alias, field, const, static, self type of an impl
//!   signature(def) Error!Signature
//!   callable(def) Error!Callable
//!   coroutine(def) Error!Coroutine
//!   held(def) Error!List                      the types that a coroutine can hold while it is suspended
//!   revealed(def) Error!ty.Ty                the type behind an `impl Trait`, erased, in the parameters that name it
//!   adt(def) Error!*const Adt
//!   trait(def) Error!*const Trait
//!   impl(def) Error!*const Impl
//!   implsOf(?Crate, trait, SelfKey) ImplIterator  next() ?Def, every impl that may match and that the crate sees, blanket ones included
//!   inherentImpls(SelfKey) []const Def
//!   inherentItems(SelfKey, Symbol) []const Def
//!   traitsWithMember(Symbol) []const Def       to rule out a method name early
//!   traitsInScope(names.Place) []const Def
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("ty.zig");
const Def = ids.Def;

pub const Literal = union(enum) { text: ids.Symbol, number: u128 };

pub const Error = ty.Error || error{
    /// A definition needs its own answer. The implementation recorded where.
    Cycle,
    /// The definition is wrong or uses a construct without support. Recorded.
    Reported,
};

/// What the parts above `types` make of a body, and only they can read.
pub const Stored = struct {
    pub const Kind = enum { checked, graph, contracts };
    kind: Kind,
    body: *const anyopaque,
    /// False when a later question has to ask again.
    final: bool,
    /// From the file of an earlier program.
    mapped: bool = false,

    /// `w.above` knows the types.
    pub fn imaged(self: *const Stored, w: anytype, at: usize) @TypeOf(w.*).Error!void {
        w.point(at + @offsetOf(Stored, "body"), try w.above.stored(w, self.kind, self.body));
    }
};

/// A closure as the check of its owner found it.
pub const Closure = struct {
    def: Def,
    value: Callable,
    coroutine: ?Coroutine,

    pub fn before(_: void, l: Closure, r: Closure) bool {
        return l.def.raw() < r.def.raw();
    }
};

/// Parameter indices run over the whole chain: `Self`, the parent's, then own.
pub const Generics = struct {
    parent: ?*const Generics,
    /// Index of the first own parameter.
    start: u32,
    own: []const Param,
    has_self: bool,
    /// Regions that callers cannot name; they are bound by the signature.
    late_regions: u32,

    pub const Param = struct {
        name: ids.Symbol,
        def: Def,
        sort: ty.Sort,
        synthetic: bool = false,
        default: ?ty.Arg = null,
        /// A header placeholder has no definition of its own.
        hole: ?@import("../names/defs.zig").Place = null,
        const_ty: ?ty.Ty = null,

        pub fn constType(p: Param, q: anytype) Error!ty.Ty {
            return p.const_ty orelse q.typeOf(p.def);
        }

        pub fn term(p: Param, types: ty.Types, index: u32) Error!ty.Term {
            return types.make(switch (p.sort) {
                .ty => .{ .param = .{ .index = index, .name = p.name } },
                .const_ => .{ .ct_param = .{ .index = index, .name = p.name } },
                .region => .{ .re_param = .{ .index = index, .name = p.name } },
            });
        }
    };

    pub fn count(self: *const Generics) u32 {
        return self.start + @as(u32, @intCast(self.own.len));
    }

    pub fn at(self: *const Generics, index: u32) Param {
        var g = self;
        while (index < g.start) g = g.parent.?;
        return g.own[index - g.start];
    }
};

/// How many arguments name `def`. An opaque type also takes the lifetimes of its function's
/// signature that it captures, which no `Generics` lists.
pub fn arity(q: anytype, ts: ty.Types, def: Def) !usize {
    if (q.kind(def) == .opaque_type) return ts.items(ts.field(try q.typeOf(def), .alias, .args)).len;
    return (try q.generics(def)).count();
}

/// Keep the description's constant intact until the evaluator that resolves
/// its reflected type identities can run it with the final arguments.
pub fn describes(q: anytype, def: Def) bool {
    const tr = q.lang(.blaze_described) orelse return false;
    return q.parent(def) == tr;
}

/// The item that declares an opaque type. Unless it is an alias, its body gives the type its value.
/// One can be written in a bound of another.
pub fn definer(q: anytype, def: Def) ?Def {
    var at = q.parent(def) orelse return null;
    while (q.kind(at) == .opaque_type) at = q.parent(at) orelse return null;
    return at;
}

/// Whether the body of `owner` gives the opaque type `def` its value.
pub fn defines(q: anytype, owner: Def, def: Def) bool {
    const at = definer(q, def) orelse return false;
    if (at == owner) return true;
    if (comptime !@hasDecl(std.meta.Child(@TypeOf(q)), "definesOpaque")) return false;
    if (q.kind(at) != .type_alias) return false;
    return std.mem.indexOfScalar(Def, q.definesOpaque(owner), at) != null;
}

/// The signature of a function as its own body may ask for it: the errors that it leaves to its body are not known yet.
pub fn outline(q: anytype, d: Def) !Signature {
    return if (comptime @hasDecl(std.meta.Child(@TypeOf(q)), "outline")) q.outline(d) else q.signature(d);
}

/// The arguments of `def` itself. Those of a method or a hidden region can go on after them.
pub fn front(q: anytype, ts: ty.Types, def: Def, args: ty.List) !ty.List {
    const all = ts.items(args);
    const count = try arity(q, ts, def);
    if (all.len < count) return error.MissingArgument;
    return if (all.len == count) args else ts.list(all[0..count]);
}

/// `sig` is a `ty.sig` under a binder of `regions`.
pub const Signature = struct {
    regions: u32,
    sig: ty.Sig,
    constness: ty.Constness,
    has_self: bool,
    /// What a lifetime that the output leaves out stands for.
    elided: ?ty.Region = null,
    is_async: bool = false,
    /// `fn f(..) yields T`: the result is a walk, and `T` is what each turn gets.
    is_gen: bool = false,
    implicit: u32 = 0,
    /// A parameter or the result has the length of a slice as its limit, as in `i: 0..xs.len()`.
    /// A caller asks here, so that the rest of the declaration's text is none of its business.
    measured: bool = false,
    /// A parameter or the result names a length, as in `ys: [T; n]`. Asked here for the same reason.
    named: bool = false,
    /// Of a closure whose types come from a bound with a binder: its inputs and result
    /// again, with the lifetimes that the binder names. `sig` has them erased.
    bound: ty.List = .no_args,

    /// Whether the result hides a value that runs the body later: a future, or a walk.
    pub fn suspends(s: Signature) bool {
        return s.is_async or s.is_gen;
    }

    /// The kind of that value.
    pub fn hides(s: Signature) ?Coroutine.Kind {
        return if (s.is_async) .future else if (s.is_gen) .gen else null;
    }
};

pub const Callable = struct {
    kind: ty.ClosureKind,
    signature: Signature,
    captures: ty.List,
    known: Known = .all,
    /// Of an async closure whose future borrows from the closure itself, so that no two calls need give
    /// the same type: the name of the other future, which `call_once` gives. It holds the arguments and
    /// then all that the closure held.
    moved: ?Def = null,

    /// A closure in the body being checked can wait for a type to know what it captures, and so its kind.
    pub const Known = enum { signature, kind, all };
};
/// What the value of a constant holds, whatever others of its type do: `None` holds nothing.
pub const Keeps = struct {
    /// It owes a drop.
    drop: bool = true,
    /// It owes one that cannot run while compiling.
    stuck: bool = true,
    /// A shared reference can write to it.
    cell: bool = true,
};
pub const Coroutine = struct {
    kind: Kind,
    resume_ty: ty.Term,
    yield_ty: ty.Term,
    output: ty.Term,
    captures: ty.List = .no_args,
    /// Of a call of an async closure by reference: where its last captures come from. The first are the arguments of
    /// the call.
    taken: []const Taken = &.{},

    pub const Kind = enum { future, gen, async_gen, plain };
    /// A place in the closure: a capture of it and the way from there. A closure that one call uses up
    /// gives its captures whole, and any other lends these places.
    pub const Taken = struct { capture: u32, path: []const Step = &.{} };
    pub const Step = union(enum) { deref, field: u32 };
};

pub const Adt = struct {
    sealed: bool = false,
    kind: enum { struct_, union_, enum_ },
    /// A struct or union has exactly one.
    variants: []const Variant,
    repr: Repr,
    flags: packed struct(u8) {
        fundamental: bool = false,
        phantom_data: bool = false,
        owned_box: bool = false,
        manually_drop: bool = false,
        unsafe_cell: bool = false,
        maybe_dangling: bool = false,
        non_exhaustive: bool = false,
        unsafe_fields: bool = false,
    } = .{},

    pub const Variant = struct {
        def: Def,
        /// Null for the record form.
        constructor: ?Def,
        shape: enum { unit, tuple, record },
        fields: []const Def,
        discriminant: union(enum) { previous_plus_one, explicit: Def },
    };
    pub const Repr = struct {
        int: ?ty.Prim = null,
        c: bool = false,
        transparent: bool = false,
        simd: bool = false,
        scalable: bool = false,
        pack: ?u32 = null,
        alignment: ?u32 = null,
    };

    /// Whether it is an enum whose variants have no fields and no brackets: `A` or `A = 1`, not `A()` or `A{}`.
    pub fn unitOnly(adt: *const Adt) bool {
        if (adt.kind != .enum_) return false;
        for (adt.variants) |v| if (v.shape != .unit) return false;
        return true;
    }
};

pub const Trait = struct {
    items: []const Def,
    flags: packed struct(u16) {
        auto: bool = false,
        marker: bool = false,
        unsafe_: bool = false,
        fundamental: bool = false,
        coinductive: bool = false,
        paren_sugar: bool = false,
        const_: bool = false,
        /// Its impls may specialize.
        specialization: bool = false,
        deny_explicit_impl: bool = false,
        /// No object has it, whatever its items say.
        no_object: bool = false,
        skip_array_method: bool = false,
        skip_boxed_slice_method: bool = false,
        _: u4 = 0,
    },
};

pub const Impl = struct {
    /// Null for an inherent impl. `args` start with the self type.
    trait: ?struct {
        def: Def,
        args: ty.List,
        polarity: ty.Polarity,
        constness: ty.Constness,
        /// The header takes any lifetimes: it fixes none and names none twice.
        any_lifetimes: bool,
    },
    self: ty.Ty,
    items: []const Def,
    /// `default impl`, or an impl with `default` items.
    has_defaults: bool,

    /// The impl item that provides a trait item. Null means the trait's default.
    pub fn provides(self: *const Impl, q: anytype, trait_item: Def) ?Def {
        for (self.items) |item| {
            if (q.name(item) == q.name(trait_item) and q.kind(item) == q.kind(trait_item)) return item;
        }
        return null;
    }

    /// Whether no more special impl can replace `item`: `default` on a sibling says nothing about it.
    pub fn settles(self: *const Impl, q: anytype, impl_def: Def, item: ?Def) bool {
        if (!self.has_defaults) return true;
        const d = item orelse return false;
        if (comptime !@hasDecl(std.meta.Child(@TypeOf(q)), "node")) return false;
        if (q.node(impl_def).item_impl.flags.is_default) return false;
        return switch (q.node(d)) {
            inline .item_fn, .item_type, .item_const => |node| !node.flags.is_default,
            else => false,
        };
    }
};

/// The outermost constructor of a self type. Two types with different keys never unify.
/// `any` is for parameters, aliases and inference variables.
pub const SelfKey = union(enum) {
    any,
    prim: ty.Prim,
    arbitrary_int: struct { signed: bool, bits: u7 },
    def: Def,
    ref: ty.Mutability,
    ptr: ty.Mutability,
    slice,
    array,
    tuple: u32,
    fn_ptr: u32,
    /// Closures and function items, by definition.
    dynamic: ?Def,

    pub fn of(types: ty.Types, t: ty.Ty) SelfKey {
        return switch (types.get(t)) {
            .prim => |p| .{ .prim = p },
            .arbitrary_int => |v| .{ .arbitrary_int = .{ .signed = v.value.signed, .bits = v.value.bits } },
            .adt => |x| .{ .def = x.def },
            .foreign => |x| .{ .def = x.def },
            inline .fn_def, .closure, .coroutine, .coroutine_closure => |x| .{ .def = x.def },
            .ref => |x| .{ .ref = x.mutability },
            .ptr => |x| .{ .ptr = x.mutability },
            .slice => .slice,
            .array => .array,
            .tuple => |x| .{ .tuple = @intCast(types.items(x.elems).len) },
            .fn_ptr => |x| .{ .fn_ptr = @intCast(types.items(types.field(x.sig, .sig, .tys)).len) },
            .dynamic => |x| .{ .dynamic = for (types.items(x.preds)) |p| {
                switch (types.get(p.term())) {
                    .exists_trait => |e| break e.trait,
                    else => {},
                }
            } else null },
            .pattern => |x| of(types, x.ty),
            .infer => .any,
            else => .any,
        };
    }
};

/// Definitions the language itself refers to, spelled as in `#[lang = ".."]`.
/// Add a name when a rule of the language needs it, never for a library's sake.
pub const LangItem = enum {
    arbitrary_int,
    error_union,
    error_union_widen,
    error_union_from,
    arbitrary_signed,
    int_from,
    int_try_from,
    sized,
    meta_sized,
    pointee_sized,
    unsize,
    try_as_dyn,
    copy,
    clone,
    sync,
    freeze,
    unpin,
    destruct,
    tuple_trait,
    discriminant_kind,
    offset_of,
    pointee_trait,
    drop,
    async_drop,
    drop_glue,
    drop_with,
    manually_drop,
    phantom_data,
    owned_box,
    unsafe_cell,
    maybe_uninit,
    maybe_dangling,
    coerce_unsized,
    dispatch_from_dyn,
    structural_peq,
    fn_ptr_trait,
    transmute_trait,
    plain_data,
    zeroable,
    add,
    sub,
    mul,
    div,
    rem,
    neg,
    not,
    bitxor,
    bitand,
    bitor,
    shl,
    shr,
    add_assign,
    sub_assign,
    mul_assign,
    div_assign,
    rem_assign,
    bitxor_assign,
    bitand_assign,
    bitor_assign,
    shl_assign,
    shr_assign,
    eq,
    partial_ord,
    index,
    index_mut,
    deref,
    deref_mut,
    deref_target,
    receiver,
    receiver_target,
    deref_pure,
    legacy_receiver,
    @"fn",
    fn_mut,
    fn_once,
    fn_once_output,
    async_fn,
    async_fn_mut,
    async_fn_once,
    async_fn_once_output,
    async_fn_kind_helper,
    async_fn_kind_upvars,
    iterator,
    future_trait,
    future_output,
    wait_future,
    coroutine,
    coroutine_state,
    coroutine_yield,
    coroutine_return,
    call_ref_future,
    call_once_future,
    async_iterator,
    Option,
    Some,
    None,
    Ok,
    Err,
    Poll,
    Ready,
    Pending,
    Context,
    ResumeTy,
    Range,
    RangeFrom,
    RangeFull,
    RangeInclusive,
    RangeTo,
    RangeToInclusive,
    range_inclusive_new,
    into_iter,
    next,
    walk,
    walk_run,
    into_future,
    poll,
    branch,
    from_output,
    from_residual,
    Try,
    Continue,
    Break,
    String,
    CStr,
    format_arguments,
    format_argument,
    panic,
    panic_fmt,
    panic_display,
    begin_panic,
    panic_nounwind,
    panic_bounds_check,
    panic_misaligned_pointer_dereference,
    panic_null_pointer_dereference,
    panic_const_add_overflow,
    panic_const_sub_overflow,
    panic_const_mul_overflow,
    panic_const_div_overflow,
    panic_const_rem_overflow,
    panic_const_neg_overflow,
    panic_const_shr_overflow,
    panic_const_shl_overflow,
    panic_const_div_by_zero,
    panic_const_rem_by_zero,
    panic_const_async_fn_resumed,
    panic_const_async_fn_resumed_panic,
    panic_const_gen_fn_none_panic,
    panic_cannot_unwind,
    panic_in_cleanup,
    panic_location,
    panic_impl,
    eh_personality,
    start,
    termination,

    global_alloc_ty,
    non_null,
    slice_len_fn,
    from,
    const_param_ty,
    pin,
    va_list,
    type_id,
    dyn_metadata,

    blaze_type_desc,
    blaze_described,
    blaze_struct,
    blaze_fields,
    blaze_field,
    field_representing_type,
    blaze_enum,
    blaze_variants,
    blaze_variant,
    blaze_variant_of,
    blaze_test_start,
    blaze_variant_representing_type,
    va_arg_safe,
    blaze_unit_enum,
    end,
    end_error,
    end_fn,
    abandon,
    /// Trusted count contracts for constructors and one-to-one projections.
    /// The second operand is the count, or the first owns that count.
    blaze_counted,
    blaze_preserves_count,
};

/// The one definition that code made by the compiler names as `item`. `drop_with` is never one: a program can have
/// several.
pub fn named(q: anytype, item: LangItem) error{MissingLangItem}!Def {
    return switch (item) {
        .drop_with => error.MissingLangItem,
        inline else => |x| q.lang(x) orelse error.MissingLangItem,
    };
}

/// What evaluating a constant in a type gives.
pub const Answer = union(enum) {
    value: ty.Term,
    /// The body needs a parameter that has no argument yet.
    open,
    cycle,
    fault: @import("../state.zig").Kept,
};

/// What a coroutine can hold while it is suspended, or why its graph could not be made.
pub const Held = struct {
    def: ids.Def,
    types: union(enum) { known: ty.List, refused: @import("../state.zig").Kept },

    pub fn before(_: void, l: Held, r: Held) bool {
        return l.def.raw() < r.def.raw();
    }
};
