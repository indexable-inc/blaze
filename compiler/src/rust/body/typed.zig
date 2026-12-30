//! The checker's answer for one body. Columns are indexed by the ids of
//! `hir.Body`. No inference variable is left; regions are erased.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const hir = @import("hir.zig");
const Def = ids.Def;

/// Applied to an expression in order, after it is evaluated.
const Table = @import("../types/infer.zig").Table;
const query = @import("../types/query.zig");
const mem = std.mem;
const Allocator = std.mem.Allocator;

pub const Adjust = struct { kind: Kind, target: ty.Ty };
pub const Kind = union(enum) {
    convert: Def,
    never_to_any,
    /// `*`; with `via` through `Deref` or `DerefMut`.
    deref: ?ty.Mutability,
    borrow: struct { mutability: ty.Mutability, two_phase: bool },
    borrow_raw: ty.Mutability,
    reify_fn,
    /// To another pointer type for the same function: an unsafe one, or one with fewer lifetimes in its binder.
    unsafe_fn,
    closure_fn: struct { is_unsafe: bool },
    mut_to_const_ptr,
    /// `CoerceUnsized`, or a built-in unsizing when both sides are pointers.
    unsize,
};

/// What a path, call, method, operator, index or field means.
pub const Resolution = union(enum) {
    /// Primitive operator, index of a slice or array.
    builtin,
    local: hir.Local,
    /// A function, method, const, constructor, static: with all arguments.
    /// `left`: a trait's constant in a pattern, whose impl leaves it to the trait.
    item: struct { def: Def, args: ty.List, left: bool = false, literal: enum { none, constant, runtime } = .none },
    field: u32,
    variant: u32,
    /// A const parameter.
    const_param: ty.Const,
    /// The path of an `offset_of!`, a range of `offsets`.
    offset: hir.Range(Offset),
};

/// One field on the path of an `offset_of!`, from the type that holds it.
pub const Offset = struct { ty: ty.Ty, variant: u32, field: u32 };

pub const CaptureMode = union(enum) { by_value, by_ref: enum { shared, unique_immutable, mutable } };
pub const Capture = struct {
    local: hir.Local,
    /// Fields and derefs from the local to the captured place.
    path: []const union(enum) { deref, field: struct { index: u32, variant: u32, ty: ty.Ty } },
    ty: ty.Ty,
    mode: CaptureMode,
};
pub const Closure = struct {
    def: Def,
    kind: ty.ClosureKind,
    signature: struct { regions: u32, sig: ty.Sig, constness: ty.Constness = .not, bound: ty.List = .no_args },
    captures: []const Capture,
    known: query.Callable.Known = .all,
    /// For coroutines.
    coroutine: ?query.Coroutine.Kind = null,
    yield_ty: ty.Ty = .unit,
    resume_ty: ty.Ty = .unit,
    return_ty: ty.Ty = .unit,
    /// Of an async closure: the future that a call of it returns, which has the same name. It captured
    /// the arguments first and then what `taken` says.
    /// With `moved`, a second one is what `call_once` returns, under that name: it captured the closure's own captures.
    task: []const Closure = &.{},
    taken: []const query.Coroutine.Taken = &.{},
    moved: ?Def = null,

    /// Lets the solver call it.
    pub fn record(cl: Closure, table: *Table) !void {
        var short: [8]ty.Arg = undefined;
        const args = if (cl.captures.len <= short.len)
            short[0..cl.captures.len]
        else
            try table.a.alloc(ty.Arg, cl.captures.len);
        defer if (cl.captures.len > short.len) table.a.free(args);
        for (args, cl.captures) |*arg, cap| arg.* = .of(.ty, cap.ty);
        try table.setClosure(cl.def, .{
            .kind = cl.kind,
            .known = cl.known,
            .moved = cl.moved,
            .signature = .{
                .regions = cl.signature.regions,
                .sig = cl.signature.sig,
                .constness = cl.signature.constness,
                .bound = cl.signature.bound,
                .has_self = false,
            },
            .captures = try table.ts.list(args),
        });
    }
};

pub const BindingMode = union(enum) { move, ref: ty.Mutability };

/// The value of an opaque type, in the parameters of the body's owner.
pub const Opaque = struct {
    def: Def,
    ty: ty.Ty,
    /// Of an alias: what the owner's result names it with, erased. Each type and constant is another parameter.
    args: ?ty.List = null,
};

/// Predicate `predicate` of `def` at `args`, needed at `at`. Coercions to
/// `dyn` are not listed: `Adjust.unsize` already has their place and type.
pub const Outlives = struct {
    /// The call, path, method, literal or coercion that needs it.
    at: hir.Expr,
    /// Fn, impl, trait or type; none for a `goal`. For an opaque type, `predicate` indexes its `itemBounds`.
    def: Def,
    need: @import("../types/outlives.zig").Need,
    /// All arguments of `def`, regions erased.
    args: ty.List,
    /// The instantiated left side: a type or a region, erased.
    subject: ty.Term,
    /// `re_static` when declared so. `re_erased`: read the declaration for its identity.
    bound: ty.Region,
};

pub const Given = struct { call: hir.Expr, value: hir.Expr };
pub const MemberGoal = struct { at: hir.Expr, pred: ty.Term };

pub const Typed = struct {
    /// The field index belongs to the receiver after autoderef. Tuples have no definition.
    pub fn fieldDef(t: *const Typed, types: ty.Types, q: anytype, i: usize, receiver: hir.Expr) !?Def {
        if (t.resolution[i] != .field) return null;
        const r = @backingInt(receiver);
        const end = t.adjust_at[r + 1];
        const base = if (end == t.adjust_at[r]) t.expr_ty[r] else t.adjusts[end - 1].target;
        if (types.tag(base) != .adt) return null;
        return (try q.adt(types.get(base).adt.def)).variants[0].fields[t.resolution[i].field];
    }

    /// What an instance replaced the owner's generics with.
    args: ty.List = .no_args,
    expr_ty: []const ty.Ty,
    /// Range of `adjusts` for expression i is `adjust_at[i]..adjust_at[i + 1]`.
    adjust_at: []const u32,
    adjusts: []const Adjust,
    /// Arguments that calls take from their scope; by call, then by parameter.
    given: []const Given = &.{},
    resolution: []const Resolution,
    offsets: []const Offset = &.{},
    pat_ty: []const ty.Ty,
    /// Implicit dereferences before the pattern, outermost first. An error union can come
    /// last: the pattern then applies to the member, or smaller union, `pat_ty` names.
    pat_derefs: []const []const ty.Ty,
    pat_resolution: []const Resolution,
    /// Indices within the checked variant, in HIR field_inits then field_pats order.
    /// An unvisited label has no index.
    label_indices: []const u32 = &.{},
    /// For `bind` patterns.
    pat_mode: []const BindingMode,
    ty_nodes: []const ty.Ty,
    local_ty: []const ty.Ty,
    closures: []const Closure,
    opaque_defs: []const Opaque = &.{},
    /// Every copy of the call must prove this after its payload field is known.
    member_goals: []const MemberGoal = &.{},
    /// Type annotations with their regions kept, for the borrow checker.
    annotations: []const Annotation,
    /// What types could not decide. A stage that accepts the body has to prove each.
    outlives: []const Outlives = &.{},
    /// The body is unusable for later stages when any is present.
    faults: []const Fault,

    /// `args` has the arguments that the item of a path is given, first to last. They can end early.
    /// `owner` has the type that a path names before a constructor or the member of an inherent impl.
    /// `constructor` has the type whose constructor a pattern names.
    /// `signature` has a closure's inputs and result, with what the source leaves out inferred.
    pub const Annotation = struct {
        ty: ty.Term,
        on: union(enum) {
            pat: hir.Pat,
            constructor: hir.Pat,
            expr: hir.Expr,
            args: hir.Expr,
            owner: hir.Expr,
            signature: hir.Expr,
        },
    };
};

/// `a` and `b` can mention inference variables: read them only while the body's interner lives.
pub const Fault = struct {
    origin: hir.Origin,
    code: Code,
    a: ty.Term = .err,
    b: ty.Term = .err,
    name: ids.Symbol = .empty,
    member: bool = false,
    record_owner: ids.Symbol = .empty,
    replacement: ids.Symbol = .empty,
    implied_by: Def = .none,
    output: ty.Term = .err,
    closure: bool = false,
    /// What stands at an exit of a function that returns `T ! E`, whose exits give `T`.
    exit: enum { no, value, failure, other } = .no,
};

/// The text exists only at instantiation. Keep its byte offset and the call site together in the instance refusal.
pub fn badCode(queue: anytype, owner: Def, origin: hir.Origin, pos: usize, reason: []const u8) anyerror {
    const print = std.fmt.allocPrint;
    if (queue.q.reads) |r| r.touch(.faulty);
    const home = queue.q.db.crates.forReport(owner.crate);
    const site = home.find(origin.place, @backingInt(origin.token)) catch |err| return err;
    const location = if (site) |s| blk: {
        const at = s.text.place(s.offset);
        break :blk print(queue.scratch, " ({s}:{d}:{d})", .{ s.file, at.line, at.column }) catch |err| return err;
    } else "";
    queue.out.fault = print(queue.a, "{s} at byte {d}: {s}{s}", .{
        @tagName(Code.bad_code),
        pos,
        reason,
        location,
    }) catch |err| return err;
    queue.out.step = .bodies;
    return error.BodyFault;
}

/// Why a body was refused, as text for an item that needs the body: "code left while evaluating `f`".
pub const Reason = struct {
    code: Code,
    left: []const u8 = "",
    /// The functions and constants that were evaluated then, the inner one first. Only `during` adds one.
    evaluated: []const u8 = "",

    const behind = " while evaluating ";

    pub fn write(r: Reason, a: Allocator) Allocator.Error![]const u8 {
        std.debug.assert(r.evaluated.len == 0);
        return if (r.left.len == 0) @tagName(r.code) else mem.concat(a, u8, &.{ @tagName(r.code), " ", r.left });
    }

    /// `reason`, and the name of what was evaluated.
    pub fn during(a: Allocator, reason: []const u8, name: []const u8) Allocator.Error![]const u8 {
        return mem.concat(a, u8, &.{ reason, behind, "`", name, "`" });
    }

    /// Null for a reason that no body gave.
    pub fn read(reason: []const u8) ?Reason {
        const word = mem.sliceTo(reason, ' ');
        const code = std.meta.stringToEnum(Code, word) orelse return null;
        const left, const evaluated = mem.cut(u8, reason[word.len..], behind) orelse .{ reason[word.len..], "" };
        return .{ .code = code, .left = mem.trimStart(u8, left, " "), .evaluated = evaluated };
    }

    test "rust.check the reason that a body was refused for is read back" {
        const t = std.testing;
        for ([_]struct { Reason, []const []const u8 }{
            .{ .{ .code = .mismatched_types }, &.{} },
            .{ .{ .code = .integer_out_of_range, .left = "u8" }, &.{} },
            .{ .{ .code = .mismatched_types, .left = "&mut i64", .evaluated = "`X`" }, &.{"X"} },
            .{ .{ .code = .no_method, .left = "&str", .evaluated = "`f` while evaluating `X`" }, &.{ "f", "X" } },
            .{ .{ .code = .no_method, .evaluated = "`f`" }, &.{"f"} },
        }) |case| {
            var arena = std.heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const expected, const evaluated = case;
            var text = try (Reason{ .code = expected.code, .left = expected.left }).write(arena.allocator());
            for (evaluated) |name| text = try during(arena.allocator(), text, name);
            try t.expectEqualDeep(expected, read(text));
        }
        try t.expectEqual(null, read("E0204"));
    }
};

/// rustc's code where one exists. `gap` is legal Rust that blaze does not check yet.
pub const Code = enum(u16) {
    gap = 0,
    argument_count = 61,
    /// The same for a closure, or for what else is called through a trait.
    closure_argument_count = 57,
    variadic_argument_count = 60,
    /// C passes this type to `...` only as a wider one, and Rust does not convert it silently.
    unpromoted_variadic = 617,
    wrong_generic_count = 107,
    not_a_struct_field = 560,
    /// `dyn Trait` names a trait that no object can have.
    no_object = 38,
    unsatisfied_bound = 277,
    /// Whether a goal holds leads to ever more goals, or back to itself.
    endless_goal = 275,
    /// `*` leads from the type through more types than `recursion_limit` allows.
    endless_deref = 55,
    /// A call gives, or takes, a value whose size nobody knows: `*x` for a `Box<dyn A>`.
    unsized_move = 161,
    projection_mismatch = 271,
    type_annotations_needed = 282,
    /// Several impls could answer a bound.
    undecided_bound = 283,
    undecided_projection = 284,
    /// `Trait::function()` where nothing says for which type.
    undecided_self = 790,
    /// What a bound such as `F: Fn(A)` passes is not what the function or closure takes.
    call_inputs = 631,
    call_arity = 593,
    closure_kind = 525,
    /// The signature of a closure names the closure.
    closure_in_itself = 644,
    /// An `if` without an `else` where a value is expected.
    missing_else = 317,
    /// `return;` in a function that gives a value.
    missing_return_value = 69,
    /// `return`, `?` or `become` of a constant, a static, a length or a discriminant.
    return_outside_function = 572,
    /// `become` of something other than a call.
    tail_call_operand = 60025,
    /// `yield` where no turn of a loop waits for a value: outside a function that says `yields T`, or in a closure in
    /// one.
    yield_outside_walk = 627,
    /// The ends of a range pattern are neither numbers nor characters.
    unordered_range = 29,
    /// A function gives back a trait object by value.
    object_return = 746,
    /// A closure that can be called again gives away what it holds.
    moved_capture = 507,
    mismatched_types = 308,
    cast_to_bool = 54,
    cast_to_char = 604,
    non_primitive_cast = 605,
    invalid_cast = 606,
    no_field = 609,
    no_method = 599,
    not_callable = 618,
    ambiguous_method = 34,
    /// `A::B::c`: which trait's `B`.
    ambiguous_member_type = 223,
    not_dereferencable = 614,
    unary_operand = 600,
    not_indexable = 608,
    /// An `inline for` over something that has no members.
    not_iterable = 60013,
    private = 616,
    private_item = 624,
    /// A visible function's signature mentions a type hidden here.
    private_type = 60026,
    /// A struct literal or pattern names a field that is private here.
    private_member = 451,
    private_constructor = 603,
    non_exhaustive = 4,
    refutable = 5,
    duplicate_field = 62,
    missing_field = 63,
    array_pattern_length = 527,
    array_pattern_minimum = 528,
    /// The length depends on a parameter, or a pattern with a rest cannot say what it is.
    array_pattern_open = 730,
    expected_sequence = 529,
    literal_panic = 80,
    /// A pattern names a constant whose value depends on a parameter.
    open_constant = 158,
    thin_to_wide = 607,
    /// `*const dyn T as *const (dyn T + Send)`.
    added_auto_trait = 804,
    invalid_operand = 369,
    assigned_operand = 368,
    integer_out_of_range = 10001,
    /// `naked_asm!` outside a naked function, or `asm!` in one.
    misplaced_assembly = 10002,
    /// A parameter of a naked function is a pattern.
    naked_parameter = 10003,
    naked_body = 787,
    naked_attribute = 736,
    invalid_place = 70,
    /// `&raw const` or `&raw mut` of a value that has no address once the expression ends.
    invalid_raw_place = 745,
    /// The left side of `+=` is no place.
    invalid_changed_place = 67,
    /// What a place is reached through, a type such as `Rc` or a closure that is `Fn`, gives it only to read.
    fixed_borrow = 596,
    fixed_assignment = 594,
    needs_unsafe = 133,
    /// A destructor that is called or named: its value would be dropped twice.
    named_destructor = 40,
    // blaze edition rules have no rustc number.
    wildcard_enum_arm = 60001,
    // 60002 to 60004 and 60017 are flow faults.
    write_the_type = 60005,
    no_such_member = 60006,
    /// No value in scope has the type of a `using` parameter, or several do.
    missing_capability = 60011,
    ambiguous_capability = 60012,
    /// The 2027 edition: a call changes a place, keeps one, or only looks at one, and its argument does not say so.
    unmarked_change = 60014,
    unmarked_keep = 60015,
    needless_change = 60016,
    bad_code = 60017,
    sealed_field = 60018,
    counterexample = 60020,
    unproved = 60021,
    end_error = 60019,
    fallible_static = 60022,
    newer_method = 60027,
    not_const = 15,
    thread_local_in_constant = 625,
    /// A type that stands for the members of an `inline for` reaches code outside it.
    member_escapes = 2,
    /// The item names the alias with something other than its own parameters, or gives it a type with others.
    opaque_parameters = 3,
    other = 1,

    /// Whether a fault with this code can have no type to show.
    pub fn typeless(code: Code) bool {
        return switch (code) {
            .newer_method => true,
            .argument_count,
            .closure_argument_count,
            .variadic_argument_count,
            .call_arity,
            .wrong_generic_count,
            .write_the_type,
            .invalid_place,
            .invalid_raw_place,
            .invalid_changed_place,
            .return_outside_function,
            .tail_call_operand,
            .yield_outside_walk,
            .named_destructor,
            .literal_panic,
            .counterexample,
            .unproved,
            .sealed_field,
            => true,
            else => false,
        };
    }

    pub fn state(code: Code) @import("../state.zig").State {
        return switch (code) {
            .bad_code, .fallible_static, .counterexample, .newer_method => .wrong,
            .gap, .unproved => .gap,
            .argument_count,
            .closure_argument_count,
            .variadic_argument_count,
            .unpromoted_variadic,
            .wrong_generic_count,
            .not_a_struct_field,
            .unsatisfied_bound,
            .unsized_move,
            .endless_goal,
            .endless_deref,
            .projection_mismatch,
            .type_annotations_needed,
            .undecided_bound,
            .undecided_projection,
            .undecided_self,
            .call_inputs,
            .call_arity,
            .closure_kind,
            .closure_in_itself,
            .missing_else,
            .missing_return_value,
            .return_outside_function,
            .tail_call_operand,
            .yield_outside_walk,
            .unordered_range,
            .object_return,
            .moved_capture,
            .mismatched_types,
            .cast_to_bool,
            .cast_to_char,
            .non_primitive_cast,
            .invalid_cast,
            .no_field,
            .no_method,
            .not_callable,
            .ambiguous_method,
            .ambiguous_member_type,
            .not_dereferencable,
            .unary_operand,
            .not_indexable,
            .not_iterable,
            .private,
            .private_item,
            .private_type,
            .private_member,
            .private_constructor,
            .sealed_field,
            .end_error,
            .non_exhaustive,
            .refutable,
            .duplicate_field,
            .missing_field,
            .array_pattern_length,
            .array_pattern_minimum,
            .array_pattern_open,
            .expected_sequence,
            .thin_to_wide,
            .added_auto_trait,
            .invalid_operand,
            .assigned_operand,
            .integer_out_of_range,
            .misplaced_assembly,
            .naked_parameter,
            .naked_body,
            .naked_attribute,
            .invalid_place,
            .invalid_raw_place,
            .invalid_changed_place,
            .fixed_borrow,
            .fixed_assignment,
            .needs_unsafe,
            .named_destructor,
            .wildcard_enum_arm,
            .write_the_type,
            .no_such_member,
            .missing_capability,
            .ambiguous_capability,
            .unmarked_change,
            .unmarked_keep,
            .needless_change,
            .not_const,
            .member_escapes,
            .no_object,
            .opaque_parameters,
            .literal_panic,
            .open_constant,
            .other,
            .thread_local_in_constant,
            => .wrong,
        };
    }
};
