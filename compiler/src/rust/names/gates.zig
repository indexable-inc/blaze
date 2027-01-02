//! Language features and unstable attributes that a crate writes (E0658). The blaze edition has them all on.
//! A compiler probe must not accept what the pinned compiler refuses, so an
//! attribute or ABI that no table lists is unknown and never accepted. `Crate.gate` judges the predicates of a `cfg`.
//! It also refuses, in every edition, a `cfg` that would remove an expression where one has to stand.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const Token = @import("../syntax/tokens.zig").Tag;
const defs = @import("defs.zig");
const tt = @import("tt.zig");
const stability = @import("stability.zig");
const names = @import("crate.zig");
const wordAt = @import("attrs.zig").wordAt;
const known = @import("../symbols.zig").known;
const Crate = names.Crate;
const Str = []const u8;
const ArrayList = std.ArrayList;
const StaticStringMap = std.StaticStringMap;
const mem = std.mem;
const Allocator = std.mem.Allocator;

const register_tool = "register_tool";
const cfg_word = "cfg";
const doc = "doc";
const rustdoc_internals = "rustdoc_internals";
const receiver_type = "receiver type";

pub const Use = struct {
    place: defs.Place,
    what: Str,
    kind: enum {
        /// `what` names the missing feature.
        feature,
        /// rustc refuses it with every feature.
        refused,
        /// Nothing here knows what rustc says of it. Only a probe asks.
        unjudged,
    },
};

const Gate = struct { Str, Str };

const attributes = StaticStringMap(Str).initComptime([_]Gate{
    .{ "allow_internal_unsafe", "allow_internal_unsafe" },
    .{ "allow_internal_unstable", "allow_internal_unstable" },
    .{ "cfi_encoding", "cfi_encoding" },
    .{ "compiler_builtins", "compiler_builtins" },
    .{ "const_continue", "loop_match" },
    .{ "coroutine", "coroutines" },
    .{ "coverage", "coverage_attribute" },
    .{ "custom_mir", "custom_mir" },
    .{ "default_lib_allocator", "allocator_internals" },
    .{ "export_stable", "export_stable" },
    .{ "ffi_const", "ffi_const" },
    .{ "ffi_pure", "ffi_pure" },
    .{ "force_target_feature", "effective_target_features" },
    .{ "fundamental", "fundamental" },
    .{ "instrument_fn", "instrument_fn" },
    .{ "lang", "lang_items" },
    .{ "linkage", "linkage" },
    .{ "loop_match", "loop_match" },
    .{ "marker", "marker_trait_attr" },
    .{ "may_dangle", "dropck_eyepatch" },
    .{ "move_size_limit", "large_assignments" },
    .{ "must_not_suspend", "must_not_suspend" },
    .{ "needs_allocator", "allocator_internals" },
    .{ "needs_panic_runtime", "needs_panic_runtime" },
    .{ "no_core", "no_core" },
    .{ "panic_runtime", "panic_runtime" },
    .{ "patchable_function_entry", "patchable_function_entry" },
    .{ "pattern_complexity_limit", "rustc_attrs" },
    .{ "pin_v2", "pin_ergonomics" },
    .{ "prelude_import", "prelude_import" },
    .{ "profiler_runtime", "profiler_runtime" },
    .{ "reexport_test_harness_main", "custom_test_frameworks" },
    .{ "register_attribute_tool", register_tool },
    .{ "register_lint_tool", register_tool },
    .{ register_tool, register_tool },
    .{ "rustc_align", "fn_align" },
    .{ "rustc_align_static", "static_align" },
    .{ "rustc_always_gca", "gca_min_const_items" },
    .{ "rustc_intrinsic", "intrinsics" },
    .{ "rustc_paren_sugar", "unboxed_closures" },
    .{ "rustc_splat", "splat" },
    .{ "rustc_unchecked_type_alias", "marked_unchecked_type_aliases" },
    .{ "rustc_unroll", "loop_hints" },
    .{ "sanitize", "sanitize" },
    .{ "stable", "staged_api" },
    .{ "test_runner", "custom_test_frameworks" },
    .{ "thread_local", "thread_local" },
    .{ "unstable", "staged_api" },
});
const stable_attributes = StaticStringMap(void).initComptime(.{
    .{"allow"},            .{"automatically_derived"}, .{cfg_word},             .{"cfg_attr"},
    .{"cold"},             .{"crate_name"},            .{"crate_type"},         .{"debugger_visualizer"},
    .{"deny"},             .{"deprecated"},            .{"derive"},             .{doc},
    .{"expect"},           .{"export_name"},           .{"feature"},            .{"forbid"},
    .{"global_allocator"}, .{"ignore"},                .{"inline"},             .{"instruction_set"},
    .{"link"},             .{"link_name"},             .{"link_ordinal"},       .{"link_section"},
    .{"macro_export"},     .{"macro_use"},             .{"must_use"},           .{"naked"},
    .{"no_builtins"},      .{"no_implicit_prelude"},   .{"no_link"},            .{"no_main"},
    .{"no_mangle"},        .{"no_std"},                .{"non_exhaustive"},     .{"optimize"},
    .{"panic_handler"},    .{"path"},                  .{"proc_macro"},         .{"proc_macro_attribute"},
    .{"recursion_limit"},  .{"repr"},                  .{"should_panic"},       .{"target_feature"},
    .{"test"},             .{"track_caller"},          .{"type_length_limit"},  .{"used"},
    .{"warn"},             .{"windows_subsystem"},     .{"collapse_debuginfo"}, .{"proc_macro_derive"},
});
/// Words inside the arguments of one attribute.
const arguments = [_]struct { Str, Str, Str }{
    .{ "repr", "simd", "repr_simd" },               .{ "link", cfg_word, "link_cfg" },
    .{ "used", "linker", "used_with_arg" },         .{ "used", "compiler", "used_with_arg" },
    .{ doc, cfg_word, "doc_cfg" },                  .{ doc, "auto_cfg", "doc_cfg" },
    .{ doc, "notable_trait", "doc_notable_trait" }, .{ doc, "masked", "doc_masked" },
    .{ doc, "fake_variadic", rustdoc_internals },   .{ doc, "search_unbox", rustdoc_internals },
    .{ doc, "keyword", rustdoc_internals },         .{ doc, "attribute", rustdoc_internals },
};
const abis = StaticStringMap(void).initComptime(.{ .{"Rust"}, .{"C"}, .{"C-unwind"}, .{"system"}, .{"system-unwind"} });
const unstable_abis = StaticStringMap(Str).initComptime([_]Gate{
    .{ "avr-interrupt", "abi_avr_interrupt" },
    .{ "avr-non-blocking-interrupt", "abi_avr_interrupt" },
    .{ "cmse-nonsecure-call", "abi_cmse_nonsecure_call" },
    .{ "cmse-nonsecure-entry", "cmse_nonsecure_entry" },
    .{ "custom", "abi_custom" },
    .{ "gpu-kernel", "abi_gpu_kernel" },
    .{ "llvm-intrinsic", "link_llvm_intrinsics" },
    .{ "msp430-interrupt", "abi_msp430_interrupt" },
    .{ "ptx-kernel", "abi_ptx" },
    .{ "riscv-interrupt-m", "abi_riscv_interrupt" },
    .{ "riscv-interrupt-s", "abi_riscv_interrupt" },
    .{ "rust-call", "unboxed_closures" },
    .{ "rust-cold", "rust_cold_cc" },
    .{ "rust-preserve-none", "rust_preserve_none_cc" },
    .{ "Swift", "abi_swift" },
    .{ "tail", "rust_tail_cc" },
    .{ "unadjusted", "abi_unadjusted" },
    .{ "vectorcall", "abi_vectorcall" },
    .{ "x86-interrupt", "abi_x86_interrupt" },
});
/// A node that is behind a feature wherever it stands.
const syntax = std.enums.directEnumArrayDefault(
    tree.Tag,
    ?Str,
    @as(?Str, null),
    @typeInfo(tree.Tag).@"enum".field_names.len,
    .{
        .item_macro = "decl_macro",
        .item_reuse = "fn_delegation",
        .item_trait_alias = "trait_alias",
        .pat_box = "box_patterns",
        .pat_guard = "guard_patterns",
        .pat_never = "never_patterns",
        .rtn_args = "return_type_notation",
        .ty_unsafe_binder = "unsafe_binders",
        .expr_become = "explicit_tail_calls",
        .expr_yeet = "yeet_expr",
        .expr_yield = "yield_expr",
    },
);
/// The nodes that `judge` looks at.
const judged = blk: {
    var set: std.EnumSet(tree.Tag) = .initMany(&.{
        .attr,       .item_fn,     .item_foreign_mod, .item_impl,    .item_const,
        .item_trait, .item_type,   .item_union,       .bound_trait,  .block,
        .field,      .param_const, .param_self,       .path,         .pat_slice,
        .stmt_expr,  .stmt_let,    .expr_attrs,       .expr_closure, .expr_for,
        .lit,        .ty_fn,
    });
    for (std.enums.values(tree.Tag)) |tag| if (syntax[@backingInt(tag)] != null) set.insert(tag);
    break :blk set;
};

const Walk = struct {
    a: Allocator,
    c: *const Crate,
    out: *ArrayList(Use),
    at: defs.Place,
    /// A probe must also know of what it cannot judge.
    probing: bool,
    free: *Free,
    /// Whether the path at `at` can have arguments, and whether its buffer has a word that can be `f16` or `f128`.
    arguments: bool = false,
    floats: bool = false,

    fn enabled(w: Walk, token: tree.Token, feature: Str) !bool {
        const s = try w.c.symbols.intern(feature);
        return w.c.enables(s) or stability.allowed(w.c, w.at, token, s);
    }

    fn needs(w: Walk, token: tree.Token, feature: Str) !void {
        if (!try w.enabled(token, feature)) {
            try w.out.append(w.a, .{ .place = w.at, .what = feature, .kind = .feature });
        }
    }

    fn unknown(w: Walk, what: Str) !void {
        if (!w.probing) return;
        try w.out.append(w.a, .{ .place = w.at, .what = what, .kind = .unjudged });
    }

    fn word(w: Walk, token: tree.Token) Str {
        return w.c.text(w.c.symbol(w.at, token));
    }

    fn abi(w: Walk, token: tree.OptToken) !void {
        const name = mem.trim(u8, w.word(token.unwrap() orelse return), "\"");
        if (unstable_abis.get(name)) |feature| return w.needs(token.unwrap().?, feature);
        if (!abis.has(name)) try w.unknown("abi");
    }

    fn attribute(w: Walk, node: @FieldType(tree.Node, "attr")) !void {
        // A path names a tool or a macro, which resolution judges.
        const name = w.c.text(wordAt(w.c, w.at) orelse return);
        const token = w.c.ast(w.at.buffer).token(node.path);
        if (attributes.get(name)) |feature| return w.needs(token, feature);
        if (mem.startsWith(u8, name, "rustc_")) return w.needs(token, "rustc_attrs");
        if (!stable_attributes.has(name)) return w.unknown("attribute");
        const v = w.c.view(w.at.buffer);
        for (arguments) |gate| {
            if (mem.eql(u8, name, gate[0])) {
                const start = @backingInt(node.args.start);
                const end = @backingInt(node.args.end);
                // Of `doc = concat!(..)` nothing is an argument.
                if (start == end or v.tokens.tags[start] != .l_paren) continue;
                for (start + 1..end) |i| {
                    if (v.tokens.tags[i - 1] != .l_paren and v.tokens.tags[i - 1] != .comma) continue;
                    if (tt.ident(v.tokens.tags[i]) and mem.eql(u8, v.word(@intCast(i)), gate[1])) {
                        try w.needs(token, gate[2]);
                    }
                }
            }
        }
    }

    /// Closures and async blocks may not have `#[track_caller]` where any expression may have attributes.
    fn tracked(w: Walk, attrs: tree.List, value: tree.Index) !void {
        const t = w.c.ast(w.at.buffer);
        if (value == .none) return;
        switch (t.tag(value)) {
            .expr_closure => {},
            .block => switch (t.as(.block, value).kind) {
                .async_, .async_move => {},
                .plain, .unsafe_, .const_, .gen, .gen_move, .async_gen, .async_gen_move, .try_ => return,
            },
            else => return,
        }
        for (t.list(attrs)) |n| {
            if (wordAt(w.c, .{ .buffer = w.at.buffer, .node = n }) == known("track_caller")) {
                try w.needs(t.token(n), "closure_track_caller");
            }
        }
    }

    /// Integers, `bool` and `char` are the stable types of a constant parameter.
    fn constParam(w: Walk, ty: tree.Index) !void {
        const t = w.c.ast(w.at.buffer);
        if (t.tag(ty) == .ty_path) {
            const path = t.as(.ty_path, ty).path;
            const r = w.c.path(.{ .buffer = w.at.buffer, .node = path }) orelse
                return w.unknown("constant parameter type");
            if (r.res == .prim) switch (r.res.prim) {
                .str, .f16, .f32, .f64, .f128, .never => {},
                else => return,
            };
        }
        try w.unknown("constant parameter type");
    }

    /// The methods of other receivers depend on what their types implement.
    fn receiver(w: Walk, ty: tree.Index) !void {
        if (ty == .none) return;
        const t = w.c.ast(w.at.buffer);
        switch (t.get(ty)) {
            .ty_self_implicit => return,
            .ty_paren => |x| return w.receiver(x.ty),
            .ty_ref => |x| return w.receiver(x.ty),
            .ty_path => |x| {
                const place: defs.Place = .{ .buffer = w.at.buffer, .node = x.path };
                const r = w.c.path(place) orelse return w.unknown(receiver_type);
                if (r.res == .self_type and r.unresolved == 0) return;
                if (r.res == .def and r.unresolved == 0) {
                    for (w.c.options.libraries) |h| {
                        for (h.langItems()) |item| {
                            const name = w.c.text(item.name);
                            if (item.def != r.res.def or
                                !(mem.eql(u8, name, "owned_box") or mem.eql(u8, name, "pin")))
                            {
                                continue;
                            }
                            const args = t.lastArgs(x.path);
                            if (args == .none or t.tag(args) != .angle_args) return w.unknown(receiver_type);
                            const list = t.list(t.as(.angle_args, args).args);
                            if (list.len != 1) return w.unknown(receiver_type);
                            return w.receiver(list[0]);
                        }
                    }
                }
            },
            else => {},
        }
        try w.unknown(receiver_type);
    }

    /// Only `F(A) -> B` is stable for the traits that have it, and only for them.
    fn callable(w: Walk, path: @FieldType(tree.Node, "path")) !void {
        const t = w.c.ast(w.at.buffer);
        for (t.list(path.segments)) |n| {
            if (t.as(.segment, n).args != .none) break;
        } else return;
        const r = w.c.path(w.at) orelse return;
        if (r.res != .def or path.segments.len == 0) return;
        const h = w.c.home(r.res.def);
        if (h.column(r.res.def, .kind) != .trait) return;
        const segments = t.list(path.segments);
        const segment = segments[segments.len - 1 - @min(r.unresolved, segments.len - 1)];
        const args = t.as(.segment, segment).args;
        const parens = switch (t.tag(if (args == .none) return else args)) {
            .paren_args => true,
            .angle_args => false,
            else => return,
        };
        if (parens != (stability.attribute(w.c, r.res.def, "rustc_paren_sugar") != null)) {
            try w.needs(t.token(segment), "unboxed_closures");
        }
    }

    fn float(w: Walk, path: @FieldType(tree.Node, "path")) !void {
        const t = w.c.ast(w.at.buffer);
        const segments = t.list(path.segments);
        if (segments.len == 0) return;
        const token = t.token(segments[0]);
        const name = w.word(token);
        if (!mem.eql(u8, name, "f16") and !mem.eql(u8, name, "f128")) return;
        const r = w.c.path(w.at) orelse return;
        if (r.res == .prim and (r.res.prim == .f16 or r.res.prim == .f128)) try w.needs(token, @tagName(r.res.prim));
    }

    fn judge(w: Walk) !void {
        const t = w.c.ast(w.at.buffer);
        const token = t.token(w.at.node);
        if (syntax[@backingInt(t.tag(w.at.node))]) |feature| return w.needs(token, feature);
        switch (t.get(w.at.node)) {
            .attr => |x| try w.attribute(x),
            .item_trait => |x| {
                if (x.impl_vis != .none) try w.needs(token, "impl_restriction");
                if (x.flags.is_auto) try w.needs(token, "auto_traits");
                if (x.flags.is_const) try w.needs(token, "const_trait_impl");
            },
            .item_impl => |x| {
                if (x.flags.is_negative) try w.needs(token, "negative_impls");
                if (x.flags.is_default) try w.specializes(token);
                if (x.flags.is_const) {
                    // The older place, after `impl`, is no longer read.
                    const tags = w.c.view(w.at.buffer).tokens.tags;
                    var i = @backingInt(token);
                    while (tags[i] != .kw_impl and tags[i] != .kw_const) i += 1;
                    if (tags[i] == .kw_impl) try w.unknown("constant impl") else try w.needs(token, "const_trait_impl");
                }
            },
            .item_fn => |x| {
                if (x.flags.is_default) try w.specializes(token);
                if (x.flags.is_gen) try w.needs(token, "gen_blocks");
                if (x.flags.is_final) try w.needs(token, "final_associated_functions");
                if (x.flags.names_hazard or x.effects.start != x.effects.end) try w.unknown("function qualifier");
                try w.abi(x.abi);
            },
            inline .item_type, .item_const => |x| if (x.flags.is_default) try w.specializes(token),
            .item_foreign_mod => |x| {
                try w.abi(x.abi);
                for (t.list(x.items)) |n| if (t.tag(n) == .item_type) try w.needs(t.token(n), "extern_types");
            },
            .item_union => |x| for (t.list(x.attrs)) |n| {
                if (wordAt(w.c, .{ .buffer = w.at.buffer, .node = n }) != known("repr")) continue;
                const attr = t.as(.attr, n);
                const v = w.c.view(w.at.buffer);
                for (@backingInt(attr.args.start)..@backingInt(attr.args.end)) |i| {
                    if (tt.ident(v.tokens.tags[i]) and mem.eql(u8, v.word(@intCast(i)), "transparent")) {
                        try w.needs(t.token(n), "transparent_unions");
                    }
                }
            },
            .ty_fn => |x| try w.abi(x.abi),
            .field => |x| {
                if (x.flags.is_unsafe) try w.needs(token, "unsafe_fields");
                if (x.default != .none) try w.needs(token, "default_field_values");
            },
            .bound_trait => |x| {
                if (x.flags.negative) try w.unknown("negative bound");
                if (x.flags.is_const or x.flags.maybe_const) try w.needs(token, "const_trait_impl");
                if (x.flags.is_async) try w.needs(token, "async_trait_bounds");
            },
            .param_const => |x| if (w.probing) try w.constParam(x.ty),
            .param_self => |x| if (w.probing) try w.receiver(x.ty),
            .path => |x| {
                if (w.arguments) try w.callable(x);
                if (w.floats) try w.float(x);
            },
            .block => |x| switch (x.kind) {
                .try_ => try w.needs(token, "try_blocks"),
                .gen, .gen_move, .async_gen, .async_gen_move => try w.needs(token, "gen_blocks"),
                .plain, .unsafe_, .const_, .async_, .async_move => {},
            },
            .stmt_let => |x| if (x.is_super == .yes) try w.needs(token, "super_let"),
            .pat_slice => |x| for (t.list(x.elems)) |n| {
                if (t.tag(n) != .pat_range) continue;
                const range = t.as(.pat_range, n);
                if (range.start != .none and range.end == .none) {
                    try w.needs(t.token(n), "half_open_range_patterns_in_slices");
                }
            },
            .expr_closure => |x| if (t.list(x.binder).len != 0) try w.needs(token, "closure_lifetime_binder"),
            .expr_for => |x| if (x.kind == .await) try w.needs(token, "async_for_loop"),
            .lit => if (w.c.view(w.at.buffer).tokens.tags[@backingInt(token)] == .float_lit or
                w.c.view(w.at.buffer).tokens.tags[@backingInt(token)] == .int_lit)
            {
                const word_ = w.word(token);
                inline for (.{ "f16", "f128" }) |f| {
                    if (mem.endsWith(u8, word_, f) and !mem.startsWith(u8, word_, "0x")) try w.needs(token, f);
                }
            },
            .stmt_expr => |x| {
                try w.tracked(x.attrs, x.value);
                if (w.probing) try w.tail(x);
            },
            .expr_attrs => |x| {
                const stands = try w.free.find(w.a, w.c, w.at);
                const removed = w.c.inactive.contains(w.at);
                if (stands != .element and (removed or w.c.conditional_exprs.contains(w.at))) {
                    try w.out.append(w.a, .{
                        .place = w.at,
                        .what = "this expression is required. Move `#[cfg]` before the enclosing statement or block",
                        .kind = .refused,
                    });
                    return;
                }
                if (removed) return;
                try w.tracked(x.attrs, x.value);
                if (stands == null) try w.needs(token, "stmt_expr_attributes");
            },
            else => {},
        }
    }

    fn tail(w: Walk, x: @FieldType(tree.Node, "stmt_expr")) !void {
        const t = w.c.ast(w.at.buffer);
        if (x.semi == .no) {
            for (t.list(x.attrs)) |n| {
                if (t.tag(n) != .attr) continue;
                if (wordAt(w.c, .{ .buffer = w.at.buffer, .node = n }) != known(cfg_word)) {
                    return w.unknown("attribute of an expression");
                }
            }
        }
    }

    fn specializes(w: Walk, token: tree.Token) !void {
        if (!try w.enabled(token, "min_specialization")) try w.needs(token, "specialization");
    }
};

/// Refuses what the crate writes without its feature, and what no feature allows.
pub fn check(a: Allocator, c: *Crate) !void {
    return checkFrom(a, c, .{});
}

/// Refuses what was written behind `from`.
pub fn checkFrom(a: Allocator, c: *Crate, from: From) !void {
    var out: ArrayList(Use) = .empty;
    try scan(a, c, &out, false, from);
    for (out.items) |use| {
        const token = c.ast(use.place.buffer).token(use.place.node);
        switch (use.kind) {
            .feature => if (!c.view(use.place.buffer).tokens.editionAt(@backingInt(token)).isBlaze())
                try c.fault(use.place, .feature_gate, use.what),
            .refused => try c.fault(use.place, .invalid_attribute, use.what),
            .unjudged => unreachable,
        }
    }
}

/// How many nodes each buffer had, and how many definitions there were, when somebody looked at all of them.
pub const From = struct {
    nodes: []const usize = &.{},
    rows: usize = 0,

    pub fn now(a: Allocator, c: *const Crate) !From {
        const nodes = try a.alloc(usize, c.sources().len);
        for (nodes, c.sources()) |*n, *source| n.* = source.tree.len();
        return .{ .nodes = nodes, .rows = c.rows.len };
    }
};

pub fn uses(a: Allocator, c: *const Crate, out: *ArrayList(Use)) !void {
    return scan(a, c, out, true, .{});
}

fn scan(a: Allocator, c: *const Crate, out: *ArrayList(Use), probing: bool, from: From) !void {
    var free: Free = .{};
    const floats = [_]ids.Symbol{ try c.symbols.intern("f16"), try c.symbols.intern("f128") };
    for (c.sources(), 0..) |*source, b| {
        const buffer: ids.Buffer = @fromBackingInt(@as(u32, @intCast(b)));
        const t = &source.tree;
        const first = if (b < from.nodes.len) from.nodes[b] else 0;
        if (first == t.len()) continue;
        const before = out.items.len;
        const words = c.view(buffer).tokens.text;
        const float = words.has(floats[0]) or words.has(floats[1]);
        // A node comes after what it is made of. So a path without arguments, as most are, costs one test.
        var args = false;
        for (first..t.len()) |i| {
            const node: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
            const tag = t.tag(node);
            if (tag == .angle_args or tag == .paren_args) args = true;
            if (!judged.contains(tag) or tag == .path and !args and !float) continue;
            const w: Walk = .{
                .a = a,
                .c = c,
                .out = out,
                .at = .{ .buffer = buffer, .node = node },
                .probing = probing,
                .free = &free,
                .arguments = args,
                .floats = float,
            };
            if (tag == .path) args = false;
            try w.judge();
        }
        if (out.items.len == before) continue;
        // Few crates come here, so only they pay for what `#[cfg]` removed.
        var dead = try std.DynamicBitSetUnmanaged.initEmpty(a, t.len());
        for (0..t.len()) |i| {
            const at: defs.Place = .{ .buffer = buffer, .node = @fromBackingInt(@as(u32, @intCast(i))) };
            // Only a statement or list element disappears with its expansion. An invisible
            // delimiter around a required expression must leave its cfg refusal visible.
            if (!c.inactive.contains(at)) {
                const tag = t.tag(at.node);
                if (tag != .stmt_expr and tag != .expr_attrs) continue;
                if (!c.active(at) and (tag == .stmt_expr or try free.find(a, c, at) == .element)) {
                    try bury(a, t, at.node, &dead);
                    if (tag == .expr_attrs) try buryExpanded(a, c, buffer, t, at.node, &dead);
                }
                continue;
            }
            // What `judge` says of a removed expression is about its place, so only what is in it is gone.
            if (t.tag(at.node) == .expr_attrs) {
                const x = t.as(.expr_attrs, at.node);
                try bury(a, t, x.value, &dead);
                for (t.list(x.attrs)) |n| try bury(a, t, n, &dead);
                try buryExpanded(a, c, buffer, t, at.node, &dead);
            } else try bury(a, t, at.node, &dead);
        }
        var kept = before;
        for (out.items[before..]) |use| {
            if (!dead.isSet(@backingInt(use.place.node))) {
                out.items[kept] = use;
                kept += 1;
            }
        }
        out.shrinkRetainingCapacity(kept);
    }
    for (c.rows.items(.kind)[from.rows..], c.rows.items(.place)[from.rows..], c.rows.items(
        .parent,
    )[from.rows..]) |kind, place, parent| {
        if (kind != .assoc_type or c.ast(place.buffer).tag(place.node) != .item_type) continue;
        const t = c.ast(place.buffer);
        const w: Walk = .{ .a = a, .c = c, .out = out, .at = place, .probing = probing, .free = &free };
        const row = c.row(parent);
        if (row.kind == .trait) {
            if (t.as(.item_type, place.node).ty != .none) try w.needs(t.token(place.node), "associated_type_defaults");
        } else if (c.ast(row.place.buffer).tag(row.place.node) == .item_impl and
            c.ast(row.place.buffer).as(.item_impl, row.place.node).trait == .none)
        {
            try w.needs(t.token(place.node), "inherent_associated_types");
        }
    }
}

/// Where an expression may have attributes: as an element of a list, such as an argument, as a statement, and before
/// the dot of a method call.
const Free = struct {
    /// Those of a buffer that was asked about.
    buffers: std.AutoHashMapUnmanaged(ids.Buffer, Positions) = .empty,
    const Positions = std.AutoHashMapUnmanaged(tree.Index, Stands);

    /// `#[cfg]` can remove an element or a statement, but not a receiver.
    const Stands = enum { element, receiver, expansion };

    /// Null if the attribute needs `stmt_expr_attributes` at this position.
    fn find(f: *Free, a: Allocator, c: *const Crate, from: defs.Place) !?Stands {
        var at = from;
        // Each expansion leads back to the older buffer of its call.
        while (true) {
            const t = c.ast(at.buffer);
            if (t.tag(at.node) == .stmt_macro) return .element;
            const slot = try f.buffers.getOrPut(a, at.buffer);
            if (!slot.found_existing) {
                slot.value_ptr.* = .empty;
                try collect(a, c, at.buffer, slot.value_ptr);
            }
            const stands = slot.value_ptr.get(at.node) orelse return null;
            if (stands != .expansion) return stands;
            at = c.sources()[@backingInt(at.buffer)].from.call;
        }
    }

    fn collect(a: Allocator, c: *const Crate, buffer: ids.Buffer, out: *Positions) !void {
        const t = c.ast(buffer);
        const tags = c.view(buffer).tokens.tags;
        for (0..t.len()) |i| {
            const list: []const tree.Index = switch (t.get(@fromBackingInt(@as(u32, @intCast(i))))) {
                .expr_call => |x| t.list(x.args),
                .expr_method => |x| method: {
                    try mark(a, t, tags, out, x.receiver, .receiver);
                    break :method t.list(x.args);
                },
                inline .expr_tuple, .expr_array => |x| t.list(x.elems),
                .stmt_expr => |x| {
                    try mark(a, t, tags, out, x.value, .element);
                    continue;
                },
                else => continue,
            };
            for (list) |n| try mark(a, t, tags, out, n, .element);
        }
        const from = c.sources()[@backingInt(buffer)].from;
        if (from != .call) return;
        const made = c.output(from.call) orelse return;
        if (made.buffer == buffer) try mark(a, t, tags, out, made.node, .expansion);
    }

    // Attributes and invisible macro delimiters preserve the position. Written parentheses do not.
    fn mark(
        a: Allocator,
        t: *const tree.Tree,
        tags: []const Token,
        out: *Positions,
        n: tree.Index,
        stands: Stands,
    ) !void {
        var value = t.bare(tags, n);
        while (value != .none) {
            switch (t.tag(value)) {
                .expr_attrs => {
                    try out.put(a, value, stands);
                    value = t.bare(tags, t.as(.expr_attrs, value).value);
                },
                .expr_macro, .expr_text => return out.put(a, value, stands),
                else => return,
            }
        }
    }
};

/// `cfg_attr` writes its result after the parsed tree, so burying the written attribute misses it.
fn buryExpanded(
    a: Allocator,
    c: *const Crate,
    buffer: ids.Buffer,
    t: *const tree.Tree,
    node: tree.Index,
    dead: *std.DynamicBitSetUnmanaged,
) !void {
    const x = t.as(.expr_attrs, node);
    for (t.list(x.attrs)) |n| {
        if (t.tag(n) != .attr) continue;
        if (wordAt(c, .{ .buffer = buffer, .node = n }) != known("cfg_attr")) continue;
        const attr = t.as(.attr, n);
        const start = @backingInt(attr.args.start);
        const end = @backingInt(attr.args.end);
        var i = t.kept.tags.len;
        while (i < t.len()) : (i += 1) {
            const grown: tree.Index = @fromBackingInt(@as(u32, @intCast(i)));
            const tok = @backingInt(t.token(grown));
            if (tok >= start and tok < end) try bury(a, t, grown, dead);
        }
    }
}

fn bury(a: Allocator, t: *const tree.Tree, from: tree.Index, dead: *std.DynamicBitSetUnmanaged) !void {
    var stack: ArrayList(tree.Index) = .empty;
    try stack.append(a, from);
    while (stack.pop()) |n| {
        if (n == .none and from != .none or dead.isSet(@backingInt(n))) continue;
        dead.set(@backingInt(n));
        switch (t.get(n)) {
            inline else => |x| inline for (comptime std.meta.fieldNames(@TypeOf(x))) |name| {
                const field = @field(x, name);
                if (@TypeOf(field) == tree.Index) try stack.append(a, field);
                if (@TypeOf(field) == tree.List) try stack.appendSlice(a, t.list(field));
            },
        }
    }
}

test "rust.names cfg removes elements and statements, and no other expression" {
    const fixture = struct {
        fn read(_: Allocator, source: Str) anyerror!Str {
            return source;
        }
    };
    const t = std.testing;
    // The last column counts errors in Blaze after changing each false condition to true.
    for ([_]struct { Str, usize, usize }{
        .{ "let _=(#[cfg(false)] 1,2); #[cfg(false)] 1; #[cfg(false)] 1", 0, 0 },
        // Nobody asks for the features of what is removed.
        .{
            "let _=[#[cfg(false)] #[coverage(off)] 1,2]; g2(#[cfg(false)] #[coverage(off)] 1); m!(#[cfg(false)] #[coverage(off)] 1)",
            0,
            0,
        },
        .{ "let _=[m!(#[cfg(false)] 1)]; let _=v![#[cfg(false)] 1]; m!(#[cfg(false)] 1)", 0, 0 },
        .{ "macro_rules! n { () => { #[cfg(all())] m!(#[cfg(false)] 1) } } let _=[n!()];", 0, 0 },
        .{ "let _=[#[cfg(all())] m!(#[cfg(any())] { Gone::B })];", 0, 0 },
        .{ "let _=[#[coverage(off)] m!(#[cfg(any())] 1),2];", 0, 0 },
        .{ "let _=[#[cfg_attr(all(), coverage(off))] m!(#[cfg(any())] 1),2];", 0, 0 },
        .{ "let _=[#[cfg_attr(all(), cfg_attr(all(), coverage(off)))] m!(#[cfg(any())] 1),2];", 0, 0 },
        .{ "let _=#[allow(unused)] m!(#[cfg(false)] 1);", 1, 1 },
        .{ "g2(#[cfg(all())] m!(#[cfg(false)] 1)); let _=(#[cfg(all())] m!(#[cfg(false)] 1),);", 0, 0 },
        .{ "let _=[(#[allow(unused)] m!(#[cfg(false)] 1))];", 1, 1 },
        .{ "#[cfg(false)] {let _=(#[cfg(false)] 1);}", 0, 1 },
        .{ "let mut a=1; #[cfg(false)] a=2;", 1, 1 },
        .{ "let mut a=1; #[cfg(false)] a+=1; #[cfg(false)] a+1;", 2, 2 },
        .{ "let _=#[cfg(false)] 1; let _=(#[cfg(false)] 1); let _=||#[cfg(false)] 1;", 3, 3 },
        .{ "let _=m!(#[cfg(false)] 1u8); let _=m!(#[cfg(false)] 1u8).count_ones();", 2, 2 },
        .{ "match 1{_=>#[cfg(false)] 1}; if #[cfg(false)] true {}", 2, 2 },
        .{ "#[cfg(all())] 1+2", 1, 1 },
        .{ "#[cfg_attr(all(), cfg(all()))] 1+2", 1, 1 },
        .{ "#[cfg_attr(all(), cfg_attr(all(), cfg(all())))] 1+2", 1, 1 },
        .{ "#[cfg_attr(any(), cfg(all()))] 1+2", 0, 0 },
        .{ "let _=(#[cfg_attr(all(), cfg(all()))] 1,2);", 0, 0 },
    }) |case| {
        for ([_]struct { ids.Edition, bool }{ .{ .rust2021, false }, .{ .blaze, false }, .{ .blaze, true } }) |run| {
            const edition, const holds = run;
            var arena = std.heap.ArenaAllocator.init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            errdefer std.debug.print("{t} {} {s}\n", .{ edition, holds, case[0] });
            const body = if (holds) try mem.replaceOwned(u8, a, case[0], "false", "true") else case[0];
            const syms = try a.create(tt.Symbols);
            try syms.init(a);
            const text = try std.fmt.allocPrint(
                a,
                "#![feature(stmt_expr_attributes)] macro_rules! m{{($e:expr)=>{{$e}}}} macro_rules! v{{($($e:expr),*)=>{{[$($e),*]}}}} fn g2(){{}} fn g(){{{s}}}",
                .{body},
            );
            var c = try names.build(a, .{
                .symbols = syms,
                .id = @fromBackingInt(0),
                .name = "sample",
                .file = text,
                .read = fixture.read,
                .edition = edition,
            });
            try check(a, &c);
            for (c.faults()) |f| try t.expectEqual(defs.Code.invalid_attribute, f.code);
            try t.expectEqual(if (holds) case[2] else case[1], c.faults().len);
        }
    }
}
