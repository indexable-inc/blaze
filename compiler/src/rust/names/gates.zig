//! Language features and unstable attributes that a crate writes (E0658).
//! A compiler probe must not accept what the pinned compiler refuses, so an
//! attribute or ABI that no table lists is unknown and never accepted.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("defs.zig");
const tt = @import("tt.zig");
const stability = @import("stability.zig");
const Crate = @import("crate.zig").Crate;
const Str = []const u8;

/// `feature` names the missing feature. Without one, `what` is not judged here.
pub const Use = struct { place: defs.Place, what: Str, feature: bool };

const Gate = struct { Str, Str };

const attributes = [_]Gate{
    .{ "allow_internal_unsafe", "allow_internal_unsafe" }, .{ "allow_internal_unstable", "allow_internal_unstable" },
    .{ "coroutine", "coroutines" },                        .{ "coverage", "coverage_attribute" },
    .{ "ffi_const", "ffi_const" },                         .{ "ffi_pure", "ffi_pure" },
    .{ "fundamental", "fundamental" },                     .{ "lang", "lang_items" },
    .{ "linkage", "linkage" },                             .{ "marker", "marker_trait_attr" },
    .{ "may_dangle", "dropck_eyepatch" },                  .{ "must_not_suspend", "must_not_suspend" },
    .{ "needs_allocator", "allocator_internals" },         .{ "no_core", "no_core" },
    .{ "prelude_import", "prelude_import" },               .{ "stable", "staged_api" },
    .{ "thread_local", "thread_local" },                   .{ "unstable", "staged_api" },
};
const stable_attributes = std.StaticStringMap(void).initComptime(.{
    .{"allow"},              .{"automatically_derived"}, .{"cfg"},                 .{"cfg_attr"},       .{"cold"},
    .{"crate_name"},         .{"crate_type"},            .{"debugger_visualizer"}, .{"deny"},           .{"deprecated"},
    .{"derive"},             .{"doc"},                   .{"expect"},              .{"export_name"},    .{"feature"},
    .{"forbid"},             .{"global_allocator"},      .{"ignore"},              .{"inline"},         .{"instruction_set"},
    .{"link"},               .{"link_name"},             .{"link_ordinal"},        .{"link_section"},   .{"macro_export"},
    .{"macro_use"},          .{"must_use"},              .{"naked"},               .{"no_builtins"},    .{"no_implicit_prelude"},
    .{"no_link"},            .{"no_main"},               .{"no_mangle"},           .{"no_std"},         .{"non_exhaustive"},
    .{"optimize"},           .{"panic_handler"},         .{"path"},                .{"proc_macro"},     .{"proc_macro_attribute"},
    .{"recursion_limit"},    .{"repr"},                  .{"should_panic"},        .{"target_feature"}, .{"test"},
    .{"track_caller"},       .{"type_length_limit"},     .{"used"},                .{"warn"},           .{"windows_subsystem"},
    .{"collapse_debuginfo"}, .{"proc_macro_derive"},
});
/// Words inside the arguments of one attribute.
const arguments = [_]struct { Str, Str, Str }{
    .{ "repr", "simd", "repr_simd" },                 .{ "link", "cfg", "link_cfg" },
    .{ "doc", "cfg", "doc_cfg" },                     .{ "doc", "auto_cfg", "doc_cfg" },
    .{ "doc", "notable_trait", "doc_notable_trait" }, .{ "doc", "masked", "doc_masked" },
    .{ "doc", "fake_variadic", "rustdoc_internals" }, .{ "doc", "search_unbox", "rustdoc_internals" },
    .{ "doc", "keyword", "rustdoc_internals" },       .{ "doc", "attribute", "rustdoc_internals" },
};
const predicates = [_]Gate{
    .{ "contract_checks", "cfg_contract_checks" },                       .{ "overflow_checks", "cfg_overflow_checks" },
    .{ "relocation_model", "cfg_relocation_model" },                     .{ "sanitize", "cfg_sanitize" },
    .{ "sanitizer_cfi_generalize_pointers", "cfg_sanitizer_cfi" },       .{ "sanitizer_cfi_normalize_integers", "cfg_sanitizer_cfi" },
    .{ "target_has_reliable_f128", "cfg_target_has_reliable_f16_f128" }, .{ "target_has_reliable_f16", "cfg_target_has_reliable_f16_f128" },
    .{ "target_thread_local", "cfg_target_thread_local" },               .{ "ub_checks", "cfg_ub_checks" },
    .{ "version", "cfg_version" },
};
const abis = std.StaticStringMap(void).initComptime(.{ .{"Rust"}, .{"C"}, .{"C-unwind"}, .{"system"}, .{"system-unwind"} });

const Walk = struct {
    a: std.mem.Allocator,
    c: *const Crate,
    out: *std.ArrayList(Use),
    at: defs.Place,

    fn enabled(w: Walk, token: tree.Token, feature: Str) !bool {
        const s = try w.c.symbols.intern(feature);
        return w.c.enables(s) or stability.allowed(w.c, w.at, token, s);
    }
    fn needs(w: Walk, token: tree.Token, feature: Str) !void {
        if (!try w.enabled(token, feature)) try w.out.append(w.a, .{ .place = w.at, .what = feature, .feature = true });
    }
    fn unknown(w: Walk, what: Str) !void {
        try w.out.append(w.a, .{ .place = w.at, .what = what, .feature = false });
    }
    fn word(w: Walk, token: tree.Token) Str {
        return w.c.text(w.c.symbol(w.at, token));
    }
    fn abi(w: Walk, token: tree.OptToken) !void {
        const name = std.mem.trim(u8, w.word(token.unwrap() orelse return), "\"");
        if (std.mem.eql(u8, name, "rust-call")) return w.needs(token.unwrap().?, "unboxed_closures");
        if (!abis.has(name)) try w.unknown("abi");
    }
    fn words(w: Walk, args: tree.Range, table: []const Gate) !void {
        const v = w.c.view(w.at.buffer);
        for (@backingInt(args.start)..@backingInt(args.end)) |i| {
            if (!tt.ident(v.tokens.tags[i])) continue;
            for (table) |gate| if (std.mem.eql(u8, v.word(@intCast(i)), gate[0])) try w.needs(@fromBackingInt(@as(u32, @intCast(i))), gate[1]);
        }
    }
    fn attribute(w: Walk, node: @FieldType(tree.Node, "attr")) !void {
        const t = w.c.ast(w.at.buffer);
        const path = t.list(t.as(.path, node.path).segments);
        // A path names a tool or a macro, which resolution judges.
        if (path.len != 1) return;
        const token = t.token(path[0]);
        const name = w.word(token);
        if (std.mem.startsWith(u8, name, "rustc_")) return w.needs(token, "rustc_attrs");
        for (attributes) |gate| if (std.mem.eql(u8, name, gate[0])) return w.needs(token, gate[1]);
        if (!stable_attributes.has(name)) return w.unknown("attribute");
        if (std.mem.eql(u8, name, "cfg") or std.mem.eql(u8, name, "cfg_attr")) return w.words(node.args, &predicates);
        const v = w.c.view(w.at.buffer);
        for (arguments) |gate| if (std.mem.eql(u8, name, gate[0])) {
            for (@backingInt(node.args.start)..@backingInt(node.args.end)) |i| {
                if (tt.ident(v.tokens.tags[i]) and std.mem.eql(u8, v.word(@intCast(i)), gate[1])) try w.needs(token, gate[2]);
            }
        };
    }
    /// Integers, `bool` and `char` are the stable types of a constant parameter.
    fn constParam(w: Walk, ty: tree.Index) !void {
        const t = w.c.ast(w.at.buffer);
        if (t.tag(ty) == .ty_path) {
            const path = t.as(.ty_path, ty).path;
            const r = w.c.path(.{ .buffer = w.at.buffer, .node = path }) orelse return w.unknown("constant parameter type");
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
                const r = w.c.path(place) orelse return w.unknown("receiver type");
                if (r.res == .self_type and r.unresolved == 0) return;
                if (r.res == .def and r.unresolved == 0) for (w.c.options.libraries) |h| for (h.langItems()) |item| {
                    const name = w.c.text(item.name);
                    if (item.def != r.res.def or !(std.mem.eql(u8, name, "owned_box") or std.mem.eql(u8, name, "pin"))) continue;
                    const segments = t.list(t.as(.path, x.path).segments);
                    const args = t.as(.segment, segments[segments.len - 1]).args;
                    if (args == .none or t.tag(args) != .angle_args) return w.unknown("receiver type");
                    const list = t.list(t.as(.angle_args, args).args);
                    if (list.len != 1) return w.unknown("receiver type");
                    return w.receiver(list[0]);
                };
            },
            else => {},
        }
        try w.unknown("receiver type");
    }
    /// Only `F(A) -> B` is stable for the traits that have it, and only for them.
    fn callable(w: Walk, path: @FieldType(tree.Node, "path")) !void {
        const r = w.c.path(w.at) orelse return;
        if (r.res != .def or path.segments.len == 0) return;
        const h = w.c.home(r.res.def);
        if (h.row(r.res.def).kind != .trait) return;
        const t = w.c.ast(w.at.buffer);
        const segments = t.list(path.segments);
        const segment = segments[segments.len - 1 - @min(r.unresolved, segments.len - 1)];
        const args = t.as(.segment, segment).args;
        const parens = switch (t.tag(if (args == .none) return else args)) {
            .paren_args => true,
            .angle_args => false,
            else => return,
        };
        if (parens != (stability.attribute(w.c, r.res.def, "rustc_paren_sugar") != null)) try w.needs(t.token(segment), "unboxed_closures");
    }

    fn judge(w: Walk) !void {
        const t = w.c.ast(w.at.buffer);
        const token = t.token(w.at.node);
        switch (t.get(w.at.node)) {
            .attr => |x| try w.attribute(x),
            .item_macro => try w.needs(token, "decl_macro"),
            .item_trait_alias => try w.needs(token, "trait_alias"),
            .item_reuse => try w.needs(token, "fn_delegation"),
            .item_trait => |x| {
                if (x.impl_vis != .none) try w.unknown("impl restriction");
                if (x.flags.is_auto) try w.needs(token, "auto_traits");
                if (x.flags.is_const) try w.needs(token, "const_trait_impl");
            },
            .item_impl => |x| {
                if (x.name != .none) try w.unknown("named impl");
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
                if (x.flags.is_final or x.flags.names_hazard or x.effects.start != x.effects.end) try w.unknown("function qualifier");
                try w.abi(x.abi);
            },
            inline .item_type, .item_const => |x| if (x.flags.is_default) try w.specializes(token),
            .item_foreign_mod => |x| try w.abi(x.abi),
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
            .param_const => |x| try w.constParam(x.ty),
            .param_self => |x| try w.receiver(x.ty),
            .path => |x| try w.callable(x),
            .block => |x| switch (x.kind) {
                .try_ => try w.needs(token, "try_blocks"),
                .gen, .gen_move, .async_gen, .async_gen_move => try w.needs(token, "gen_blocks"),
                .plain, .unsafe_, .const_, .async_, .async_move => {},
            },
            .stmt_let => |x| if (x.is_super == .yes) try w.needs(token, "super_let"),
            .stmt_expr => |x| if (x.semi == .no) for (t.list(x.attrs)) |n| {
                if (t.tag(n) != .attr) continue;
                const path = t.list(t.as(.path, t.as(.attr, n).path).segments);
                if (!std.mem.eql(u8, w.word(t.token(path[path.len - 1])), "cfg")) return w.unknown("attribute of an expression");
            },
            .expr_attrs => try w.needs(token, "stmt_expr_attributes"),
            inline .item_macro_call, .ty_macro, .pat_macro, .stmt_macro, .expr_macro => |x| {
                const r = w.c.path(.{ .buffer = w.at.buffer, .node = x.path }) orelse return;
                if (r.res != .def) return;
                const builtin = w.c.home(r.res.def).metadata.items(.rest)[r.res.def.index].builtin orelse return;
                const name = if (builtin == .empty) w.c.home(r.res.def).row(r.res.def).name else builtin;
                if (std.mem.eql(u8, w.c.text(name), "cfg")) try w.words(x.args, &predicates);
            },
            else => {},
        }
    }
    fn specializes(w: Walk, token: tree.Token) !void {
        if (!try w.enabled(token, "min_specialization")) try w.needs(token, "specialization");
    }
};

pub fn uses(a: std.mem.Allocator, c: *const Crate, out: *std.ArrayList(Use)) !void {
    for (c.buffers.items, 0..) |*held, b| {
        const source = held.get();
        const buffer: ids.Buffer = @fromBackingInt(@as(u32, @intCast(b)));
        var dead = try std.DynamicBitSetUnmanaged.initEmpty(a, source.tree.rows.len);
        for (0..source.tree.rows.len) |i| {
            const at: defs.Place = .{ .buffer = buffer, .node = @fromBackingInt(@as(u32, @intCast(i))) };
            if (!c.active(at)) try bury(a, &source.tree, at.node, &dead);
        }
        for (0..source.tree.rows.len) |i| {
            const w: Walk = .{ .a = a, .c = c, .out = out, .at = .{ .buffer = buffer, .node = @fromBackingInt(@as(u32, @intCast(i))) } };
            if (!dead.isSet(i)) {
                try w.judge();
            } else if (source.tree.tag(w.at.node) == .attr) {
                // The predicate that removed an item is itself judged.
                const x = source.tree.as(.attr, w.at.node);
                const path = source.tree.list(source.tree.as(.path, x.path).segments);
                if (path.len == 1 and std.mem.startsWith(u8, w.word(source.tree.token(path[0])), "cfg")) try w.attribute(x);
            }
        }
    }
    for (c.rows.items(.kind), c.rows.items(.place), c.rows.items(.parent)) |kind, place, parent| {
        if (kind != .assoc_type or c.ast(place.buffer).tag(place.node) != .item_type) continue;
        const t = c.ast(place.buffer);
        const w: Walk = .{ .a = a, .c = c, .out = out, .at = place };
        const row = c.row(parent);
        if (row.kind == .trait) {
            if (t.as(.item_type, place.node).ty != .none) try w.needs(t.token(place.node), "associated_type_defaults");
        } else if (c.ast(row.place.buffer).tag(row.place.node) == .item_impl and c.ast(row.place.buffer).as(.item_impl, row.place.node).trait == .none) {
            try w.needs(t.token(place.node), "inherent_associated_types");
        }
    }
}

fn bury(a: std.mem.Allocator, t: *const tree.Tree, from: tree.Index, dead: *std.DynamicBitSetUnmanaged) !void {
    var stack: std.ArrayList(tree.Index) = .empty;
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
