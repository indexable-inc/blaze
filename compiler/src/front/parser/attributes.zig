const std = @import("std");
const Allocator = std.mem.Allocator;
const macro = @import("../macro/mod.zig");
const Parser = @import("cursor.zig");
const max_depth = Parser.max_depth;
const NodeIndex = @import("ast.zig").NodeIndex;
const null_node = @import("ast.zig").null_node;
const DeriveFlags = @import("ast.zig").DeriveFlags;
const Repr = @import("ast.zig").Repr;

const Scope = enum { file, nested };
const Style = enum { inner, outer };

fn parseAttribute(self: *Parser, comptime style: Style, meta: *AttrMeta) Allocator.Error!NodeIndex {
    const start = self.advance(); // #
    if (style == .inner) _ = self.advance(); // !
    const lbr = self.pos;
    if (self.peek() != .l_bracket) return self.recordError();
    const end = self.skipBalanced(.l_bracket);
    if (end > lbr + 1 and self.tags[end - 1] == .r_bracket)
        applyAttr(self, meta, lbr + 1, end - 1, 0);
    return self.addNode(if (style == .inner) .inner_attr else .outer_attr, start, lbr, end);
}

pub fn parseInnerAttr(self: *Parser, scope: Scope) Allocator.Error!NodeIndex {
    var meta: AttrMeta = .{};
    const node = try parseAttribute(self, .inner, &meta);
    if (meta.no_std) self.ast.summary.has_no_std = true;
    if (meta.no_core) self.ast.summary.has_no_core = true;
    if (scope == .file and !meta.enabled(self.cfg_env)) try self.ast.cfg_disabled_nodes.put(self.gpa, 0, {});
    return node;
}

pub const AttrMeta = struct {
    no_std: bool = false,
    no_core: bool = false,
    builtin_macro: bool = false,
    link_name: ?u32 = null,
    module_path: ?[]const u8 = null,
    is_cfg_disabled: bool = false,
    is_cfg_test: bool = false,
    is_ignore: bool = false,
    is_should_panic: bool = false,
    is_test: bool = false,
    is_default: bool = false,
    repr: Repr = .{},
    derives: DeriveFlags = .{},
    pub fn enabled(meta: AttrMeta, env: *const macro.CfgEnv) bool {
        return !meta.is_cfg_disabled and (!meta.is_cfg_test or env.is_test);
    }
};

pub fn recordAttrs(self: *Parser, meta: AttrMeta, node: NodeIndex) Allocator.Error!void {
    if (meta.link_name) |tok| try self.ast.link_names.put(self.gpa, node, tok);
    if (meta.module_path) |path| {
        if (node != null_node and self.ast.nodes.items(.tag)[node] == .item_mod)
            try self.ast.module_paths.put(self.gpa, node, path);
    }
    if (meta.is_cfg_disabled) try self.ast.cfg_disabled_nodes.put(self.gpa, node, {});
    if (meta.is_cfg_test) try self.ast.cfg_test_nodes.put(self.gpa, node, {});
    if (meta.is_test) try self.ast.test_nodes.put(self.gpa, node, {});
    if (meta.is_should_panic) try self.ast.should_panic_nodes.put(self.gpa, node, {});
    if (meta.is_ignore) try self.ast.ignore_nodes.put(self.gpa, node, {});
    if (meta.is_default) try self.ast.default_nodes.put(self.gpa, node, {});
    if (meta.repr.is_c or meta.repr.min_align > 1 or meta.repr.integer != null) try self.ast.reprs.put(self.gpa, node, meta.repr);
    if (meta.derives.any()) try self.ast.derive_flags.put(self.gpa, node, meta.derives);
}

fn applyAttr(self: *Parser, meta: *AttrMeta, start: u32, end_tok: u32, depth: u32) void {
    if (depth >= max_depth) {
        self.ast.summary.error_count += 1;
        meta.is_cfg_disabled = true;
        return;
    }
    // Walk only the attribute path, never nested predicates or arguments.
    var last = start;
    if (last < end_tok and self.tags[last] == .colon_colon) last += 1;
    while (last + 2 < end_tok and self.tags[last].isIdentLike() and self.tags[last + 1] == .colon_colon) last += 2;
    if (last + 1 == end_tok and self.tags[last] == .ident and
        std.mem.eql(u8, self.tokSlice(last), "test"))
    {
        meta.is_test = true;
    }
    if (start < end_tok and self.tags[start].isIdentLike()) {
        const attr = AttributeNames.get(self.tokSlice(start)) orelse return;
        switch (attr) {
            .rustc_builtin_macro => meta.builtin_macro = true,
            .no_std => {
                if (start + 1 == end_tok) meta.no_std = true;
            },
            .no_core => {
                if (start + 1 == end_tok) meta.no_core = true;
            },
            .should_panic => meta.is_should_panic = true,
            .ignore => meta.is_ignore = true,
            .link_name, .path => {
                if (start + 3 != end_tok or self.tags[start + 1] != .eq or
                    (self.tags[start + 2] != .str_lit and self.tags[start + 2] != .raw_str_lit)) return;
                if (attr == .link_name) meta.link_name = start + 2 else if (meta.module_path == null) {
                    meta.module_path = macro.unquoteStr(self.tokSlice(start + 2));
                }
            },
            .cfg, .cfg_attr => {
                if (start + 3 > end_tok or self.tags[start + 1] != .l_paren or self.tags[end_tok - 1] != .r_paren) return;
                const first = start + 2;
                const limit = end_tok - 1;
                if (attr == .cfg) {
                    if (first + 1 == limit and self.tags[first] == .ident and std.mem.eql(u8, self.tokSlice(first), "test")) {
                        meta.is_cfg_test = true;
                    } else if (!macro.evalCfgTokens(self.cfg_env, self.src, self.tags, self.starts, self.lens, first, limit)) {
                        meta.is_cfg_disabled = true;
                    }
                    return;
                }

                // Split only at top-level commas. Inactive payloads have no effects.
                var part = first;
                var nesting: u32 = 0;
                var i = first;
                while (i <= limit) : (i += 1) {
                    if (i == limit or (nesting == 0 and self.tags[i] == .comma)) {
                        if (part == first) {
                            if (!macro.evalCfgTokens(self.cfg_env, self.src, self.tags, self.starts, self.lens, first, i)) return;
                        } else if (part < i) {
                            applyAttr(self, meta, part, i, depth + 1);
                        }
                        part = i + 1;
                    } else switch (self.tags[i]) {
                        .l_paren, .l_bracket, .l_brace => nesting += 1,
                        .r_paren, .r_bracket, .r_brace => nesting -|= 1,
                        else => {},
                    }
                }
            },
            .default => meta.is_default = true,
            .repr => {
                var k = start + 1;
                while (k < end_tok) : (k += 1) {
                    if (self.tags[k] == .ident and std.mem.eql(u8, self.tokSlice(k), "C")) {
                        meta.repr.is_c = true;
                    } else if (k + 3 < end_tok and std.mem.eql(u8, self.tokSlice(k), "align") and
                        self.tags[k + 1] == .l_paren and self.tags[k + 3] == .r_paren)
                    {
                        const n = std.fmt.parseInt(u32, self.tokSlice(k + 2), 0) catch 0;
                        if (n == 0 or n > (1 << 29) or !std.math.isPowerOfTwo(n)) {
                            self.ast.summary.error_count += 1;
                        } else {
                            meta.repr.min_align = @max(meta.repr.min_align, n);
                        }
                        k += 3;
                    } else if (self.tags[k] == .ident) {
                        if (std.meta.stringToEnum(Repr.Integer, self.tokSlice(k))) |integer| meta.repr.integer = integer;
                    }
                }
            },
            .derive => {
                var k = start + 1;
                while (k < end_tok) : (k += 1) {
                    if (self.tags[k] == .ident and (k + 1 == end_tok or self.tags[k + 1] != .colon_colon)) {
                        if (DeriveNames.get(self.tokSlice(k))) |trait| switch (trait) {
                            .Clone => meta.derives.clone = true,
                            .Copy => meta.derives.copy = true,
                            .PartialEq => meta.derives.partial_eq = true,
                            .Eq => meta.derives.eq = true,
                            .Debug => meta.derives.debug = true,
                            .Default => meta.derives.default = true,
                            .Hash => meta.derives.hash = true,
                        } else {
                            // Patches reparse their output. Any non-native derive
                            // left on an active item still needs expansion.
                            const registry = @import("../../lang/patches/registry.zig");
                            const owner = registry.crateForDerive(self.tokSlice(k));
                            if (owner == null or !std.mem.eql(u8, owner.?, "std")) meta.derives.unexpanded = true;
                        }
                    }
                }
            },
        }
    }
}

pub fn parseOuterAttrs(self: *Parser) Allocator.Error!AttrMeta {
    var meta: AttrMeta = .{};
    while (self.peek() == .pound and self.peekAt(1) == .l_bracket) {
        _ = try parseAttribute(self, .outer, &meta);
    }
    return meta;
}

const Attribute = enum { rustc_builtin_macro, no_std, no_core, should_panic, ignore, link_name, path, cfg, cfg_attr, default, repr, derive };
const AttributeNames = std.StaticStringMap(Attribute).initComptime(.{
    .{ "rustc_builtin_macro", .rustc_builtin_macro },
    .{ "no_std", .no_std },
    .{ "no_core", .no_core },
    .{ "should_panic", .should_panic },
    .{ "ignore", .ignore },
    .{ "link_name", .link_name },
    .{ "path", .path },
    .{ "cfg", .cfg },
    .{ "cfg_attr", .cfg_attr },
    .{ "default", .default },
    .{ "repr", .repr },
    .{ "derive", .derive },
});

const Derive = enum { Clone, Copy, PartialEq, Eq, Debug, Default, Hash };
const DeriveNames = std.StaticStringMap(Derive).initComptime(.{
    .{ "Clone", .Clone },
    .{ "Copy", .Copy },
    .{ "PartialEq", .PartialEq },
    .{ "Eq", .Eq },
    .{ "Debug", .Debug },
    .{ "Default", .Default },
    .{ "Hash", .Hash },
});
