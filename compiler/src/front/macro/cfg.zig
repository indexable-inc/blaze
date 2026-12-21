//! Evaluate predicates directly over lexer columns or macro expansion tokens.

const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../lexer.zig");
const TokenTag = lexer.TokenTag;
const token = @import("token.zig");
const MToken = token.MToken;
const decodeStringToken = token.decodeStringToken;

pub const CfgEnv = struct {
    target_arch: []const u8 = "aarch64",
    target_os: []const u8 = "macos",
    target_family: []const u8 = "unix",
    target_env: []const u8 = "",
    target_pointer_width: []const u8 = "64",
    target_endian: []const u8 = "little",
    target_vendor: []const u8 = "apple",
    target_abi: []const u8 = "",
    panic_strategy: []const u8 = "abort",
    is_test: bool = false,
    debug_assertions: bool = true,
    features: []const []const u8 = &.{},
    build_cfgs: []const []const u8 = &.{},
    // Alternating names and values, retained alongside features by the parser.
    out_files: []const []const u8 = &.{},
    build_env: []const []const u8 = &.{},
    package: @import("../package_env.zig").Values = &.{},

    pub fn version(self: *const CfgEnv) ?[]const u8 {
        return @import("../package_env.zig").get(self.package, "CARGO_PKG_VERSION");
    }

    fn hasBuildCfg(self: *const CfgEnv, name: []const u8, value: ?[]const u8) bool {
        for (self.build_cfgs) |cfg| {
            if (value) |val| {
                const eq = std.mem.indexOfScalar(u8, cfg, '=') orelse continue;
                if (!std.mem.eql(u8, std.mem.trim(u8, cfg[0..eq], " \t"), name)) continue;
                const quoted = std.mem.trim(u8, cfg[eq + 1 ..], " \t");
                if (quoted.len >= 2 and quoted[0] == '"' and quoted[quoted.len - 1] == '"' and
                    std.mem.eql(u8, quoted[1 .. quoted.len - 1], val)) return true;
            } else if (std.mem.eql(u8, cfg, name)) return true;
        }
        return false;
    }

    pub fn hasFeature(self: *const CfgEnv, feat: []const u8) bool {
        for (self.features) |f| {
            if (std.mem.eql(u8, f, feat)) return true;
        }
        return false;
    }
};

pub fn evalCfg(gpa: Allocator, env: *const CfgEnv, pred_src: []const u8) Allocator.Error!bool {
    var lexed = try lexer.lex(gpa, pred_src);
    defer lexed.deinit(gpa);
    const tokens = &lexed.tokens;
    return evalCfgTokens(env, pred_src, tokens.items(.tag), tokens.items(.start), tokens.items(.len), 0, tokens.len);
}

/// Evaluate a half-open range of lexer tokens without copying or re-lexing.
pub fn evalCfgTokens(
    env: *const CfgEnv,
    src: []const u8,
    tags: []const TokenTag,
    starts: []const u32,
    lens: []const u32,
    start_tok: usize,
    end_tok: usize,
) bool {
    if (start_tok >= end_tok or end_tok > @min(tags.len, starts.len, lens.len)) return false;
    var p = CfgParser{
        .env = env,
        .input = .{ .source = .{
            .src = src,
            .tags = tags[start_tok..end_tok],
            .starts = starts[start_tok..end_tok],
            .lens = lens[start_tok..end_tok],
        } },
    };
    return evaluateCfg(&p);
}

pub fn evalCfgMTokens(env: *const CfgEnv, toks: []const MToken) bool {
    var p = CfgParser.fromTokens(env, toks);
    return evaluateCfg(&p);
}

fn evaluateCfg(p: *CfgParser) bool {
    const value = p.evalExpr(0) catch return false;
    if (p.peek() == .comma) p.pos += 1;
    return p.peek() == .eof and value;
}

/// Evaluates `#[cfg_attr(pred, attr1, attr2)]` where `inner_src` is the text inside `cfg_attr(...)`.
/// Returns an allocated slice containing the active attributes (e.g. `"attr1, attr2"`) if `pred`
/// holds, or `null` otherwise.
pub fn evalCfgAttr(gpa: Allocator, env: *const CfgEnv, inner_src: []const u8) Allocator.Error!?[]u8 {
    // Find first top-level comma splitting `pred` from `attrs`.
    var depth: u32 = 0;
    var in_str = false;
    var split_pos: ?usize = null;
    var i: usize = 0;
    while (i < inner_src.len) : (i += 1) {
        const c = inner_src[i];
        if (in_str) {
            if (c == '\\') {
                i += 1;
            } else if (c == '"') {
                in_str = false;
            }
            continue;
        }
        if (c == '"') {
            in_str = true;
        } else if (c == '(' or c == '[' or c == '{') {
            depth += 1;
        } else if (c == ')' or c == ']' or c == '}') {
            if (depth > 0) depth -= 1;
        } else if (c == ',' and depth == 0) {
            split_pos = i;
            break;
        }
    }
    const comma = split_pos orelse return null;
    const pred = std.mem.trim(u8, inner_src[0..comma], " \t\r\n");
    const attrs = std.mem.trim(u8, inner_src[comma + 1 ..], " \t\r\n");
    if (try evalCfg(gpa, env, pred)) {
        return try gpa.dupe(u8, attrs);
    }
    return null;
}

pub const CfgParser = struct {
    env: *const CfgEnv,
    input: union(enum) {
        source: struct {
            src: []const u8,
            tags: []const TokenTag,
            starts: []const u32,
            lens: []const u32,
        },
        expanded: []const MToken,
    },
    pos: usize = 0,

    pub fn fromTokens(env: *const CfgEnv, toks: []const MToken) CfgParser {
        return .{ .env = env, .input = .{ .expanded = toks } };
    }

    pub fn peek(self: *const CfgParser) TokenTag {
        return switch (self.input) {
            .expanded => |ts| if (self.pos < ts.len) ts[self.pos].tag else .eof,
            .source => |s| if (self.pos < s.tags.len) s.tags[self.pos] else .eof,
        };
    }

    fn slice(self: *const CfgParser, idx: usize) []const u8 {
        return switch (self.input) {
            .expanded => |ts| ts[idx].text,
            .source => |s| s.src[s.starts[idx]..][0..s.lens[idx]],
        };
    }

    pub fn evalExpr(self: *CfgParser, depth: usize) error{InvalidCfg}!bool {
        if (depth >= 128 or self.peek() == .eof or self.peek() == .r_paren or self.peek() == .comma) {
            @branchHint(.unlikely);
            return error.InvalidCfg;
        }
        const name = self.slice(self.pos);
        self.pos += 1;

        if (self.peek() == .l_paren) {
            self.pos += 1;
            const Operator = enum { all, any, not, cfg };
            const operators = std.StaticStringMap(Operator).initComptime(.{
                .{ "all", .all },
                .{ "any", .any },
                .{ "not", .not },
                .{ "cfg", .cfg },
            });
            const op = operators.get(name);
            var acc = op == .all;

            var count: usize = 0;
            while (self.peek() != .r_paren) {
                const value = try self.evalExpr(depth + 1);
                count += 1;
                acc = if (op == .all) acc and value else acc or value;
                if (self.peek() != .comma) break;
                self.pos += 1;
            }
            if (self.peek() != .r_paren) {
                @branchHint(.unlikely);
                return error.InvalidCfg;
            }
            self.pos += 1;
            return switch (op orelse return false) {
                .all, .any => acc,
                .not, .cfg => {
                    if (op == .cfg and depth != 0) return false;
                    if (count != 1) {
                        @branchHint(.unlikely);
                        return error.InvalidCfg;
                    }
                    return if (op == .not) !acc else acc;
                },
            };
        }

        // Key-value predicate: `target_os = "macos"`.
        if (self.peek() == .eq) {
            self.pos += 1;
            const tok_tag = self.peek();
            if (tok_tag == .str_lit or tok_tag == .raw_str_lit) {
                const tok_text = self.slice(self.pos);
                self.pos += 1;
                return self.evalKeyValue(name, tok_tag, tok_text);
            }
            return error.InvalidCfg;
        }

        // Bare flag predicate: `test`, `unix`, `windows`, `debug_assertions`, `true`, `false`.
        const Flag = enum { @"test", debug_assertions, unix, windows, true, false };
        const flags = std.StaticStringMap(Flag).initComptime(.{
            .{ "test", .@"test" },
            .{ "debug_assertions", .debug_assertions },
            .{ "unix", .unix },
            .{ "windows", .windows },
            .{ "true", .true },
            .{ "false", .false },
        });
        return switch (flags.get(name) orelse return self.env.hasBuildCfg(name, null)) {
            .@"test" => self.env.is_test,
            .debug_assertions => self.env.debug_assertions,
            .unix => std.mem.eql(u8, self.env.target_family, "unix"),
            .windows => std.mem.eql(u8, self.env.target_os, "windows") or std.mem.eql(u8, self.env.target_family, "windows"),
            .true => true,
            .false => false,
        };
    }

    pub fn evalKeyValue(self: *const CfgParser, name: []const u8, tok_tag: TokenTag, tok_text: []const u8) error{InvalidCfg}!bool {
        var stack_buf: [512]u8 = undefined;
        var fba = std.heap.FixedBufferAllocator.init(&stack_buf);
        const val = decodeStringToken(fba.allocator(), .{
            .tag = tok_tag,
            .text = tok_text,
        }) catch {
            @branchHint(.unlikely);
            return error.InvalidCfg;
        };
        const Key = enum { target_arch, target_os, target_family, target_env, target_pointer_width, target_endian, target_vendor, target_abi, panic, atomic, target_feature, feature };
        const keys = std.StaticStringMap(Key).initComptime(.{
            .{ "target_arch", .target_arch },
            .{ "target_os", .target_os },
            .{ "target_family", .target_family },
            .{ "target_env", .target_env },
            .{ "target_pointer_width", .target_pointer_width },
            .{ "target_endian", .target_endian },
            .{ "target_vendor", .target_vendor },
            .{ "target_abi", .target_abi },
            .{ "panic", .panic },
            .{ "target_has_atomic", .atomic },
            .{ "target_has_atomic_load_store", .atomic },
            .{ "target_has_atomic_equal_alignment", .atomic },
            .{ "target_feature", .target_feature },
            .{ "feature", .feature },
        });
        switch (keys.get(name) orelse return self.env.hasBuildCfg(name, val)) {
            inline .target_arch, .target_os, .target_family, .target_env, .target_pointer_width, .target_endian, .target_vendor, .target_abi => |key| return std.mem.eql(u8, @field(self.env.*, @tagName(key)), val),
            .panic => return std.mem.eql(u8, self.env.panic_strategy, val),
            .feature => return self.env.hasFeature(val),
            .atomic, .target_feature => |key| {
                const arm = std.mem.eql(u8, self.env.target_arch, "aarch64");
                const x86 = std.mem.eql(u8, self.env.target_arch, "x86_64");
                if (key == .atomic) {
                    // Both supported 64-bit hosts have naturally aligned atomics through 64 bits.
                    if (!(arm or x86) or !std.mem.eql(u8, self.env.target_pointer_width, "64")) return false;
                    const Width = enum { w8, w16, w32, w64, ptr };
                    const widths = std.StaticStringMap(Width).initComptime(.{
                        .{ "8", .w8 },
                        .{ "16", .w16 },
                        .{ "32", .w32 },
                        .{ "64", .w64 },
                        .{ "ptr", .ptr },
                    });
                    return switch (widths.get(val) orelse return false) {
                        .w8, .w16, .w32, .w64, .ptr => true,
                    };
                }
                if (arm) return std.mem.eql(u8, val, "neon");
                return x86 and (std.mem.eql(u8, val, "fxsr") or std.mem.eql(u8, val, "sse") or std.mem.eql(u8, val, "sse2"));
            },
        }
    }
};
