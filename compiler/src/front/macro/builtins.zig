const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../lexer.zig");
const MacroEngine = @import("mod.zig").MacroEngine;
const ExpandOptions = @import("mod.zig").ExpandOptions;
const ExpandError = @import("mod.zig").ExpandError;
const virtual_out_dir = @import("mod.zig").virtual_out_dir;
const MToken = @import("token.zig").MToken;
const findMatchingDelim = @import("token.zig").findMatchingDelim;
const decodeStringToken = @import("token.zig").decodeStringToken;
const lexToMTokens = @import("token.zig").lexToMTokens;
const toMTokens = @import("token.zig").toMTokens;
const renderTokens = @import("token.zig").renderTokens;
const CfgParser = @import("cfg.zig").CfgParser;
const CfgEnv = @import("cfg.zig").CfgEnv;
const evalCfgMTokens = @import("cfg.zig").evalCfgMTokens;
const captureFragment = @import("match.zig").captureFragment;
pub const Builtin = enum { other, x86_feature, aarch64_feature, arm_feature, cfg_select, line, column, file, module_path, compile_error, stringify, concat, include, include_str, include_bytes, cfg, env, option_env, thread_local };
pub const builtins = std.StaticStringMap(Builtin).initComptime(.{
    .{ "is_x86_feature_detected", .x86_feature },
    .{ "is_arm_feature_detected", .arm_feature },
    .{ "is_aarch64_feature_detected", .aarch64_feature },
    .{ "cfg_select", .cfg_select },
    .{ "line", .line },
    .{ "column", .column },
    .{ "file", .file },
    .{ "module_path", .module_path },
    .{ "compile_error", .compile_error },
    .{ "stringify", .stringify },
    .{ "concat", .concat },
    .{ "include", .include },
    .{ "include_str", .include_str },
    .{ "include_bytes", .include_bytes },
    .{ "cfg", .cfg },
    .{ "env", .env },
    .{ "option_env", .option_env },
    .{ "thread_local", .thread_local },
});
pub fn isQualifiedBuiltin(name: []const u8) bool {
    return switch (builtins.get(name) orelse .other) {
        .other, .thread_local => false,
        .x86_feature, .aarch64_feature, .arm_feature, .cfg_select, .line, .column, .file, .module_path, .compile_error, .stringify, .concat, .include, .include_str, .include_bytes, .cfg, .env, .option_env => true,
    };
}

pub fn expand(
    self: *MacroEngine,
    builtin: Builtin,
    site: MToken,
    args: []const MToken,
    cfg_env: *const CfgEnv,
    opts: ExpandOptions,
    depth: u32,
) ExpandError![]const MToken {
    const a = self.budget.output;

    // Built-in macros.
    switch (builtin) {
        .other => unreachable,
        .thread_local, .include, .cfg_select, .option_env, .compile_error => {},
        .cfg, .env, .line, .column, .file, .module_path, .stringify, .concat, .include_str, .include_bytes, .x86_feature, .aarch64_feature, .arm_feature => try self.budget.produce(1),
    }
    switch (builtin) {
        .other => unreachable,
        .compile_error => {
            @branchHint(.unlikely);
            return error.CompileError;
        },
        .line, .column, .file, .module_path => {
            if (args.len != 0) {
                @branchHint(.unlikely);
                return error.NoMatchingRule;
            }
            const numeric = builtin == .line or builtin == .column;
            const text = if (numeric)
                try std.fmt.allocPrint(self.budget.text, "{d}", .{site.location})
            else
                try quoteLiteral(self.budget.text, .string, if (builtin == .file) opts.file_path else opts.module_path);
            return a.dupe(MToken, &.{.{ .tag = if (numeric) .int_lit else .str_lit, .text = text, .edition = site.edition, .hygiene = self.nextHygiene() }});
        },
        .stringify => {
            const raw = try renderTokens(a, args);
            const quoted = try quoteLiteral(self.budget.text, .string, raw);
            return try a.dupe(MToken, &.{.{ .tag = .str_lit, .text = quoted, .edition = site.edition, .hygiene = self.nextHygiene() }});
        },
        .concat => {
            return expandConcat(self, site, args, cfg_env, opts, depth);
        },
        .cfg_select => {
            var parser = CfgParser.fromTokens(cfg_env, args);
            var selected: ?[]const MToken = null;
            while (parser.pos < args.len) {
                const wildcard = std.mem.eql(u8, args[parser.pos].text, "_");
                const active = parser.evalExpr(0) catch return error.CompileError;
                if (parser.peek() != .fat_arrow) return error.CompileError;
                parser.pos += 1;
                const start = parser.pos;
                const braced = parser.peek() == .l_brace;
                const end = captureFragment(args, start, if (braced) .block else .expr, null) orelse return error.CompileError;
                if (selected == null and (active or wildcard))
                    selected = if (braced) args[start + 1 .. end - 1] else args[start..end];
                parser.pos = end;
                if (parser.peek() == .comma) parser.pos += 1 else if (!braced and parser.peek() != .eof) return error.CompileError;
                if (wildcard and parser.peek() != .eof) return error.CompileError;
            }
            const branch = selected orelse return error.CompileError;
            try self.budget.produce(branch.len);
            return self.expandStream(branch, cfg_env, opts, depth + 1);
        },
        .cfg, .x86_feature, .aarch64_feature, .arm_feature => {
            const ok = if (builtin == .cfg) evalCfgMTokens(cfg_env, args) else blk: {
                // Cross compilation can only assume features guaranteed by the target.
                const arch = cfg_env.target_arch;
                const compatible = switch (builtin) {
                    .x86_feature => std.mem.eql(u8, arch, "x86_64") or std.mem.eql(u8, arch, "x86"),
                    .arm_feature => std.mem.eql(u8, arch, "arm"),
                    .aarch64_feature => std.mem.eql(u8, arch, "aarch64"),
                    .other, .cfg_select, .line, .column, .file, .module_path, .compile_error, .stringify, .concat, .include, .include_str, .include_bytes, .cfg, .env, .option_env, .thread_local => unreachable,
                };
                if (!compatible or
                    !(args.len == 1 or (args.len == 2 and args[1].tag == .comma)) or
                    (args[0].tag != .str_lit and args[0].tag != .raw_str_lit)) return error.NoMatchingRule;
                if (builtin == .aarch64_feature) {
                    const feature = try decodeStringToken(a, args[0]);
                    if (std.mem.eql(u8, feature, "asimd") or std.mem.eql(u8, feature, "fp")) break :blk true;
                }
                const parser = CfgParser.fromTokens(cfg_env, args);
                break :blk parser.evalKeyValue("target_feature", args[0].tag, args[0].text) catch return error.InvalidLiteral;
            };
            return try a.dupe(MToken, &.{.{
                .tag = if (ok) .kw_true else .kw_false,
                .text = if (ok) "true" else "false",
                .edition = site.edition,
                .hygiene = self.nextHygiene(),
            }});
        },
        .env, .option_env => {
            const key = try extractFirstStringArg(a, args);
            const value: ?[]const u8 = if ((opts.out_dir != null or cfg_env.out_files.len != 0) and std.mem.eql(u8, key, "OUT_DIR")) virtual_out_dir else lookupPair(cfg_env.build_env, key) orelse for (opts.env_vars) |ev| {
                if (std.mem.eql(u8, ev.key, key)) break ev.value;
            } else if (std.mem.eql(u8, key, "CARGO_PKG_VERSION")) cfg_env.package_version else null;
            if (builtin == .env) {
                const quoted = try quoteLiteral(self.budget.text, .string, value orelse return error.UnknownMacro);
                return try a.dupe(MToken, &.{.{ .tag = .str_lit, .text = quoted, .edition = site.edition, .hygiene = self.nextHygiene() }});
            }
            try self.budget.produce(if (value == null) 1 else 4);
            const present = value orelse return lexToMTokens(a, "None", .{ .edition = site.edition, .hygiene = self.nextHygiene() });
            const quoted = try quoteLiteral(self.budget.text, .string, present);
            const s = try std.fmt.allocPrint(self.budget.text, "Some({s})", .{quoted});
            return lexToMTokens(a, s, .{ .edition = site.edition, .hygiene = self.nextHygiene() });
        },
        .include => {
            const expanded = try self.expandStream(args, cfg_env, opts, depth + 1);
            if (expanded.len >= 2 and expanded[1].tag == .bang) return error.UnknownMacro;
            const path = try extractFirstStringArg(a, expanded);
            const prefix = virtual_out_dir ++ "/";
            const base = opts.base_dir orelse "";
            const relative = if (std.mem.startsWith(u8, path, prefix))
                path[prefix.len..]
            else if (std.mem.eql(u8, base, virtual_out_dir))
                path
            else if (std.mem.startsWith(u8, base, prefix))
                try std.fmt.allocPrint(self.budget.text, "{s}/{s}", .{ base[prefix.len..], path })
            else
                null;
            const content: []const u8 = if (relative) |key| blk: {
                if (opts.out_dir) |files| break :blk files.get(key) orelse return error.MissingVirtualFile;
                break :blk lookupPair(cfg_env.out_files, key) orelse return error.MissingVirtualFile;
            } else for (opts.virtual_files) |vf| {
                if (std.mem.eql(u8, vf.path, path)) break vf.content;
            } else readIncludedFile(self.budget.text, opts, path) orelse return error.MissingVirtualFile;
            var nested = opts;
            nested.file_path = path;
            if (relative) |key| {
                nested.base_dir = if (std.mem.lastIndexOfScalar(u8, key, '/')) |slash|
                    try std.fmt.allocPrint(self.budget.text, "{s}/{s}", .{ virtual_out_dir, key[0..slash] })
                else
                    virtual_out_dir;
            } else if (std.fs.path.dirname(path)) |dir| {
                nested.base_dir = if (std.fs.path.isAbsolute(dir) or opts.base_dir == null)
                    dir
                else
                    try std.fs.path.join(a, &.{ opts.base_dir.?, dir });
            }
            var lexed = try lexer.lex(a, content);
            defer lexed.deinit(a);
            try self.budget.produce(lexed.tokens.len -| 1);
            const included = try toMTokens(a, content, &lexed.tokens, .{ .edition = opts.edition });
            const runs = try @import("source.zig").expandItems(self, included, cfg_env, nested, depth + 1) orelse return included;
            return try std.mem.concat(a, MToken, runs);
        },

        .include_str, .include_bytes => {
            const path = try extractFirstStringArg(a, args);
            const content = for (opts.virtual_files) |vf| {
                if (std.mem.eql(u8, vf.path, path)) break vf.content;
            } else readIncludedFile(a, opts, path) orelse return error.MissingVirtualFile;
            const bytes = builtin == .include_bytes;
            const quoted = try quoteLiteral(self.budget.text, if (bytes) .bytes else .string, content);
            return a.dupe(MToken, &.{.{ .tag = if (bytes) .byte_str_lit else .str_lit, .text = quoted, .edition = site.edition, .hygiene = self.nextHygiene() }});
        },
        // Keep the lazy payload layout but mark its per-thread constructor.
        .thread_local => {
            const wrapper = try lexToMTokens(a, "std::sync::LazyLock<", .{ .edition = site.edition });
            const ctor = try lexToMTokens(a, "> = std::thread::LocalKey::new(|| {", .{ .edition = site.edition });
            const end = try lexToMTokens(a, "});", .{ .edition = site.edition });
            var items: std.ArrayListUnmanaged(MToken) = .empty;
            var i: usize = 0;
            while (i < args.len) {
                const start = i;
                while (i + 1 < args.len and args[i].tag == .pound and args[i + 1].tag == .l_bracket)
                    i = (findMatchingDelim(args, i + 1) orelse return error.NoMatchingRule) + 1;
                i = captureFragment(args, i, .vis, null) orelse return error.NoMatchingRule;
                if (i + 3 >= args.len or args[i].tag != .kw_static or !args[i + 1].tag.isIdentLike() or args[i + 2].tag != .colon)
                    return error.NoMatchingRule;
                i += 3;
                const eq = captureFragment(args, i, .ty, .{ .tag = .eq, .text = "=" }) orelse return error.NoMatchingRule;
                if (eq >= args.len or args[eq].tag != .eq) return error.NoMatchingRule;
                const semi = captureFragment(args, eq + 1, .expr, .{ .tag = .semi, .text = ";" }) orelse return error.NoMatchingRule;
                if (semi > args.len or args[eq + 1].tag == .semi) return error.NoMatchingRule;
                try self.budget.produce(semi - start - 1 + wrapper.len + ctor.len + end.len);
                try items.appendSlice(a, args[start..i]);
                try items.appendSlice(a, wrapper);
                try items.appendSlice(a, args[i..eq]);
                try items.appendSlice(a, ctor);
                try items.appendSlice(a, args[eq + 1 .. semi]);
                try items.appendSlice(a, end);
                i = semi + 1;
            }
            return items.items;
        },
    }
}
/// Borrow each branch once. Null delegates other forms (e.g. @__items)
/// to the declared rules, while an empty slice is a successful expansion.
pub fn expandCfgIf(self: *MacroEngine, args: []const MToken, cfg_env: *const CfgEnv, opts: ExpandOptions, depth: u32) ExpandError!?[]const MToken {
    var rest = args;
    while (true) {
        if (rest.len < 9 or rest[0].tag != .kw_if or rest[1].tag != .pound or
            rest[2].tag != .l_bracket or !std.mem.eql(u8, rest[3].text, "cfg") or
            rest[4].tag != .l_paren) return null;
        const pred_end = findMatchingDelim(rest, 4) orelse return error.NoMatchingRule;
        const open = pred_end + 2;
        if (open >= rest.len or rest[pred_end + 1].tag != .r_bracket or rest[open].tag != .l_brace) return null;
        const close = findMatchingDelim(rest, open) orelse return error.NoMatchingRule;
        if (rest[close].tag != .r_brace) return null;
        const tail = rest[close + 1 ..];
        if (tail.len != 0 and (tail.len < 2 or tail[0].tag != .kw_else or
            (tail[1].tag != .kw_if and tail[1].tag != .l_brace))) return null;

        if (evalCfgMTokens(cfg_env, rest[5..pred_end])) {
            try self.budget.produce(rest[open + 1 .. close].len);
            return try self.expandStream(rest[open + 1 .. close], cfg_env, opts, depth + 1);
        }
        if (tail.len == 0) return &.{};
        rest = tail[1..];
        if (rest[0].tag == .l_brace) {
            const end = findMatchingDelim(rest, 0) orelse return error.NoMatchingRule;
            if (end + 1 != rest.len or rest[end].tag != .r_brace) return null;
            try self.budget.produce(rest[1..end].len);
            return try self.expandStream(rest[1..end], cfg_env, opts, depth + 1);
        }
    }
}

fn expandConcat(
    self: *MacroEngine,
    site: MToken,
    args: []const MToken,
    cfg_env: *const CfgEnv,
    opts: ExpandOptions,
    depth: u32,
) ExpandError![]const MToken {
    const a = self.budget.output;
    const expanded = try self.expandStream(args, cfg_env, opts, depth + 1);
    var buf: std.ArrayListUnmanaged(u8) = .empty;
    var pos: usize = 0;
    while (pos < expanded.len) : (pos += 1) {
        // Interpolated expressions retain their precedence groups until
        // expansion. Only the enclosed literal contributes bytes.
        var tok = expanded[pos];
        if (tok.tag == .l_paren) {
            const close = findMatchingDelim(expanded, pos) orelse return error.NoMatchingRule;
            var arg = expanded[pos + 1 .. close];
            while (arg.len >= 2 and arg[0].tag == .l_paren and arg[arg.len - 1].tag == .r_paren)
                arg = arg[1 .. arg.len - 1];
            if (arg.len != 1) return error.InvalidLiteral;
            tok = arg[0];
            pos = close;
        }
        // A pending macro (for example env!("OUT_DIR")) is not literal path text.
        if (tok.tag == .bang) return error.UnknownMacro;
        if (tok.tag == .comma) continue;
        if (tok.tag == .str_lit or tok.tag == .raw_str_lit) {
            try buf.appendSlice(a, try decodeStringToken(a, tok));
        } else {
            try buf.appendSlice(a, tok.text);
        }
    }
    const quoted = try quoteLiteral(self.budget.text, .string, buf.items);
    return try a.dupe(MToken, &.{.{ .tag = .str_lit, .text = quoted, .edition = site.edition, .hygiene = self.nextHygiene() }});
}

fn lookupPair(pairs: []const []const u8, name: []const u8) ?[]const u8 {
    var i: usize = 0;
    while (i + 1 < pairs.len) : (i += 2) {
        if (std.mem.eql(u8, pairs[i], name)) return pairs[i + 1];
    }
    return null;
}

fn quoteLiteral(a: Allocator, kind: enum { string, bytes }, raw: []const u8) Allocator.Error![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(a);
    try out.ensureTotalCapacity(a, raw.len + 3);
    if (kind == .bytes) try out.append(a, 'b');
    try out.append(a, '"');
    const hex = "0123456789abcdef";
    for (raw) |c| {
        switch (c) {
            '"' => try out.appendSlice(a, "\\\""),
            '\\' => try out.appendSlice(a, "\\\\"),
            '\n' => try out.appendSlice(a, "\\n"),
            '\r' => try out.appendSlice(a, "\\r"),
            '\t' => try out.appendSlice(a, "\\t"),
            else => if (c < 0x20 or c == 0x7f or (kind == .bytes and c > 0x7f)) {
                try out.appendSlice(a, "\\x");
                try out.append(a, hex[c >> 4]);
                try out.append(a, hex[c & 0xf]);
            } else {
                try out.append(a, c);
            },
        }
    }
    try out.append(a, '"');
    return try out.toOwnedSlice(a);
}

pub fn readIncludedFile(a: Allocator, opts: ExpandOptions, rel_path: []const u8) ?[]u8 {
    const io = opts.io orelse return null;
    const base_dir = opts.base_dir orelse ".";
    const full = if (std.fs.path.isAbsolute(rel_path))
        a.dupe(u8, rel_path) catch return null
    else
        std.fs.path.join(a, &.{ base_dir, rel_path }) catch return null;
    // Absolute paths already ignore the directory handle in openat.
    return std.Io.Dir.cwd().readFileAlloc(io, full, a, .limited(8 * 1024 * 1024)) catch null;
}

fn extractFirstStringArg(a: Allocator, args: []const MToken) ExpandError![]const u8 {
    for (args) |tok| {
        if (tok.tag == .str_lit or tok.tag == .raw_str_lit) {
            return try decodeStringToken(a, tok);
        }
    }
    return "";
}

pub fn isKnownPureBuiltin(name: []const u8) bool {
    if (builtins.get(name)) |kind| return switch (kind) {
        .include, .thread_local, .cfg_select, .other => false,
        .x86_feature, .aarch64_feature, .arm_feature, .line, .column, .file, .module_path, .compile_error, .stringify, .concat, .include_str, .include_bytes, .cfg, .env, .option_env => true,
    };
    return takesExpressions(name);
}

/// These standard macros stay in the source, but their arguments are Rust
/// expressions, so an inner invocation can still be expanded.
pub fn takesExpressions(name: []const u8) bool {
    const names = std.StaticStringMap(void).initComptime(.{
        .{"format_args"},
        .{"assert"},
        .{"assert_eq"},
        .{"assert_ne"},
        .{"debug_assert"},
        .{"panic"},
        .{"unreachable"},
        .{"todo"},
        .{"unimplemented"},
        .{"vec"},
        .{"format"},
        .{"println"},
        .{"eprintln"},
        .{"write"},
        .{"writeln"},
    });
    return names.has(name);
}
