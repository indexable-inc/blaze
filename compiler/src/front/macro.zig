//! Hygienic `macro_rules!` Expander, `#[cfg]` / `#[cfg_attr]` Evaluator, and
//! Transitive `TextualEffect` Classifier.
//!
//! Fixes `libc`'s classic `s! -> s2!` / `cfg_if!` serialization bug by construction:
//! instead of marking every macro that calls another macro as scope-mutating,
//! `classifyTextualEffects` builds the macro call graph and computes the exact
//! fixed-point transitive closure over `{parallel_batchable, serial_scope_mutating}`.

const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("lexer.zig");
const TokenTag = lexer.TokenTag;

// ============================================================================
// #[cfg(...)] & #[cfg_attr(...)] Evaluator
// ============================================================================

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
    package_version: ?[]const u8 = null,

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
        .src = src,
        .tags = tags[start_tok..end_tok],
        .starts = starts[start_tok..end_tok],
        .lens = lens[start_tok..end_tok],
        .pos = 0,
    };
    return evaluateCfg(&p);
}

fn evalCfgMTokens(env: *const CfgEnv, toks: []const MToken) bool {
    var p = CfgParser{ .env = env, .mtokens = toks, .pos = 0 };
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

const CfgParser = struct {
    env: *const CfgEnv,
    src: []const u8 = &.{},
    tags: []const TokenTag = &.{},
    starts: []const u32 = &.{},
    lens: []const u32 = &.{},
    mtokens: ?[]const MToken = null,
    pos: usize,

    fn peek(self: *const CfgParser) TokenTag {
        if (self.mtokens) |ts| return if (self.pos < ts.len) ts[self.pos].tag else .eof;
        return if (self.pos < self.tags.len) self.tags[self.pos] else .eof;
    }

    fn slice(self: *const CfgParser, idx: usize) []const u8 {
        if (self.mtokens) |ts| return ts[idx].text;
        const s = self.starts[idx];
        return self.src[s .. s + self.lens[idx]];
    }

    fn evalExpr(self: *CfgParser, depth: usize) error{InvalidCfg}!bool {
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

    fn evalKeyValue(self: *const CfgParser, name: []const u8, tok_tag: TokenTag, tok_text: []const u8) error{InvalidCfg}!bool {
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
            .target_arch => return std.mem.eql(u8, self.env.target_arch, val),
            .target_os => return std.mem.eql(u8, self.env.target_os, val),
            .target_family => return std.mem.eql(u8, self.env.target_family, val),
            .target_env => return std.mem.eql(u8, self.env.target_env, val),
            .target_pointer_width => return std.mem.eql(u8, self.env.target_pointer_width, val),
            .target_endian => return std.mem.eql(u8, self.env.target_endian, val),
            .target_vendor => return std.mem.eql(u8, self.env.target_vendor, val),
            .target_abi => return std.mem.eql(u8, self.env.target_abi, val),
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

/// Strips outer string-literal delimiters without processing escape sequences.
/// Retained for raw/unescaped slice callers (e.g. parser `#[path]`); macro
/// expansion must use `decodeStringToken` so `.str_lit` escapes are decoded.
pub fn unquoteStr(s: []const u8) []const u8 {
    if (s.len >= 2 and s[0] == '"' and s[s.len - 1] == '"') return s[1 .. s.len - 1];
    if (s.len >= 3 and s[0] == 'r') {
        var i: usize = 1;
        while (i < s.len and s[i] == '#') : (i += 1) {}
        if (i < s.len and s[i] == '"') {
            const hashes = i - 1;
            const end = s.len - hashes - 1;
            if (end >= i + 1) return s[i + 1 .. end];
        }
    }
    return s;
}

/// Decodes a `.str_lit` or `.raw_str_lit` token into its logical UTF-8 bytes
/// via `lexer.unescapeStringLit`, preventing escape-sequence corruption when
/// macro outputs are re-quoted as Rust string literals.
fn decodeStringToken(a: Allocator, tok: MToken) error{ OutOfMemory, InvalidLiteral }![]u8 {
    std.debug.assert(tok.tag == .str_lit or tok.tag == .raw_str_lit);
    return lexer.unescapeStringLit(a, tok.text, tok.tag);
}

// ============================================================================
// Hygienic Token Model & Transitive TextualEffect Classifier
// ============================================================================

pub const HygieneId = u32;

pub const MToken = struct {
    tag: TokenTag,
    text: []const u8,
    hygiene: HygieneId = 0,
    location: u32 = 1,
};

pub const TextualEffect = enum(u8) {
    /// Expansion only produces ordinary syntax; safe to expand all calls in parallel.
    parallel_batchable = 0,
    /// Directly or transitively defines `macro_rules!`, emits `#[macro_export]`,
    /// calls `include!`, or invokes an unresolved external macro. Must serialize.
    serial_scope_mutating = 1,
};

pub const MacroRule = struct {
    pattern: []const MToken,
    template: []const MToken,
};

pub const MacroDef = struct {
    name: []const u8,
    rules: []const MacroRule,
    direct_effect: TextualEffect,
    callees: []const []const u8,
    has_unknown_callee: bool = false,
};

pub const EnvVar = struct {
    key: []const u8,
    value: []const u8,
};

pub const VirtualFile = struct {
    path: []const u8,
    content: []const u8,
};

pub const ExpandError = error{
    OutOfMemory,
    MaxExpansionDepth,
    UnknownMacro,
    NoMatchingRule,
    CompileError,
    MissingVirtualFile,
    InvalidLiteral,
};

pub const MacroImport = struct {
    alias: []const u8,
    package_name: []const u8,
    engine: *const MacroEngine,

    pub fn preserveCall(package_name: []const u8, name: []const u8) bool {
        // Match the defining package even when Cargo renamed the dependency.
        if (std.mem.eql(u8, package_name, "anyhow")) return isAnyhowMacro(name);
        if (std.mem.eql(u8, package_name, "log")) {
            // Keep the disabled logging path until Record and format_args are supported.
            const Kind = enum { trace, debug, info, warn, @"error", log };
            const names = std.StaticStringMap(Kind).initComptime(.{
                .{ "trace", .trace },
                .{ "debug", .debug },
                .{ "info", .info },
                .{ "warn", .warn },
                .{ "error", .@"error" },
                .{ "log", .log },
            });
            return switch (names.get(name) orelse return false) {
                .trace, .debug, .info, .warn, .@"error", .log => true,
            };
        }
        return false;
    }
};

pub fn isAnyhowMacro(name: []const u8) bool {
    const Kind = enum { anyhow, bail, ensure, format_err };
    const names = std.StaticStringMap(Kind).initComptime(.{
        .{ "anyhow", .anyhow },
        .{ "bail", .bail },
        .{ "ensure", .ensure },
        .{ "format_err", .format_err },
    });
    return switch (names.get(name) orelse return false) {
        .anyhow, .bail, .ensure, .format_err => true,
    };
}

pub const virtual_out_dir = "/__blaze_ram_out__";

fn lookupPair(pairs: []const []const u8, name: []const u8) ?[]const u8 {
    var i: usize = 0;
    while (i + 1 < pairs.len) : (i += 2) {
        if (std.mem.eql(u8, pairs[i], name)) return pairs[i + 1];
    }
    return null;
}

pub const ExpandOptions = struct {
    out_dir: ?*const std.StringHashMapUnmanaged([]u8) = null,
    file_path: []const u8 = "",
    module_path: []const u8 = "",
    inherited: []const MacroDef = &.{},
    imports: []const MacroImport = &.{},
    env_vars: []const EnvVar = &.{},
    virtual_files: []const VirtualFile = &.{},
    io: ?std.Io = null,
    base_dir: ?[]const u8 = null,
    max_depth: u32 = 128,
};

pub const MacroEngine = struct {
    pub const Expansion = enum { none, local, include };
    pub fn expansion(data: []const u8) Expansion {
        var result: Expansion = .none;
        var pos: usize = 0;
        while (std.mem.indexOfScalarPos(u8, data, pos, '!')) |bang| {
            const prefix = std.mem.trimEnd(u8, data[0..bang], " \t\r\n");
            var start_name = prefix.len;
            while (start_name > 0 and (std.ascii.isAlphanumeric(prefix[start_name - 1]) or prefix[start_name - 1] == '_')) start_name -= 1;
            if (std.mem.endsWith(u8, std.mem.trimEnd(u8, prefix[0..start_name], " \t\r\n"), "::")) result = .local;
            const name = prefix[start_name..];
            if (std.mem.eql(u8, name, "macro_rules")) result = .local;
            if (builtins.get(name)) |builtin| {
                if ((builtin == .include or builtin == .include_str or builtin == .include_bytes) and
                    (start_name == 0 or prefix[start_name - 1] < 128)) return .include;
                result = .local;
            }
            pos = bang + 1;
        }
        if (result == .none and pos != 0 and std.mem.indexOf(u8, data, "macro") != null) return .local;
        return result;
    }
    arena: std.heap.ArenaAllocator,
    defs: std.ArrayListUnmanaged(MacroDef) = .empty,
    latest: std.StringHashMapUnmanaged(usize) = .empty,
    shadows: std.ArrayListUnmanaged(struct { name: []const u8, previous: ?usize }) = .empty,
    effects: std.ArrayListUnmanaged(TextualEffect) = .empty,
    next_hygiene: HygieneId = 1,

    pub fn init(gpa: Allocator) MacroEngine {
        return .{ .arena = std.heap.ArenaAllocator.init(gpa) };
    }

    pub fn deinit(self: *MacroEngine) void {
        self.arena.deinit();
        self.* = undefined;
    }

    fn alloc(self: *MacroEngine) Allocator {
        return self.arena.allocator();
    }

    fn pushDef(self: *MacroEngine, def: MacroDef) Allocator.Error!void {
        // Workspace scopes can truncate defs directly. Unwind before reusing slots.
        if (self.shadows.items.len > self.defs.items.len) self.shrinkDefs(self.defs.items.len);
        const a = self.alloc();
        try self.defs.ensureUnusedCapacity(a, 1);
        try self.shadows.ensureUnusedCapacity(a, 1);
        const entry = try self.latest.getOrPut(a, def.name);
        self.shadows.appendAssumeCapacity(.{
            .name = def.name,
            .previous = if (entry.found_existing) entry.value_ptr.* else null,
        });
        entry.value_ptr.* = self.defs.items.len;
        self.defs.appendAssumeCapacity(def);
    }

    fn shrinkDefs(self: *MacroEngine, mark: usize) void {
        while (self.shadows.items.len > mark) {
            const shadow = self.shadows.pop().?;
            if (shadow.previous) |prev| {
                self.latest.getPtr(shadow.name).?.* = prev;
            } else {
                _ = self.latest.remove(shadow.name);
            }
        }
        self.defs.shrinkRetainingCapacity(mark);
    }

    pub fn findDefIndex(self: *const MacroEngine, name: []const u8) ?usize {
        var idx = self.latest.get(name) orelse return null;
        // Const readers may see a truncated scope before the next push.
        while (idx >= self.defs.items.len) idx = self.shadows.items[idx].previous orelse return null;
        return idx;
    }

    pub fn effectOf(self: *const MacroEngine, name: []const u8) ?TextualEffect {
        const idx = self.findDefIndex(name) orelse return null;
        if (idx < self.effects.items.len) return self.effects.items[idx];
        return self.defs.items[idx].direct_effect;
    }

    /// Call-site textual effect: combines the macro definition's transitive effect with
    /// an inspection of the invocation arguments (so forwarding a `macro_rules!` definition
    /// inside an argument like `cfg_if! { ... macro_rules! foo! ... }` is also serialized!).
    pub fn effectOfInvocation(self: *const MacroEngine, gpa: Allocator, name: []const u8, args_src: []const u8) Allocator.Error!TextualEffect {
        const def_eff = self.effectOf(name) orelse return .serial_scope_mutating;
        if (def_eff == .serial_scope_mutating) return .serial_scope_mutating;

        var lexed = try lexer.lex(gpa, args_src);
        defer lexed.deinit(gpa);
        const tags = lexed.tokens.items(.tag);
        const starts = lexed.tokens.items(.start);
        const lens = lexed.tokens.items(.len);
        var i: usize = 0;
        while (i + 1 < tags.len) : (i += 1) {
            if (tags[i] == .kw_macro_rules and tags[i + 1] == .bang) return .serial_scope_mutating;
            if (tags[i] == .pound and i + 2 < tags.len and tags[i + 1] == .l_bracket) {
                const s = starts[i + 2];
                if (std.mem.eql(u8, args_src[s .. s + lens[i + 2]], "macro_export")) {
                    return .serial_scope_mutating;
                }
            }
            if (tags[i].isIdentLike() and tags[i + 1] == .bang) {
                const s = starts[i];
                const callee = args_src[s .. s + lens[i]];
                if (std.mem.eql(u8, callee, "include")) return .serial_scope_mutating;
                if (self.effectOf(callee)) |ceff| {
                    if (ceff == .serial_scope_mutating) return .serial_scope_mutating;
                } else if (!isKnownPureBuiltin(callee)) {
                    return .serial_scope_mutating;
                }
            }
        }
        return .parallel_batchable;
    }

    /// Scans `src` for `macro_rules!` definitions, registers their rules, and updates
    /// the transitive `TextualEffect` classification across the whole macro call graph.
    pub fn registerFromSource(self: *MacroEngine, src: []const u8) Allocator.Error!u32 {
        const a = self.alloc();
        const owned_src = try a.dupe(u8, src);
        const toks = try lexToMTokens(a, owned_src, 0);

        var registered: u32 = 0;
        var i: usize = 0;
        while (i < toks.len) {
            if (toks[i].tag == .kw_macro_rules and i + 3 < toks.len and toks[i + 1].tag == .bang and toks[i + 2].tag.isIdentLike()) {
                const name = toks[i + 2].text;
                const body_open = i + 3;
                if (isOpenDelim(toks[body_open].tag)) {
                    const body_close = findMatchingDelim(toks, body_open) orelse break;
                    if (body_close > body_open) {
                        const body_toks = toks[body_open + 1 .. body_close];
                        if (!builtinDeclaration(toks, i)) {
                            try self.registerMacroBody(name, body_toks);
                            registered += 1;
                        }
                        i = body_close + 1;
                        continue;
                    }
                }
            }
            i += 1;
        }

        try self.classifyTextualEffects();
        return registered;
    }

    // The workspace has already parsed and cfg-filtered this declaration.
    // Borrow its stable source bytes and avoid reclassifying the whole call graph.
    pub fn registerDeclaration(self: *MacroEngine, src: []const u8, tokens: *const lexer.TokenList, kw: u32, end: u32) ExpandError!void {
        if (end >= tokens.len or kw + 3 >= end) return error.NoMatchingRule;
        const tags = tokens.items(.tag);
        var limit = end;
        if (tags[limit - 1] == .semi) limit -= 1;
        const legacy = tags[kw] == .kw_macro_rules;
        const name = kw + @as(u32, if (legacy) 2 else 1);
        if (limit <= name + 2 or !isOpenDelim(tags[name + 1])) return error.NoMatchingRule;
        if (!legacy and tags[name + 1] == .l_paren) {
            const decl = try tokenRange(self.alloc(), src, tokens, 0, name, limit);
            const close = findMatchingDelim(decl, 1) orelse return error.NoMatchingRule;
            if (close + 1 >= decl.len or decl[close + 1].tag != .l_brace or decl[decl.len - 1].tag != .r_brace) return error.NoMatchingRule;
            return self.registerRules(decl[0].text, decl[1..], true);
        }
        if (tags[limit - 1] != matchingClose(tags[name + 1])) return error.NoMatchingRule;
        const decl = try tokenRange(self.alloc(), src, tokens, 0, name, limit - 1);
        try self.registerMacroBody(decl[0].text, decl[2..]);
    }

    fn registerMacroBody(self: *MacroEngine, name: []const u8, body: []const MToken) Allocator.Error!void {
        return self.registerRules(name, body, false);
    }

    fn registerRules(self: *MacroEngine, name: []const u8, body: []const MToken, shorthand: bool) Allocator.Error!void {
        const a = self.alloc();
        var rules: std.ArrayListUnmanaged(MacroRule) = .empty;
        var callees: std.ArrayListUnmanaged([]const u8) = .empty;
        var direct_effect: TextualEffect = .parallel_batchable;

        var i: usize = 0;
        while (i < body.len) {
            if (!isOpenDelim(body[i].tag)) {
                i += 1;
                continue;
            }
            const pat_close = findMatchingDelim(body, i) orelse break;
            if (pat_close <= i or pat_close + 2 >= body.len or (!shorthand and body[pat_close + 1].tag != .fat_arrow)) {
                i += 1;
                continue;
            }
            const tmpl_open = pat_close + @as(usize, if (shorthand) 1 else 2);
            if (!isOpenDelim(body[tmpl_open].tag)) {
                i = tmpl_open;
                continue;
            }
            const tmpl_close = findMatchingDelim(body, tmpl_open) orelse break;
            const pat = body[i + 1 .. pat_close];
            const tmpl = body[tmpl_open + 1 .. tmpl_close];

            try rules.append(a, .{ .pattern = pat, .template = tmpl });

            // Analyze template for direct textual effects and outgoing macro calls.
            var k: usize = 0;
            while (k < tmpl.len) : (k += 1) {
                // Direct `macro_rules!` inside template -> scope mutating!
                if (tmpl[k].tag == .kw_macro_rules and k + 1 < tmpl.len and tmpl[k + 1].tag == .bang) {
                    direct_effect = .serial_scope_mutating;
                    continue;
                }
                // Direct `#[macro_export]` inside template -> scope mutating!
                if (tmpl[k].tag == .pound and k + 2 < tmpl.len and tmpl[k + 1].tag == .l_bracket and
                    std.mem.eql(u8, tmpl[k + 2].text, "macro_export"))
                {
                    direct_effect = .serial_scope_mutating;
                    continue;
                }
                // Outgoing macro call `callee!(...)` / `callee!{...}` / `callee![...]`.
                if (tmpl[k].tag.isIdentLike() and k + 2 < tmpl.len and tmpl[k + 1].tag == .bang and isOpenDelim(tmpl[k + 2].tag)) {
                    // Skip metavariable expansions like `$name!(...)`? Wait: if preceded by `$`, that's a
                    // dynamic macro name — conservatively mark serial!
                    if (k > 0 and tmpl[k - 1].tag == .dollar) {
                        direct_effect = .serial_scope_mutating;
                        continue;
                    }
                    const callee = tmpl[k].text;
                    if (std.mem.eql(u8, callee, "include")) {
                        direct_effect = .serial_scope_mutating;
                    } else {
                        // Record every callee (including builtin names) so user shadowing is caught!
                        try appendUniqueStr(a, &callees, callee);
                    }
                }
            }

            i = tmpl_close + 1;
            if (i < body.len and body[i].tag == .semi) i += 1;
        }

        try self.pushDef(.{
            .name = name,
            .rules = try rules.toOwnedSlice(a),
            .direct_effect = direct_effect,
            .callees = try callees.toOwnedSlice(a),
        });
    }

    /// Computes exact fixed-point transitive closure of `TextualEffect` across all
    /// registered macros.
    /// - `s! -> s2!` (neither emits `macro_rules!`) => BOTH `.parallel_batchable`!
    /// - `cfg_if!` (self-recursive, emits items/attributes only) => `.parallel_batchable`!
    /// - `wrapper! -> def_macro!` where `def_macro!` emits `macro_rules!` => BOTH `.serial_scope_mutating`!
    pub fn classifyTextualEffects(self: *MacroEngine) Allocator.Error!void {
        const a = self.alloc();
        const n = self.defs.items.len;
        self.effects.clearRetainingCapacity();
        try self.effects.ensureTotalCapacity(a, n);

        // Initialize with direct effect (plus conservative serial if calling an unknown macro).
        for (self.defs.items) |*def| {
            var eff = def.direct_effect;
            def.has_unknown_callee = false;
            for (def.callees) |callee| {
                if (self.findDefIndex(callee) == null and !isKnownPureBuiltin(callee)) {
                    def.has_unknown_callee = true;
                    eff = .serial_scope_mutating;
                }
            }
            self.effects.appendAssumeCapacity(eff);
        }

        // Monotone fixed-point propagation over the call graph.
        var changed = true;
        while (changed) {
            changed = false;
            for (self.defs.items, 0..) |def, idx| {
                if (self.effects.items[idx] == .serial_scope_mutating) continue;
                for (def.callees) |callee| {
                    if (self.findDefIndex(callee)) |cidx| {
                        if (self.effects.items[cidx] == .serial_scope_mutating) {
                            self.effects.items[idx] = .serial_scope_mutating;
                            changed = true;
                            break;
                        }
                    }
                }
            }
        }
    }

    /// Expands a single macro invocation `name!(args_src)` recursively (including built-ins
    /// `concat!`, `stringify!`, `cfg!`, `option_env!`, `include_str!`, and registered `macro_rules!`),
    /// returning the expanded Rust source text and applying `#[cfg(...)]` filtering on emitted items.
    pub fn expandInvocation(
        self: *MacroEngine,
        out_gpa: Allocator,
        name: []const u8,
        args_src: []const u8,
        cfg_env: *const CfgEnv,
        opts: ExpandOptions,
    ) ExpandError![]u8 {
        const a = self.alloc();
        const owned_args = try a.dupe(u8, args_src);
        const arg_toks = try lexToMTokens(a, owned_args, 0);
        const expanded = try self.expandCallTokens(name, 1, arg_toks, cfg_env, opts, 0);
        const filtered = try self.filterCfgItems(expanded, cfg_env);
        return renderTokens(out_gpa, filtered);
    }

    fn expandCallTokens(
        self: *MacroEngine,
        name: []const u8,
        location: u32,
        args: []const MToken,
        cfg_env: *const CfgEnv,
        opts: ExpandOptions,
        depth: u32,
    ) ExpandError![]const MToken {
        if (depth >= opts.max_depth) {
            @branchHint(.unlikely);
            return error.MaxExpansionDepth;
        }
        const a = self.alloc();

        // Built-in macros.
        const builtin = builtins.get(name) orelse .other;
        switch (builtin) {
            .other => {},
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
                    try std.fmt.allocPrint(a, "{d}", .{location})
                else
                    try quoteAsRustString(a, if (builtin == .file) opts.file_path else opts.module_path);
                return a.dupe(MToken, &.{.{ .tag = if (numeric) .int_lit else .str_lit, .text = text, .hygiene = self.nextHygiene() }});
            },
            .stringify => {
                const raw = try renderTokens(a, args);
                const quoted = try quoteAsRustString(a, raw);
                return try a.dupe(MToken, &.{.{ .tag = .str_lit, .text = quoted, .hygiene = self.nextHygiene() }});
            },
            .concat => {
                return self.expandConcat(args, cfg_env, opts, depth);
            },
            .cfg_select => {
                var parser = CfgParser{ .env = cfg_env, .mtokens = args, .pos = 0 };
                var selected: ?[]const MToken = null;
                while (parser.pos < args.len) {
                    const wildcard = std.mem.eql(u8, args[parser.pos].text, "_");
                    const active = parser.evalExpr(0) catch return error.CompileError;
                    if (parser.peek() != .fat_arrow) return error.CompileError;
                    parser.pos += 1;
                    const start = parser.pos;
                    const braced = parser.peek() == .l_brace;
                    const end = captureFragment(args, start, if (braced) "block" else "expr", null) orelse return error.CompileError;
                    if (selected == null and (active or wildcard))
                        selected = if (braced) args[start + 1 .. end - 1] else args[start..end];
                    parser.pos = end;
                    if (parser.peek() == .comma) parser.pos += 1 else if (!braced and parser.peek() != .eof) return error.CompileError;
                    if (wildcard and parser.peek() != .eof) return error.CompileError;
                }
                return self.expandStream(selected orelse return error.CompileError, cfg_env, opts, depth + 1);
            },
            .cfg, .x86_feature, .aarch64_feature, .arm_feature => {
                const ok = if (builtin == .cfg) evalCfgMTokens(cfg_env, args) else blk: {
                    // Cross compilation can only assume features guaranteed by the target.
                    const arch = cfg_env.target_arch;
                    const compatible = switch (builtin) {
                        .x86_feature => std.mem.eql(u8, arch, "x86_64") or std.mem.eql(u8, arch, "x86"),
                        .arm_feature => std.mem.eql(u8, arch, "arm"),
                        .aarch64_feature => std.mem.eql(u8, arch, "aarch64"),
                        else => unreachable,
                    };
                    if (!compatible or
                        !(args.len == 1 or (args.len == 2 and args[1].tag == .comma)) or
                        (args[0].tag != .str_lit and args[0].tag != .raw_str_lit)) return error.NoMatchingRule;
                    if (builtin == .aarch64_feature) {
                        const feature = try decodeStringToken(a, args[0]);
                        if (std.mem.eql(u8, feature, "asimd") or std.mem.eql(u8, feature, "fp")) break :blk true;
                    }
                    const parser = CfgParser{ .env = cfg_env, .mtokens = args, .pos = 0 };
                    break :blk parser.evalKeyValue("target_feature", args[0].tag, args[0].text) catch return error.InvalidLiteral;
                };
                return try a.dupe(MToken, &.{.{
                    .tag = if (ok) .kw_true else .kw_false,
                    .text = if (ok) "true" else "false",
                    .hygiene = self.nextHygiene(),
                }});
            },
            .env, .option_env => {
                const key = try extractFirstStringArg(a, args);
                const value: ?[]const u8 = if ((opts.out_dir != null or cfg_env.out_files.len != 0) and std.mem.eql(u8, key, "OUT_DIR")) virtual_out_dir else lookupPair(cfg_env.build_env, key) orelse for (opts.env_vars) |ev| {
                    if (std.mem.eql(u8, ev.key, key)) break ev.value;
                } else if (std.mem.eql(u8, key, "CARGO_PKG_VERSION")) cfg_env.package_version else null;
                if (builtin == .env) {
                    const quoted = try quoteAsRustString(a, value orelse return error.UnknownMacro);
                    return try a.dupe(MToken, &.{.{ .tag = .str_lit, .text = quoted, .hygiene = self.nextHygiene() }});
                }
                const present = value orelse return lexToMTokens(a, "None", self.nextHygiene());
                const quoted = try quoteAsRustString(a, present);
                const s = try std.fmt.allocPrint(a, "Some({s})", .{quoted});
                return lexToMTokens(a, s, self.nextHygiene());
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
                    try std.fmt.allocPrint(a, "{s}/{s}", .{ base[prefix.len..], path })
                else
                    null;
                const content: []const u8 = if (relative) |key| blk: {
                    if (opts.out_dir) |files| break :blk files.get(key) orelse return error.MissingVirtualFile;
                    break :blk lookupPair(cfg_env.out_files, key) orelse return error.MissingVirtualFile;
                } else for (opts.virtual_files) |vf| {
                    if (std.mem.eql(u8, vf.path, path)) break vf.content;
                } else readIncludedFile(a, opts, path) orelse return error.MissingVirtualFile;
                var nested = opts;
                nested.file_path = path;
                if (relative) |key| {
                    nested.base_dir = if (std.mem.lastIndexOfScalar(u8, key, '/')) |slash|
                        try std.fmt.allocPrint(a, "{s}/{s}", .{ virtual_out_dir, key[0..slash] })
                    else
                        virtual_out_dir;
                } else if (std.fs.path.dirname(path)) |dir| {
                    nested.base_dir = if (std.fs.path.isAbsolute(dir) or opts.base_dir == null)
                        dir
                    else
                        try std.fs.path.join(a, &.{ opts.base_dir.?, dir });
                }
                const included = try lexToMTokens(a, content, 0);
                const runs = try self.expandItems(included, cfg_env, nested, depth + 1) orelse return included;
                return try std.mem.concat(a, MToken, runs);
            },
            .include_str => {
                const path = try extractFirstStringArg(a, args);
                for (opts.virtual_files) |vf| {
                    if (std.mem.eql(u8, vf.path, path)) {
                        const quoted = try quoteAsRustString(a, vf.content);
                        return try a.dupe(MToken, &.{.{ .tag = .str_lit, .text = quoted, .hygiene = self.nextHygiene() }});
                    }
                }
                if (readIncludedFile(a, opts, path)) |content| {
                    const quoted = try quoteAsRustString(a, content);
                    return try a.dupe(MToken, &.{.{ .tag = .str_lit, .text = quoted, .hygiene = self.nextHygiene() }});
                }
                return error.MissingVirtualFile;
            },
            .include_bytes => {
                const path = try extractFirstStringArg(a, args);
                for (opts.virtual_files) |vf| {
                    if (std.mem.eql(u8, vf.path, path)) {
                        const quoted = try quoteAsRustByteString(a, vf.content);
                        return try a.dupe(MToken, &.{.{ .tag = .byte_str_lit, .text = quoted, .hygiene = self.nextHygiene() }});
                    }
                }
                if (readIncludedFile(a, opts, path)) |content| {
                    const quoted = try quoteAsRustByteString(a, content);
                    return try a.dupe(MToken, &.{.{ .tag = .byte_str_lit, .text = quoted, .hygiene = self.nextHygiene() }});
                }
                return error.MissingVirtualFile;
            },

            // Keep the lazy payload layout but mark its per-thread constructor.
            .thread_local => if (self.findDefIndex(name) == null) {
                const wrapper = try lexToMTokens(a, "std::sync::LazyLock<", 0);
                const ctor = try lexToMTokens(a, "> = std::thread::LocalKey::new(|| {", 0);
                const end = try lexToMTokens(a, "});", 0);
                var items: std.ArrayListUnmanaged(MToken) = .empty;
                var i: usize = 0;
                while (i < args.len) {
                    const start = i;
                    while (i + 1 < args.len and args[i].tag == .pound and args[i + 1].tag == .l_bracket)
                        i = (findMatchingDelim(args, i + 1) orelse return error.NoMatchingRule) + 1;
                    i = captureFragment(args, i, "vis", null) orelse return error.NoMatchingRule;
                    if (i + 3 >= args.len or args[i].tag != .kw_static or !args[i + 1].tag.isIdentLike() or args[i + 2].tag != .colon)
                        return error.NoMatchingRule;
                    i += 3;
                    const eq = captureFragment(args, i, "ty", .{ .tag = .eq, .text = "=" }) orelse return error.NoMatchingRule;
                    if (eq >= args.len or args[eq].tag != .eq) return error.NoMatchingRule;
                    const semi = captureFragment(args, eq + 1, "expr", .{ .tag = .semi, .text = ";" }) orelse return error.NoMatchingRule;
                    if (semi > args.len or args[eq + 1].tag == .semi) return error.NoMatchingRule;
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

        // User-defined `macro_rules!`.
        const def_idx = self.findDefIndex(name) orelse return error.UnknownMacro;
        return self.expandRules(self.defs.items[def_idx], "crate", args, cfg_env, opts, depth);
    }

    /// Borrow each branch once. Null delegates other forms (e.g. @__items)
    /// to the declared rules, while an empty slice is a successful expansion.
    fn expandCfgIf(self: *MacroEngine, args: []const MToken, cfg_env: *const CfgEnv, opts: ExpandOptions, depth: u32) ExpandError!?[]const MToken {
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

            if (evalCfgMTokens(cfg_env, rest[5..pred_end]))
                return try self.expandStream(rest[open + 1 .. close], cfg_env, opts, depth + 1);
            if (tail.len == 0) return &.{};
            rest = tail[1..];
            if (rest[0].tag == .l_brace) {
                const end = findMatchingDelim(rest, 0) orelse return error.NoMatchingRule;
                if (end + 1 != rest.len or rest[end].tag != .r_brace) return null;
                return try self.expandStream(rest[1..end], cfg_env, opts, depth + 1);
            }
        }
    }

    fn expandRules(self: *MacroEngine, def: MacroDef, qualifier: []const u8, args: []const MToken, cfg_env: *const CfgEnv, opts: ExpandOptions, depth: u32) ExpandError![]const MToken {
        if (depth >= opts.max_depth) {
            @branchHint(.unlikely);
            return error.MaxExpansionDepth;
        }
        // Tail calls borrow the previous substitution as input. Alternate
        // two buffers so a recursive token-tree walk retains only two
        // generations of template output. Text lives in the source or arena.
        var buffers: [2]std.ArrayListUnmanaged(MToken) = .{ .empty, .empty };
        var write: u1 = 0;
        var cur_def = def;
        var cur_args = args;
        var cur_depth = depth;
        var cur_qualifier = qualifier;
        expand: while (true) {
            // Both expandCallTokens and qualified dependency calls arrive here.
            if (std.mem.eql(u8, cur_def.name, "cfg_if")) {
                if (try self.expandCfgIf(cur_args, cfg_env, opts, cur_depth)) |body| return body;
            }
            const a = self.alloc();
            const call_hygiene = self.nextHygiene();

            rules: for (cur_def.rules) |rule| {
                for (rule.pattern, 0..) |lit, k| {
                    if (lit.tag == .dollar or isOpenDelim(lit.tag)) break;
                    if (k >= cur_args.len or !tokEql(lit, cur_args[k])) continue :rules;
                }
                var bindings = Bindings{};
                if (try matchPattern(a, rule.pattern, cur_args, &bindings)) {
                    var root: [1]MToken = undefined;
                    root[0] = .{ .tag = if (std.mem.eql(u8, cur_qualifier, "crate")) .kw_crate else .ident, .text = cur_qualifier };
                    try bindings.setSingle(a, "crate", &root, false);
                    const out = &buffers[write];
                    out.clearRetainingCapacity();
                    try out.ensureTotalCapacity(a, rule.template.len + cur_args.len);
                    var rep_stack: [16]usize = undefined;
                    try substInto(a, rule.template, &bindings, rep_stack[0..0], &rep_stack, call_hygiene, out);
                    const raw_out = out.items;
                    // Filter disabled `#[cfg(...)]` branches BEFORE expanding nested macros inside them!
                    const single_call = raw_out.len >= 4 and raw_out[0].tag.isIdentLike() and raw_out[1].tag == .bang and isOpenDelim(raw_out[2].tag) and findMatchingDelim(raw_out, 2) == raw_out.len - 1;
                    // A complete call is an opaque token tree to the cfg filter.
                    const active_out = if (single_call) raw_out else try self.filterCfgItems(raw_out, cfg_env);
                    if (cur_depth + 1 < opts.max_depth and active_out.len >= 4 and
                        active_out[0].tag.isIdentLike() and active_out[1].tag == .bang and
                        isOpenDelim(active_out[2].tag) and (single_call or findMatchingDelim(active_out, 2) == active_out.len - 1))
                    {
                        const name = active_out[0].text;
                        if (!isQualifiedBuiltin(name)) {
                            if (self.findDefIndex(name)) |next_idx| {
                                cur_def = self.defs.items[next_idx];
                                cur_qualifier = "crate";
                                cur_args = active_out[3 .. active_out.len - 1];
                                write ^= 1;
                                cur_depth += 1;
                                continue :expand;
                            }
                        }
                    }
                    return self.expandActive(active_out, cfg_env, opts, cur_depth + 1);
                }
            }
            return error.NoMatchingRule;
        }
    }

    fn expandConcat(
        self: *MacroEngine,
        args: []const MToken,
        cfg_env: *const CfgEnv,
        opts: ExpandOptions,
        depth: u32,
    ) ExpandError![]const MToken {
        const a = self.alloc();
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
        const quoted = try quoteAsRustString(a, buf.items);
        return try a.dupe(MToken, &.{.{ .tag = .str_lit, .text = quoted, .hygiene = self.nextHygiene() }});
    }

    const Qualified = struct { def: MacroDef, qualifier: []const u8, open: usize };
    // Integration targets see their package library through the extern prelude.
    // The directory loader groups them with the library, so there is no dep edge.
    fn integrationLibrary(lib: *MacroEngine, toks: []const MToken, cfg: *const CfgEnv, opts: ExpandOptions) ExpandError!?MacroImport {
        const base = opts.base_dir orelse return null;
        if (opts.io == null) return null;
        if (!cfg.is_test or !std.mem.eql(u8, std.fs.path.basename(base), "tests")) return null;
        for (toks, 0..) |tok, i| {
            if (tok.tag == .bang and i >= 3 and toks[i - 2].tag == .colon_colon) break;
        } else return null;
        const root = std.fs.path.dirname(base) orelse return null;
        const a = lib.alloc();
        var files = opts;
        files.base_dir = root;
        const data = readIncludedFile(a, files, "Cargo.toml") orelse return null;
        const m = @import("manifest.zig").parse(a, data) catch |err| switch (err) {
            error.InvalidEscape => return error.InvalidLiteral,
            error.OutOfMemory => return error.OutOfMemory,
        };
        const alias = try a.dupe(u8, m.lib_name orelse m.package.name);
        std.mem.replaceScalar(u8, alias, '-', '_');
        for (toks, 0..) |tok, i| {
            if (i + 3 < toks.len and toks[i + 1].tag == .colon_colon and toks[i + 3].tag == .bang and std.mem.eql(u8, tok.text, alias)) break;
        } else return null;
        const src = readIncludedFile(a, files, m.lib_path orelse "src/lib.rs") orelse return null;
        const lexed = try lexer.lex(a, src);
        var env = cfg.*;
        env.is_test = false;
        const ast = try @import("parser.zig").parseWithCfg(a, src, &lexed.tokens, &env);
        const tokens = try toMTokens(a, src, &lexed.tokens, 0);
        for (ast.rootItems()) |node| {
            if (ast.nodes.items(.tag)[node] != .item_macro_rules or ast.cfg_disabled_nodes.contains(node) or ast.cfg_test_nodes.contains(node)) continue;
            const kw = ast.nodes.items(.main_tok)[node];
            var end: usize = kw;
            while (end > 0) {
                const start = outerAttributeStart(tokens, end);
                if (start == end) break;
                if (start + 2 < end and std.mem.eql(u8, tokens[start + 2].text, "macro_export")) {
                    try lib.registerDeclaration(src, &lexed.tokens, kw, ast.nodes.items(.rhs)[node]);
                    break;
                }
                end = start;
            }
        }
        return .{ .alias = alias, .package_name = m.package.name, .engine = lib };
    }

    fn qualified(self: *const MacroEngine, toks: []const MToken, i: usize, opts: ExpandOptions) ?Qualified {
        if (i > 0 and toks[i - 1].tag == .colon_colon) return null;
        // Do not treat the suffix of a longer module path as an absolute crate path.
        if (toks[i].tag == .colon_colon and i > 0) {
            const prev = toks[i - 1].tag;
            if (prev.isIdentLike() or prev == .kw_crate or prev == .kw_self or prev == .kw_super) return null;
        }
        const j = if (toks[i].tag == .colon_colon) i + 1 else i;
        if (j + 4 >= toks.len or toks[j + 1].tag != .colon_colon or toks[j + 3].tag != .bang or
            !isOpenDelim(toks[j + 4].tag)) return null;
        if (toks[j].tag == .kw_crate) {
            const idx = self.findDefIndex(toks[j + 2].text) orelse return null;
            return .{ .def = self.defs.items[idx], .qualifier = "crate", .open = j + 4 };
        }
        for (opts.imports) |imp| {
            if (!std.mem.eql(u8, imp.alias, toks[j].text)) continue;
            if (MacroImport.preserveCall(imp.package_name, toks[j + 2].text)) return null;
            const idx = imp.engine.findDefIndex(toks[j + 2].text) orelse continue;
            return .{ .def = imp.engine.defs.items[idx], .qualifier = imp.alias, .open = j + 4 };
        }
        return null;
    }

    inline fn possibleCall(toks: []const MToken, i: usize) bool {
        // name!, path::name! or ::path::name!
        const rest = toks[i..];
        return (rest.len > 2 and rest[1].tag == .bang) or
            (rest.len > 4 and rest[3].tag == .bang) or
            (rest.len > 5 and rest[0].tag == .colon_colon and rest[4].tag == .bang);
    }

    // Return the name token so a replacement consumes the entire path while
    // line! and column! still refer to the identifier in the original input.
    fn localCall(toks: []const MToken, i: usize) ?usize {
        if (i > 0 and toks[i - 1].tag == .colon_colon) return null;
        const j = i + @as(usize, @intFromBool(toks[i].tag == .colon_colon));
        if (j + 2 >= toks.len) return null;
        if (j == i and toks[j].tag.isIdentLike() and toks[j + 1].tag == .bang and isOpenDelim(toks[j + 2].tag)) return j;
        if (j + 4 >= toks.len or toks[j + 1].tag != .colon_colon or toks[j + 3].tag != .bang or !isOpenDelim(toks[j + 4].tag)) return null;
        if (j != i and i > 0 and toks[i - 1].tag.isIdentLike()) return null;
        const root = toks[j].text;
        const name = toks[j + 2].text;
        if ((std.mem.eql(u8, root, "std") or std.mem.eql(u8, root, "core")) and
            isQualifiedBuiltin(name)) return j + 2;
        return null;
    }

    fn expandStream(
        self: *MacroEngine,
        input: []const MToken,
        cfg_env: *const CfgEnv,
        opts: ExpandOptions,
        depth: u32,
    ) ExpandError![]const MToken {
        if (depth >= opts.max_depth) {
            @branchHint(.unlikely);
            return error.MaxExpansionDepth;
        }
        return self.expandActive(try self.filterCfgItems(input, cfg_env), cfg_env, opts, depth);
    }

    fn expandActive(self: *MacroEngine, toks: []const MToken, cfg_env: *const CfgEnv, opts: ExpandOptions, depth: u32) ExpandError![]const MToken {
        if (depth >= opts.max_depth) return error.MaxExpansionDepth;
        // A failed transcription must not leak partial declarations.
        const mark = self.defs.items.len;
        errdefer self.shrinkDefs(mark);
        // Transcribed tokens can declare macros and local items too.
        const runs = try self.expandItems(toks, cfg_env, opts, depth) orelse return toks;
        return std.mem.concat(self.alloc(), MToken, runs);
    }

    /// Evaluates top-level `#[cfg(...)]` attributes on emitted items/blocks and drops
    /// disabled branches (so `cfg_if!` expansions leave only the active branch!).
    fn filterCfgItems(self: *MacroEngine, toks: []const MToken, cfg_env: *const CfgEnv) ExpandError![]const MToken {
        const a = self.alloc();
        var out: std.ArrayListUnmanaged(MToken) = .empty;
        var pending: usize = 0;
        var i: usize = 0;
        while (i < toks.len) {
            // Macro arguments are token trees. In particular the attributes in
            // cfg_if! belong to its branch grammar, not the surrounding items.
            if (toks[i].tag == .bang and i + 1 < toks.len and isOpenDelim(toks[i + 1].tag)) {
                i = (findMatchingDelim(toks, i + 1) orelse return error.NoMatchingRule) + 1;
                continue;
            }
            if (toks[i].tag == .kw_macro_rules and i + 3 < toks.len and isOpenDelim(toks[i + 3].tag)) {
                i = (findMatchingDelim(toks, i + 3) orelse return error.NoMatchingRule) + 1;
                continue;
            }
            if (toks[i].tag == .pound and i + 4 < toks.len and toks[i + 1].tag == .l_bracket and
                std.mem.eql(u8, toks[i + 2].text, "cfg") and toks[i + 3].tag == .l_paren)
            {
                const attr_close = findMatchingDelim(toks, i + 1) orelse return error.NoMatchingRule;
                const pred_close = findMatchingDelim(toks, i + 3) orelse return error.NoMatchingRule;
                const active = evalCfgMTokens(cfg_env, toks[i + 4 .. pred_close]);
                const start = if (active) i else beforeOuterAttributes(toks, pending, i);
                try out.appendSlice(a, toks[pending..start]);
                i = if (active) attr_close + 1 else skipFollowingItem(toks, attr_close + 1);
                pending = i;
                continue;
            }
            i += 1;
        }
        if (pending == 0) return toks;
        try out.appendSlice(a, toks[pending..]);
        return out.items;
    }

    fn isSourceMacro(self: *const MacroEngine, name: []const u8) bool {
        return switch (builtins.get(name) orelse .other) {
            .other, .cfg, .env, .option_env => self.findDefIndex(name) != null,
            .x86_feature, .aarch64_feature, .arm_feature, .cfg_select, .line, .column, .file, .module_path, .compile_error, .stringify, .concat, .include, .include_str, .include_bytes, .thread_local => true,
        };
    }

    const Builtin = enum { other, x86_feature, aarch64_feature, arm_feature, cfg_select, line, column, file, module_path, compile_error, stringify, concat, include, include_str, include_bytes, cfg, env, option_env, thread_local };
    const builtins = std.StaticStringMap(Builtin).initComptime(.{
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
    fn isQualifiedBuiltin(name: []const u8) bool {
        return switch (builtins.get(name) orelse .other) {
            .other, .thread_local => false,
            .x86_feature, .aarch64_feature, .arm_feature, .cfg_select, .line, .column, .file, .module_path, .compile_error, .stringify, .concat, .include, .include_str, .include_bytes, .cfg, .env, .option_env => true,
        };
    }

    fn isExpandable(self: *const MacroEngine, name: []const u8) bool {
        return builtins.has(name) or self.findDefIndex(name) != null;
    }

    /// Expand user macros and literal-producing builtins before parsing.
    pub fn expandSource(
        gpa: Allocator,
        src: []const u8,
        cfg_env: *const CfgEnv,
        opts: ExpandOptions,
    ) ExpandError!?[]u8 {
        if (opts.inherited.len == 0 and opts.imports.len == 0 and expansion(src) == .none and std.mem.indexOf(u8, src, "macro_use") == null) return null;

        var lexed = try lexer.lex(gpa, src);
        defer lexed.deinit(gpa);
        return expandLexed(gpa, src, &lexed.tokens, cfg_env, opts);
    }

    /// A null result lets the parser reuse the original token stream.
    pub fn expandLexed(
        gpa: Allocator,
        src: []const u8,
        tokens: *const lexer.TokenList,
        cfg_env: *const CfgEnv,
        opts: ExpandOptions,
    ) ExpandError!?[]u8 {
        var engine = MacroEngine.init(gpa);
        defer engine.deinit();
        const a = engine.alloc();
        // The source probe also sees comments, strings and suffix matches.
        // Reject those on the compact tag stream before materializing MToken.
        // Keep cfg diagnostics and macro_use module loading on the full path.
        if (opts.imports.len == 0 and opts.inherited.len == 0) {
            const tags = tokens.items(.tag);
            const starts = tokens.items(.start);
            const lens = tokens.items(.len);
            for (tags, 0..) |tag, i| {
                if (tag == .ident and std.mem.eql(u8, src[starts[i]..][0..lens[i]], "macro")) break;
                if (tag == .bang and i != 0) {
                    if (tags[i - 1] == .kw_macro_rules or (i >= 2 and tags[i - 2] == .colon_colon)) break;
                    const name = src[starts[i - 1]..][0..lens[i - 1]];
                    if (builtins.has(name)) break;
                }
                if (tag == .pound and i + 2 < tags.len and tags[i + 1] == .l_bracket) {
                    const attr = src[starts[i + 2]..][0..lens[i + 2]];
                    if (std.mem.eql(u8, attr, "cfg") or std.mem.eql(u8, attr, "macro_use")) break;
                }
            } else return null;
        }
        const toks = try toMTokens(a, src, tokens, 0);
        // Only splice changed calls on the graph pass. The remaining source
        // already underwent local expansion and must retain its token spacing.
        if (opts.imports.len != 0) {
            var bytes: std.ArrayListUnmanaged(u8) = .empty;
            errdefer bytes.deinit(gpa);
            const starts = tokens.items(.start);
            var cursor: usize = 0;
            var pos: usize = 0;
            while (pos < toks.len) {
                if (toks[pos].tag == .kw_macro_rules and pos + 3 < toks.len and isOpenDelim(toks[pos + 3].tag)) {
                    pos = (findMatchingDelim(toks, pos + 3) orelse return error.NoMatchingRule) + 1;
                } else if (engine.qualified(toks, pos, opts)) |call| {
                    const close = findMatchingDelim(toks, call.open) orelse return error.NoMatchingRule;
                    if (close <= call.open or toks[close].tag != matchingClose(toks[call.open].tag)) return error.NoMatchingRule;
                    const repl = try engine.expandRules(call.def, call.qualifier, toks[call.open + 1 .. close], cfg_env, opts, 0);
                    try bytes.appendSlice(gpa, src[cursor..starts[pos]]);
                    try bytes.appendSlice(gpa, try renderTokens(a, repl));
                    cursor = starts[close] + tokens.items(.len)[close];
                    pos = close + 1;
                } else pos += 1;
            }
            if (cursor == 0) return null;
            try bytes.appendSlice(gpa, src[cursor..]);
            return try bytes.toOwnedSlice(gpa);
        }
        try engine.defs.ensureTotalCapacityPrecise(a, opts.inherited.len);
        try engine.shadows.ensureTotalCapacityPrecise(a, opts.inherited.len);
        try engine.latest.ensureTotalCapacity(a, @intCast(opts.inherited.len));
        for (opts.inherited) |def| try engine.pushDef(def);
        var lib = MacroEngine.init(gpa);
        defer lib.deinit();
        var local = opts;
        var imports: [1]MacroImport = undefined;
        if (try lib.integrationLibrary(toks, cfg_env, opts)) |imp| {
            imports[0] = imp;
            local.imports = &imports;
        }
        const expanded = try engine.expandItems(toks, cfg_env, local, 0) orelse return null;
        return try renderRuns(gpa, expanded);
    }

    fn expandItems(engine: *MacroEngine, toks: []const MToken, cfg_env: *const CfgEnv, opts: ExpandOptions, depth: u32) ExpandError!?[]const []const MToken {
        const a = engine.alloc();
        var out: std.ArrayListUnmanaged([]const MToken) = .empty;
        var scopes: std.ArrayListUnmanaged(struct { mark: usize, module: bool }) = .empty;
        // Borrow runs until rendering. Only include! needs contiguous tokens.
        var pending: usize = 0;

        var i: usize = 0;
        while (i < toks.len) {
            if (toks[i].tag == .l_brace) {
                const export_scope = i >= 6 and toks[i - 2].tag == .kw_mod and
                    toks[i - 3].tag == .r_bracket and std.mem.eql(u8, toks[i - 4].text, "macro_use");
                try scopes.append(a, .{
                    .mark = if (export_scope) std.math.maxInt(usize) else engine.defs.items.len,
                    .module = i >= 2 and toks[i - 2].tag == .kw_mod,
                });
            } else if (toks[i].tag == .r_brace) {
                if (scopes.pop()) |scope| {
                    const mark = scope.mark;
                    if (mark < engine.defs.items.len) engine.shrinkDefs(mark);
                }
            }
            // Handle `#[cfg(...)]` attributes before `mod`/items/macro invocations.
            if (toks[i].tag == .pound and i + 4 < toks.len and toks[i + 1].tag == .l_bracket and
                std.mem.eql(u8, toks[i + 2].text, "cfg") and toks[i + 3].tag == .l_paren)
            {
                const attr_close = findMatchingDelim(toks, i + 1) orelse return error.NoMatchingRule;
                const pred_close = findMatchingDelim(toks, i + 3) orelse return error.NoMatchingRule;
                const pred = toks[i + 4 .. pred_close];
                const active = evalCfgMTokens(cfg_env, pred);
                const after_attr = attr_close + 1;

                if (!active and after_attr + 2 < toks.len and toks[after_attr].tag == .pound and
                    toks[after_attr + 1].tag == .l_bracket and std.mem.eql(u8, toks[after_attr + 2].text, "macro_use"))
                {
                    i = skipFollowingItem(toks, after_attr);
                    continue;
                }

                // If `#[cfg(test)]` is disabled, copy the entire gated item verbatim so the
                // parser records it in `cfg_test_nodes` without expanding macros inside it.
                if (!active and pred.len == 1 and pred[0].tag == .ident and std.mem.eql(u8, pred[0].text, "test")) {
                    const item_end = skipFollowingItem(toks, after_attr);
                    i = item_end;
                    continue;
                }

                // If a disabled `#[cfg(...)]` gates a user macro invocation or `macro_rules!`,
                // drop both attribute and invocation so disabled branches don't collide.
                if (!active and after_attr + 2 < toks.len and
                    ((toks[after_attr].tag == .kw_macro_rules and toks[after_attr + 1].tag == .bang) or
                        (toks[after_attr].tag.isIdentLike() and toks[after_attr + 1].tag == .bang and
                            isOpenDelim(toks[after_attr + 2].tag) and
                            engine.isSourceMacro(toks[after_attr].text))))
                {
                    var skip_end = if (toks[after_attr].tag == .kw_macro_rules and after_attr + 3 < toks.len and isOpenDelim(toks[after_attr + 3].tag))
                        (findMatchingDelim(toks, after_attr + 3) orelse return error.NoMatchingRule) + 1
                    else
                        (findMatchingDelim(toks, after_attr + 2) orelse return error.NoMatchingRule) + 1;
                    if (skip_end < toks.len and toks[skip_end].tag == .semi) skip_end += 1;
                    try out.append(a, toks[pending..i]);
                    pending = skip_end;
                    i = skip_end;
                    continue;
                }
                if (!active) {
                    i = skipFollowingItem(toks, after_attr);
                    continue;
                }
            }

            // Keep the template opaque until invocation.
            if (toks[i].tag == .ident and std.mem.eql(u8, toks[i].text, "macro") and
                i + 2 < toks.len and toks[i + 1].tag.isIdentLike() and isOpenDelim(toks[i + 2].tag))
            {
                const open = i + 2;
                const close = findMatchingDelim(toks, open) orelse return error.NoMatchingRule;
                const shorthand = toks[open].tag == .l_paren;
                const end = if (shorthand) blk: {
                    if (close + 1 >= toks.len or toks[close + 1].tag != .l_brace) return error.NoMatchingRule;
                    break :blk findMatchingDelim(toks, close + 1) orelse return error.NoMatchingRule;
                } else close;
                if (!builtinDeclaration(toks, i)) {
                    const rules = if (shorthand) toks[open .. end + 1] else toks[open + 1 .. end];
                    try engine.registerRules(toks[i + 1].text, rules, shorthand);
                }
                i = end + 1;
                continue;
            }

            // Register `macro_rules! name { ... }` and preserve it verbatim (without expanding its body).
            if (toks[i].tag == .kw_macro_rules and i + 3 < toks.len and
                toks[i + 1].tag == .bang and toks[i + 2].tag.isIdentLike() and
                isOpenDelim(toks[i + 3].tag))
            {
                const name = toks[i + 2].text;
                const body_open = i + 3;
                const body_close = findMatchingDelim(toks, body_open) orelse return error.NoMatchingRule;
                if (body_close > body_open) {
                    if (!builtinDeclaration(toks, i)) try engine.registerMacroBody(name, toks[body_open + 1 .. body_close]);
                    i = body_close + 1;
                    continue;
                }
            }

            // Register sibling macros in textual order before parsing. A call
            // can itself declare out-of-line modules for the workspace loader.
            if (i + 6 < toks.len and toks[i].tag == .pound and toks[i + 1].tag == .l_bracket and
                std.mem.eql(u8, toks[i + 2].text, "macro_use") and toks[i + 3].tag == .r_bracket and
                toks[i + 4].tag == .kw_mod and toks[i + 5].tag.isIdentLike() and toks[i + 6].tag == .semi)
            {
                for (@import("../sema/workspace.zig").module_suffixes) |suffix| {
                    const path = try std.mem.concat(a, u8, &.{ toks[i + 5].text, suffix });
                    const source = for (opts.virtual_files) |vf| {
                        if (std.mem.eql(u8, vf.path, path)) break vf.content;
                    } else readIncludedFile(a, opts, path) orelse continue;
                    _ = try engine.registerFromSource(source);
                    break;
                }
                i += 7;
                continue;
            }

            if (!possibleCall(toks, i)) {
                i += 1;
                continue;
            }
            if (opts.imports.len != 0) if (engine.qualified(toks, i, opts)) |call| {
                const close = findMatchingDelim(toks, call.open) orelse return error.NoMatchingRule;
                if (toks[close].tag != matchingClose(toks[call.open].tag)) return error.NoMatchingRule;
                const repl = try engine.expandRules(call.def, call.qualifier, toks[call.open + 1 .. close], cfg_env, opts, depth);
                try out.append(a, toks[pending..i]);
                try out.append(a, repl);
                i = close + 1;
                pending = i;
                continue;
            };
            if (localCall(toks, i)) |id| {
                const name = toks[id].text;
                if (engine.isExpandable(name)) {
                    const open_tag = toks[id + 2].tag;
                    const close = findMatchingDelim(toks, id + 2) orelse return error.NoMatchingRule;
                    const inner = toks[id + 3 .. close];
                    if (engine.expandCallTokens(name, toks[id].location, inner, cfg_env, opts, depth)) |repl| {
                        const filtered = try engine.filterCfgItems(repl, cfg_env);
                        // A call with no surviving items must not leave its
                        // attributes on the next declaration or at EOF.
                        const start = if (filtered.len == 0) beforeOuterAttributes(toks, pending, i) else i;
                        try out.append(a, toks[pending..start]);
                        try out.append(a, filtered);
                        i = close + 1;
                        // Consume trailing `;` after an item-producing macro call `foo!(...);`.
                        const item_scope = if (scopes.getLastOrNull()) |scope| scope.module else depth == 0;
                        if (i < toks.len and toks[i].tag == .semi and open_tag != .l_brace and
                            (filtered.len == 0 or ((item_scope or std.mem.eql(u8, name, "thread_local")) and
                                (filtered[filtered.len - 1].tag == .r_brace or filtered[filtered.len - 1].tag == .semi))))
                        {
                            i += 1;
                        }
                        pending = i;
                        continue;
                    } else |err| {
                        if (err == error.CompileError or err == error.OutOfMemory or (depth != 0 and err != error.UnknownMacro)) return err;
                        if (std.mem.eql(u8, name, "include") and err != error.UnknownMacro) return err;
                        i = close + 1;
                        continue;
                    }
                }
            }

            i += 1;
        }

        if (pending == 0) return null;
        try out.append(a, toks[pending..]);
        return out.items;
    }

    fn nextHygiene(self: *MacroEngine) HygieneId {
        const id = self.next_hygiene;
        self.next_hygiene += 1;
        return id;
    }
};

test "macro_use sibling exposes generated modules before parsing" {
    const gpa = std.testing.allocator;
    const expanded = try MacroEngine.expandSource(gpa, "#[macro_use] mod defs; declare!();", &.{}, .{
        .virtual_files = &.{.{ .path = "defs.rs", .content = "macro_rules! declare { () => { pub mod generated; } }" }},
    }) orelse return error.ExpectedExpansion;
    defer gpa.free(expanded);
    try std.testing.expect(std.mem.indexOf(u8, expanded, "pub mod generated;") != null);
}

fn beforeOuterAttributes(toks: []const MToken, pending: usize, end: usize) usize {
    var start = end;
    while (start > pending) {
        const prev = outerAttributeStart(toks, start);
        if (prev == start or prev < pending) break;
        start = prev;
    }
    return start;
}

fn outerAttributeStart(toks: []const MToken, end: usize) usize {
    if (end == 0 or toks[end - 1].tag != .r_bracket) return end;
    var depth: usize = 1;
    var j = end - 1;
    while (j > 1) {
        j -= 1;
        if (toks[j].tag == .r_bracket) depth += 1;
        if (toks[j].tag == .l_bracket) depth -= 1;
        if (depth == 0) return if (toks[j - 1].tag == .pound) j - 1 else end;
    }
    return end;
}

fn builtinDeclaration(toks: []const MToken, kw: usize) bool {
    var end = kw;
    while (true) {
        const start = outerAttributeStart(toks, end);
        if (start == end) return false;
        if (std.mem.eql(u8, toks[start + 2].text, "rustc_builtin_macro")) return true;
        end = start;
    }
}

fn skipFollowingItem(toks: []const MToken, start: usize) usize {
    var i = start;
    // Skip any chained outer attributes `#[...]`.
    while (i + 1 < toks.len and toks[i].tag == .pound and toks[i + 1].tag == .l_bracket) {
        i = (findMatchingDelim(toks, i + 1) orelse return toks.len) + 1;
    }
    // Only type contexts and turbofish introduce angle groups. A plain
    // comparison in a gated expression must not hide the next argument.
    // A gated struct field can contain a closure with comma-separated parameters.
    if (i + 2 < toks.len and toks[i].tag.isIdentLike() and toks[i + 1].tag == .colon and toks[i + 2].tag == .pipe) {
        i += 3;
        while (i < toks.len and toks[i].tag != .pipe) : (i += 1) {
            if (isCloseDelim(toks[i].tag)) return i;
            if (isOpenDelim(toks[i].tag)) i = findMatchingDelim(toks, i) orelse return toks.len;
        }
    }
    const conditional = i < toks.len and toks[i].tag == .kw_if;
    var signature = false;
    var in_where = false;
    var angles: usize = 0;
    while (i < toks.len) : (i += 1) {
        const tag = toks[i].tag;
        if (isCloseDelim(tag)) return i;
        if (tag == .semi) return i + 1;
        if (isOpenDelim(tag)) {
            const close = findMatchingDelim(toks, i) orelse return toks.len;
            if (tag == .l_brace and angles == 0) {
                if (!conditional or close + 1 >= toks.len or toks[close + 1].tag != .kw_else) return close + 1;
            }
            i = close;
            continue;
        }
        switch (tag) {
            .kw_fn, .kw_struct, .kw_enum, .kw_union, .kw_impl, .kw_trait, .kw_type => signature = true,
            .kw_where => in_where = true,
            .lt, .shl => {
                if (signature or in_where or angles != 0 or (i > start and toks[i - 1].tag == .colon_colon))
                    angles += if (tag == .shl) @as(usize, 2) else 1;
            },
            .gt => angles -|= 1,
            .shr => angles -|= 2,
            .comma => if (angles == 0 and !in_where) return i + 1,
            else => {},
        }
    }
    return toks.len;
}

// ============================================================================
// Pattern Matching & Template Substitution
// ============================================================================

const BindingValue = union(enum) {
    raw_tt_slice: []const MToken,

    tokens: struct {
        slice: []const MToken,
        group_expr: bool = false,
    },
    list: std.ArrayListUnmanaged(BindingValue),

    fn materialize(self: *BindingValue, a: Allocator) Allocator.Error!void {
        if (self.* != .raw_tt_slice) return;
        const raw = self.raw_tt_slice;
        var list: std.ArrayListUnmanaged(BindingValue) = .empty;
        var pos: usize = 0;
        while (pos < raw.len) {
            const end = captureFragment(raw, pos, "tt", null).?;
            try list.append(a, .{ .tokens = .{ .slice = raw[pos..end] } });
            pos = end;
        }
        self.* = .{ .list = list };
    }
};

const Binding = struct {
    name: []const u8,
    val: BindingValue,
};

const Bindings = struct {
    inline_entries: [16]Binding = undefined,
    inline_len: u8 = 0,
    overflow: std.ArrayListUnmanaged(Binding) = .empty,

    fn get(self: *Bindings, name: []const u8) ?*BindingValue {
        for (self.inline_entries[0..self.inline_len]) |*e| {
            if (std.mem.eql(u8, e.name, name)) return &e.val;
        }
        for (self.overflow.items) |*e| {
            if (std.mem.eql(u8, e.name, name)) return &e.val;
        }
        return null;
    }

    fn insert(self: *Bindings, a: Allocator, entry: Binding) Allocator.Error!void {
        if (self.inline_len == self.inline_entries.len) return self.overflow.append(a, entry);
        self.inline_entries[self.inline_len] = entry;
        self.inline_len += 1;
    }

    fn setSingle(self: *Bindings, a: Allocator, name: []const u8, val: []const MToken, group_expr: bool) Allocator.Error!void {
        const bv: BindingValue = .{ .tokens = .{ .slice = val, .group_expr = group_expr } };
        if (self.get(name)) |slot| {
            slot.* = bv;
            return;
        }
        try self.insert(a, .{ .name = name, .val = bv });
    }

    fn setRawTtSlice(self: *Bindings, a: Allocator, name: []const u8, raw: []const MToken) Allocator.Error!void {
        try self.insert(a, .{ .name = name, .val = .{ .raw_tt_slice = raw } });
    }

    fn appendRepeatedValue(self: *Bindings, a: Allocator, name: []const u8, val: BindingValue) Allocator.Error!void {
        if (self.get(name)) |slot| {
            try slot.materialize(a);
            if (slot.* == .tokens) slot.* = .{ .list = .empty };
            return slot.list.append(a, val);
        }
        var list: std.ArrayListUnmanaged(BindingValue) = .empty;
        try list.append(a, val);
        try self.insert(a, .{ .name = name, .val = .{ .list = list } });
    }

    fn ensureRepeatedExists(self: *Bindings, a: Allocator, name: []const u8) Allocator.Error!void {
        if (self.get(name) == null) try self.insert(a, .{ .name = name, .val = .{ .list = .empty } });
    }
};

fn matchPattern(a: Allocator, pat: []const MToken, input: []const MToken, bindings: *Bindings) Allocator.Error!bool {
    const end = try matchRange(a, pat, 0, input, 0, bindings);
    return end != null and end.? == input.len;
}

fn matchRange(
    a: Allocator,
    pat: []const MToken,
    p_start: usize,
    input: []const MToken,
    i_start: usize,
    bindings: *Bindings,
) Allocator.Error!?usize {
    var pi = p_start;
    var ii = i_start;

    while (pi < pat.len) {
        // Repetition `$( ... ) sep? (* | + | ?)`
        if (pat[pi].tag == .dollar and pi + 1 < pat.len and pat[pi + 1].tag == .l_paren) {
            const grp_close = findMatchingDelim(pat, pi + 1) orelse return null;
            const sub_pat = pat[pi + 2 .. grp_close];
            var next_pi = grp_close + 1;
            var sep: ?MToken = null;
            if (next_pi < pat.len and !isRepOp(pat[next_pi].tag)) {
                sep = pat[next_pi];
                next_pi += 1;
            }
            if (next_pi >= pat.len or !isRepOp(pat[next_pi].tag)) return null;
            const rep_op = pat[next_pi].tag;
            next_pi += 1;

            // Keep a fresh trailing tt repetition borrowed until indexed.
            if (sep == null and next_pi == pat.len and rep_op != .question and
                sub_pat.len == 4 and sub_pat[0].tag == .dollar and sub_pat[2].tag == .colon and
                std.mem.eql(u8, sub_pat[3].text, "tt") and bindings.get(sub_pat[1].text) == null)
            {
                if (rep_op == .plus and ii >= input.len) return null;
                try bindings.setRawTtSlice(a, sub_pat[1].text, input[ii..]);
                ii = input.len;
                pi = next_pi;
                continue;
            }

            // Register empty repeated vars for zero-match `*` / `?`.
            try registerPatternVars(a, sub_pat, bindings);

            var count: usize = 0;
            const max_reps: usize = if (rep_op == .question) 1 else std.math.maxInt(usize);
            const rest_pat = pat[next_pi..];

            while (count < max_reps) {
                // If `*` or `?` or already >= 1 for `+`, check if remaining pattern matches right here
                // when next token clearly starts the rest_pat (non-greedy fallback for ambiguous tails like `$( $t:tt )* else { ... }`).
                if (rest_pat.len > 0 and (rep_op != .plus or count >= 1)) {
                    if (isNextLiteralMatch(rest_pat, input, ii)) {
                        var probe_bindings = try cloneBindings(a, bindings);
                        if (try matchRange(a, rest_pat, 0, input, ii, &probe_bindings)) |final_end| {
                            if (final_end == input.len) {
                                bindings.* = probe_bindings;
                                return final_end;
                            }
                        }
                    }
                }

                var iter_start = ii;
                if (count > 0) {
                    if (sep) |s| {
                        if (iter_start >= input.len or !tokEql(input[iter_start], s)) break;
                        iter_start += 1;
                    }
                }
                if (iter_start >= input.len) break;

                ii = try matchRepItem(a, sub_pat, input, iter_start, sep, rest_pat, bindings) orelse break;
                count += 1;
            }

            if (rep_op == .plus and count == 0) return null;
            pi = next_pi;
            continue;
        }

        // Capture `$name:frag`
        if (pat[pi].tag == .dollar and pi + 3 < pat.len and pat[pi + 2].tag == .colon) {
            const var_name = pat[pi + 1].text;
            const frag = pat[pi + 3].text;
            // A following metavariable or repetition has no literal dollar in
            // the input. Let fragment boundaries stop at either the optional
            // suffix or the enclosing separator, as in $($t:ty $(=> $u:ty)?),*.
            const follow: ?MToken = if (pi + 4 < pat.len and pat[pi + 4].tag != .dollar) pat[pi + 4] else null;
            const cap_end = captureFragment(input, ii, frag, follow) orelse return null;
            try bindings.setSingle(a, var_name, input[ii..cap_end], std.mem.eql(u8, frag, "expr"));
            ii = cap_end;
            pi += 4;
            continue;
        }

        // Nested delimiter group `( ... )`, `[ ... ]`, `{ ... }` in pattern: match matching delimited group in input!
        if (isOpenDelim(pat[pi].tag)) {
            if (ii >= input.len or input[ii].tag != pat[pi].tag) return null;
            const pat_close = findMatchingDelim(pat, pi) orelse return null;
            const inp_close = findMatchingDelim(input, ii) orelse return null;
            const sub_end = try matchRange(a, pat[pi + 1 .. pat_close], 0, input[ii + 1 .. inp_close], 0, bindings);
            if (sub_end == null or sub_end.? != (inp_close - (ii + 1))) return null;
            pi = pat_close + 1;
            ii = inp_close + 1;
            continue;
        }

        // Literal token match.
        if (ii >= input.len or !tokEql(pat[pi], input[ii])) return null;
        pi += 1;
        ii += 1;
    }

    return ii;
}

fn matchRepItem(
    a: Allocator,
    sub_pat: []const MToken,
    input: []const MToken,
    i_start: usize,
    sep: ?MToken,
    rest_pat: []const MToken,
    bindings: *Bindings,
) Allocator.Error!?usize {
    // If sub_pat is a single capture `$x:frag`, supply the repetition separator or rest_pat[0] as follow token!
    if (sub_pat.len == 4 and sub_pat[0].tag == .dollar and sub_pat[2].tag == .colon) {
        const follow: ?MToken = sep orelse (if (rest_pat.len > 0 and rest_pat[0].tag != .dollar) rest_pat[0] else null);
        const frag = sub_pat[3].text;
        const repeated_type = sep == null and (std.mem.eql(u8, frag, "ty") or std.mem.eql(u8, frag, "path"));
        const cap_end = scanFragment(input, i_start, frag, follow, repeated_type) orelse return null;
        if (cap_end == i_start) return null;
        try bindings.appendRepeatedValue(a, sub_pat[1].text, .{ .tokens = .{
            .slice = input[i_start..cap_end],
            .group_expr = std.mem.eql(u8, sub_pat[3].text, "expr"),
        } });
        return cap_end;
    }
    // Composite patterns must finish matching before committing nested captures.
    var iter_bindings = Bindings{};
    const end = try matchRange(a, sub_pat, 0, input, i_start, &iter_bindings) orelse return null;
    if (end == i_start and sub_pat.len > 0) return null;
    for ([_][]const Binding{ iter_bindings.inline_entries[0..iter_bindings.inline_len], iter_bindings.overflow.items }) |entries| for (entries) |entry| {
        try bindings.appendRepeatedValue(a, entry.name, entry.val);
    };
    return end;
}

fn captureFragment(input: []const MToken, start: usize, frag: []const u8, follow: ?MToken) ?usize {
    return scanFragment(input, start, frag, follow, false);
}

fn scanFragment(input: []const MToken, start: usize, frag: []const u8, follow: ?MToken, repeated_type: bool) ?usize {
    if (start >= input.len) return null;
    const Fragment = enum { ident, lifetime, literal, block, tt, vis, item, meta, expr, ty, pat, path, stmt };
    const fragments = std.StaticStringMap(Fragment).initComptime(.{
        .{ "ident", .ident },
        .{ "lifetime", .lifetime },
        .{ "literal", .literal },
        .{ "block", .block },
        .{ "tt", .tt },
        .{ "vis", .vis },
        .{ "item", .item },
        .{ "meta", .meta },
        .{ "expr", .expr },
        .{ "ty", .ty },
        .{ "pat", .pat },
        .{ "path", .path },
        .{ "stmt", .stmt },
    });
    const kind = fragments.get(frag) orelse {
        @branchHint(.unlikely);
        return start + 1;
    };
    if (input[start].tag == .kw_mut and kind == .expr) return null;
    switch (kind) {
        .ident => {
            if (input[start].tag.isAnyKeywordOrIdent()) return start + 1;
            return null;
        },
        .lifetime => {
            if (input[start].tag == .lifetime) return start + 1;
            return null;
        },
        .literal => {
            var i = start;
            if (input[i].tag == .minus and i + 1 < input.len) i += 1;
            return switch (input[i].tag) {
                .int_lit, .float_lit, .char_lit, .byte_lit, .str_lit, .raw_str_lit, .byte_str_lit, .raw_byte_str_lit, .c_str_lit, .raw_c_str_lit, .kw_true, .kw_false => i + 1,
                else => null,
            };
        },
        .block => {
            if (input[start].tag != .l_brace) return null;
            return (findMatchingDelim(input, start) orelse return null) + 1;
        },
        .tt => {
            if (isOpenDelim(input[start].tag)) {
                return (findMatchingDelim(input, start) orelse return null) + 1;
            }
            return start + 1;
        },
        .vis => {
            if (input[start].tag != .kw_pub) return start;
            var i = start + 1;
            if (i < input.len and input[i].tag == .l_paren) {
                i = (findMatchingDelim(input, i) orelse return null) + 1;
            }
            return i;
        },
        .item => {
            const end = skipFollowingItem(input, start);
            if (end == start) return null;
            return end;
        },
        .meta, .expr, .ty, .pat, .path, .stmt => {
            const is_ty_like = kind == .ty or kind == .path;
            var angle_depth: u32 = 0;
            var i = start;
            if (kind == .expr) {
                // Parameter commas belong to the closure. Only a leading
                // pipe opens parameters, so binary OR stays in the body.
                var head = start;
                if (input[head].tag == .kw_async) head += 1;
                if (head < input.len and input[head].tag == .kw_move) head += 1;
                if (head < input.len and input[head].tag == .pipe) {
                    i = head + 1;
                    while (i < input.len and input[i].tag != .pipe) : (i += 1) {
                        if (isOpenDelim(input[i].tag)) i = findMatchingDelim(input, i) orelse return null;
                    }
                    if (i + 1 >= input.len) return null;
                    i += 1;
                }
            }
            while (i < input.len) {
                if (angle_depth == 0) {
                    if (follow) |f| {
                        if (i > start and tokEql(input[i], f)) return i;
                    }
                    // In $ret:ty $body:block a brace starts the body.
                    if (is_ty_like and i > start and input[i].tag == .l_brace and input[i - 1].tag != .bang) return i;
                    // In `$($t:ty)*` there is no separator. A new type after a
                    // completed path or group starts the next capture. Keep path
                    // continuations, generic arguments and bounds together.
                    if (repeated_type and i > start) {
                        const prev = input[i - 1].tag;
                        const next = input[i].tag;
                        const complete = prev.isIdentLike() or prev == .kw_Self or prev == .gt or prev == .shr or isCloseDelim(prev);
                        if (complete and (next.isIdentLike() or next == .kw_Self or next == .amp or next == .star or next == .l_bracket or
                            (next == .l_paren and !prev.isIdentLike()))) return i;
                    }
                }
                if (isOpenDelim(input[i].tag)) {
                    i = (findMatchingDelim(input, i) orelse return null) + 1;
                    if (kind == .meta and follow == null) return i;
                    continue;
                }
                if (isCloseDelim(input[i].tag)) break;
                if (is_ty_like or (i > start and input[i - 1].tag == .colon_colon)) {
                    if (input[i].tag == .lt) {
                        angle_depth += 1;
                        i += 1;
                        continue;
                    }
                }
                if (angle_depth > 0) {
                    if (input[i].tag == .lt) {
                        angle_depth += 1;
                    } else if (input[i].tag == .gt) {
                        angle_depth -= 1;
                    } else if (input[i].tag == .shr) {
                        angle_depth = if (angle_depth >= 2) angle_depth - 2 else 0;
                    }
                    i += 1;
                    continue;
                }
                if (follow == null and (input[i].tag == .comma or input[i].tag == .semi or input[i].tag == .fat_arrow)) {
                    if (i > start) return i;
                }
                i += 1;
            }
            return if (i > start) i else null;
        },
    }
}

fn resolveBinding(a: Allocator, val: *BindingValue, indices: []const usize) Allocator.Error!?*BindingValue {
    var cur = val;
    for (indices) |idx| {
        try cur.materialize(a);
        switch (cur.*) {
            .raw_tt_slice => unreachable,
            .tokens => return cur, // outer non-repeated capture remains accessible inside repetition
            .list => |*lst| {
                if (idx >= lst.items.len) return null;
                cur = &lst.items[idx];
            },
        }
    }
    return cur;
}

fn substInto(
    a: Allocator,
    tmpl: []const MToken,
    bindings: *Bindings,
    indices: []const usize,
    rep_stack: *[16]usize,
    hygiene: HygieneId,
    out: *std.ArrayListUnmanaged(MToken),
) ExpandError!void {
    var i: usize = 0;
    while (i < tmpl.len) {
        // Stamp literal runs together, reserving once per run.
        if (tmpl[i].tag != .dollar) {
            const start = i;
            while (i < tmpl.len and tmpl[i].tag != .dollar) i += 1;
            try out.ensureUnusedCapacity(a, i - start);
            for (tmpl[start..i]) |literal| {
                var tok = literal;
                if (tok.hygiene == 0) tok.hygiene = hygiene;
                out.appendAssumeCapacity(tok);
            }
            continue;
        }
        // ignore still drives findRepCount through its nested capture.
        if (i + 5 < tmpl.len and tmpl[i].tag == .dollar and tmpl[i + 1].tag == .l_brace and tmpl[i + 3].tag == .l_paren) {
            const op = tmpl[i + 2].text;
            if (std.mem.eql(u8, op, "count") and i + 7 < tmpl.len and tmpl[i + 4].tag == .dollar and tmpl[i + 6].tag == .r_paren and tmpl[i + 7].tag == .r_brace) {
                const binding = bindings.get(tmpl[i + 5].text) orelse return error.NoMatchingRule;
                const value = try resolveBinding(a, binding, indices) orelse return error.NoMatchingRule;
                try value.materialize(a);
                if (value.* != .list) return error.NoMatchingRule;
                const text = try std.fmt.allocPrint(a, "{d}", .{value.list.items.len});
                try out.append(a, .{ .tag = .int_lit, .text = text, .hygiene = hygiene });
                i += 8;
                continue;
            }
            if (std.mem.eql(u8, op, "index") and tmpl[i + 4].tag == .r_paren and tmpl[i + 5].tag == .r_brace) {
                if (indices.len == 0) return error.NoMatchingRule;
                const text = try std.fmt.allocPrint(a, "{d}", .{indices[indices.len - 1]});
                try out.append(a, .{ .tag = .int_lit, .text = text, .hygiene = hygiene });
                i += 6;
                continue;
            }
            if (std.mem.eql(u8, op, "ignore") and i + 7 < tmpl.len and tmpl[i + 4].tag == .dollar and tmpl[i + 6].tag == .r_paren and tmpl[i + 7].tag == .r_brace) {
                if (bindings.get(tmpl[i + 5].text) == null) return error.NoMatchingRule;
                i += 8;
                continue;
            }
        }
        // Repetition `$( ... ) sep? (* | + | ?)`
        if (tmpl[i].tag == .dollar and i + 1 < tmpl.len and tmpl[i + 1].tag == .l_paren) {
            const grp_close = findMatchingDelim(tmpl, i + 1) orelse return error.NoMatchingRule;
            const sub = tmpl[i + 2 .. grp_close];
            var next_i = grp_close + 1;
            var sep: ?MToken = null;
            if (next_i < tmpl.len and !isRepOp(tmpl[next_i].tag)) {
                sep = tmpl[next_i];
                next_i += 1;
            }
            if (next_i < tmpl.len and isRepOp(tmpl[next_i].tag)) next_i += 1;

            if (indices.len < rep_stack.len and sep == null and sub.len == 2 and
                sub[0].tag == .dollar and sub[1].tag.isAnyKeywordOrIdent())
            {
                if (bindings.get(sub[1].text)) |root| {
                    if (try resolveBinding(a, root, indices)) |value| {
                        if (value.* == .raw_tt_slice) {
                            try out.appendSlice(a, value.raw_tt_slice);
                            i = next_i;
                            continue;
                        }
                    }
                }
            }
            const rep_count = try findRepCount(a, sub, bindings, indices);
            const depth = indices.len;
            if (depth < rep_stack.len) {
                for (0..rep_count) |idx| {
                    if (idx > 0) {
                        if (sep) |s| try out.append(a, s);
                    }
                    rep_stack[depth] = idx;
                    try substInto(a, sub, bindings, rep_stack[0 .. depth + 1], rep_stack, hygiene, out);
                }
            }
            i = next_i;
            continue;
        }

        // ${concat(...)} creates one identifier in the expansion's hygiene.
        if (i + 3 < tmpl.len and tmpl[i].tag == .dollar and tmpl[i + 1].tag == .l_brace and
            std.mem.eql(u8, tmpl[i + 2].text, "concat") and tmpl[i + 3].tag == .l_paren)
        {
            const close = findMatchingDelim(tmpl, i + 3) orelse return error.NoMatchingRule;
            if (close + 1 >= tmpl.len or tmpl[close + 1].tag != .r_brace) return error.NoMatchingRule;
            var name: std.ArrayListUnmanaged(u8) = .empty;
            var j = i + 4;
            while (j < close) {
                var part = tmpl[j];
                if (part.tag == .dollar) {
                    j += 1;
                    if (j == close) return error.NoMatchingRule;
                    const binding = bindings.get(tmpl[j].text) orelse return error.NoMatchingRule;
                    const value = try resolveBinding(a, binding, indices) orelse return error.NoMatchingRule;
                    if (value.* != .tokens or value.tokens.slice.len != 1) return error.NoMatchingRule;
                    part = value.tokens.slice[0];
                }
                if (part.tag == .str_lit or part.tag == .raw_str_lit) {
                    try name.appendSlice(a, try decodeStringToken(a, part));
                } else if (part.tag.isAnyKeywordOrIdent() or part.tag == .int_lit) {
                    try name.appendSlice(a, if (part.tag == .raw_ident) part.text[2..] else part.text);
                } else return error.InvalidLiteral;
                j += 1;
                if (j == close) break;
                if (tmpl[j].tag != .comma) return error.NoMatchingRule;
                j += 1;
            }
            const joined = try lexToMTokens(a, name.items, hygiene);
            if (joined.len != 1 or !joined[0].tag.isAnyKeywordOrIdent() or joined[0].text.len != name.items.len) return error.InvalidLiteral;
            try out.append(a, joined[0]);
            i = close + 2;
            continue;
        }

        // Variable substitution `$name`.
        if (tmpl[i].tag == .dollar and i + 1 < tmpl.len and tmpl[i + 1].tag.isAnyKeywordOrIdent()) {
            const var_name = tmpl[i + 1].text;
            if (bindings.get(var_name)) |root_val| {
                if (try resolveBinding(a, root_val, indices)) |resolved| {
                    switch (resolved.*) {
                        .tokens => |t| {
                            const wrap = t.group_expr and t.slice.len > 1 and
                                !(t.slice[0].tag == .l_paren and findMatchingDelim(t.slice, 0) == t.slice.len - 1);
                            if (wrap) try out.append(a, .{ .tag = .l_paren, .text = "(", .hygiene = hygiene });
                            try out.appendSlice(a, t.slice);
                            if (wrap) try out.append(a, .{ .tag = .r_paren, .text = ")", .hygiene = hygiene });
                        },
                        .list, .raw_tt_slice => {},
                    }
                }
                i += 2;
                continue;
            }
        }

        var tok = tmpl[i];
        // Stamp newly introduced template tokens with the expansion site's hygiene ID.
        if (tok.hygiene == 0) tok.hygiene = hygiene;
        try out.append(a, tok);
        i += 1;
    }
}

fn findRepCount(a: Allocator, sub: []const MToken, bindings: *Bindings, indices: []const usize) Allocator.Error!usize {
    var i: usize = 0;
    while (i < sub.len) : (i += 1) {
        if (sub[i].tag == .dollar and i + 1 < sub.len and sub[i + 1].tag.isAnyKeywordOrIdent()) {
            if (bindings.get(sub[i + 1].text)) |root_val| {
                if (try resolveBinding(a, root_val, indices)) |resolved| {
                    try resolved.materialize(a);
                    if (resolved.* == .list) return resolved.list.items.len;
                }
            }
        }
    }
    return 0;
}

fn registerPatternVars(a: Allocator, pat: []const MToken, bindings: *Bindings) Allocator.Error!void {
    var i: usize = 0;
    while (i < pat.len) : (i += 1) {
        if (pat[i].tag == .dollar and i + 3 < pat.len and pat[i + 2].tag == .colon) {
            try bindings.ensureRepeatedExists(a, pat[i + 1].text);
            i += 3;
        }
    }
}

fn cloneBindingValue(a: Allocator, v: BindingValue) Allocator.Error!BindingValue {
    return switch (v) {
        .tokens, .raw_tt_slice => v,
        .list => |lst| blk: {
            var copy: std.ArrayListUnmanaged(BindingValue) = .empty;
            try copy.ensureTotalCapacity(a, lst.items.len);
            for (lst.items) |item| {
                copy.appendAssumeCapacity(try cloneBindingValue(a, item));
            }
            break :blk .{ .list = copy };
        },
    };
}

fn cloneBindings(a: Allocator, src: *const Bindings) Allocator.Error!Bindings {
    var dst = Bindings{};
    for ([_][]const Binding{ src.inline_entries[0..src.inline_len], src.overflow.items }) |entries| for (entries) |e| {
        try dst.insert(a, .{
            .name = e.name,
            .val = try cloneBindingValue(a, e.val),
        });
    };
    return dst;
}

// ============================================================================
// Helpers
// ============================================================================

fn lexToMTokens(a: Allocator, src: []const u8, hygiene: HygieneId) Allocator.Error![]const MToken {
    var lexed = try lexer.lex(a, src);
    defer lexed.deinit(a);
    return toMTokens(a, src, &lexed.tokens, hygiene);
}

fn toMTokens(a: Allocator, src: []const u8, tokens: *const lexer.TokenList, hygiene: HygieneId) Allocator.Error![]const MToken {
    const n = if (tokens.len > 0) tokens.len - 1 else 0; // exclude .eof
    return tokenRange(a, src, tokens, hygiene, 0, n);
}

fn tokenRange(a: Allocator, src: []const u8, tokens: *const lexer.TokenList, hygiene: HygieneId, start: usize, end: usize) Allocator.Error![]const MToken {
    const out = try a.alloc(MToken, end - start);
    const tags = tokens.items(.tag);
    const starts = tokens.items(.start);
    const lens = tokens.items(.len);
    var scanned: usize = 0;
    var line: u32 = 1;
    var column: u32 = 1;
    for (start..end) |i| {
        const word = src[starts[i] .. starts[i] + lens[i]];
        const is_line = std.mem.eql(u8, word, "line");
        if (is_line or std.mem.eql(u8, word, "column")) {
            // Count Unicode scalars in the original source, including trivia.
            const gap = src[scanned..starts[i]];
            const tail = if (std.mem.findScalarLast(u8, gap, '\n')) |last| blk: {
                line += @intCast(std.mem.countScalar(u8, gap, '\n'));
                column = 1;
                break :blk gap[last + 1 ..];
            } else gap;
            for (tail) |byte| column += @intFromBool(byte & 0xc0 != 0x80);
            scanned = starts[i];
        }
        out[i - start] = .{
            .tag = tags[i],
            .text = word,
            .location = if (is_line) line else column,
            .hygiene = hygiene,
        };
    }
    return out;
}

fn renderTokens(gpa: Allocator, toks: []const MToken) Allocator.Error![]u8 {
    return renderRuns(gpa, &.{toks});
}

fn renderRuns(gpa: Allocator, runs: []const []const MToken) Allocator.Error![]u8 {
    var prev: ?TokenTag = null;
    var total: usize = 0;
    for (runs) |run| for (run) |tok| {
        total += tok.text.len + @intFromBool(prev != null and needsSpaceBetween(prev.?, tok.tag));
        prev = tok.tag;
    };
    const buf = try gpa.alloc(u8, total);
    var pos: usize = 0;
    prev = null;
    for (runs) |run| for (run) |tok| {
        if (prev != null and needsSpaceBetween(prev.?, tok.tag)) {
            buf[pos] = ' ';
            pos += 1;
        }
        @memcpy(buf[pos..][0..tok.text.len], tok.text);
        pos += tok.text.len;
        prev = tok.tag;
    };
    return buf;
}

fn needsSpaceBetween(prev: TokenTag, next: TokenTag) bool {
    if ((prev == .bang and next == .eq) or (prev == .colon and next == .colon_colon)) return true;
    if (next == .comma or next == .semi or next == .r_paren or next == .r_bracket or next == .colon_colon or next == .dot or next == .question) return false;
    if (prev == .l_paren or prev == .l_bracket or prev == .colon_colon or prev == .dot or prev == .pound or prev == .bang) return false;
    if (next == .l_paren and (prev.isIdentLike() or prev == .kw_pub)) return false;
    return true;
}

fn quoteAsRustString(a: Allocator, raw: []const u8) Allocator.Error![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    errdefer out.deinit(a);
    try out.append(a, '"');
    const hex = "0123456789abcdef";
    for (raw) |c| {
        switch (c) {
            '"' => try out.appendSlice(a, "\\\""),
            '\\' => try out.appendSlice(a, "\\\\"),
            '\n' => try out.appendSlice(a, "\\n"),
            '\r' => try out.appendSlice(a, "\\r"),
            '\t' => try out.appendSlice(a, "\\t"),
            else => if (c < 0x20 or c == 0x7f) {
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

fn quoteAsRustByteString(a: Allocator, raw: []const u8) Allocator.Error![]u8 {
    var out: std.ArrayListUnmanaged(u8) = .empty;
    try out.ensureTotalCapacity(a, raw.len + 3);
    try out.appendSlice(a, "b\"");
    const hex = "0123456789abcdef";
    for (raw) |c| {
        if (c == '"') {
            try out.appendSlice(a, "\\\"");
        } else if (c == '\\') {
            try out.appendSlice(a, "\\\\");
        } else if (c == '\n') {
            try out.appendSlice(a, "\\n");
        } else if (c == '\r') {
            try out.appendSlice(a, "\\r");
        } else if (c == '\t') {
            try out.appendSlice(a, "\\t");
        } else if (c >= 0x20 and c <= 0x7e) {
            try out.append(a, c);
        } else {
            try out.appendSlice(a, "\\x");
            try out.append(a, hex[c >> 4]);
            try out.append(a, hex[c & 0xf]);
        }
    }
    try out.append(a, '"');
    return try out.toOwnedSlice(a);
}

fn readIncludedFile(a: Allocator, opts: ExpandOptions, rel_path: []const u8) ?[]u8 {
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

pub inline fn isOpenDelim(tag: TokenTag) bool {
    return tag == .l_paren or tag == .l_bracket or tag == .l_brace;
}

inline fn isCloseDelim(tag: TokenTag) bool {
    return tag == .r_paren or tag == .r_bracket or tag == .r_brace;
}

inline fn matchingClose(open: TokenTag) TokenTag {
    return switch (open) {
        .l_paren => .r_paren,
        .l_bracket => .r_bracket,
        .l_brace => .r_brace,
        else => .eof,
    };
}

fn findMatchingDelim(toks: []const MToken, open_idx: usize) ?usize {
    if (open_idx >= toks.len or !isOpenDelim(toks[open_idx].tag)) return null;
    const open = toks[open_idx].tag;
    const close = matchingClose(open);
    var depth: u32 = 1;
    var i = open_idx + 1;
    while (i < toks.len and depth > 0) : (i += 1) {
        if (toks[i].tag == .eof) return null;
        if (toks[i].tag == open) {
            depth += 1;
        } else if (toks[i].tag == close) {
            depth -= 1;
            if (depth == 0) return i;
        }
    }
    return null;
}

inline fn isRepOp(tag: TokenTag) bool {
    return tag == .star or tag == .plus or tag == .question;
}

inline fn tokEql(a: MToken, b: MToken) bool {
    return a.tag == b.tag and std.mem.eql(u8, a.text, b.text);
}

inline fn isNextLiteralMatch(rest: []const MToken, input: []const MToken, ii: usize) bool {
    if (rest[0].tag == .dollar or ii >= input.len or !tokEql(rest[0], input[ii])) return false;
    if (isOpenDelim(rest[0].tag)) return true;
    for (rest[1..], 1..) |tok, offset| {
        if (tok.tag == .dollar or isOpenDelim(tok.tag)) break;
        if (offset >= input.len - ii or !tokEql(tok, input[ii + offset])) return false;
    }
    return true;
}

fn appendUniqueStr(a: Allocator, list: *std.ArrayListUnmanaged([]const u8), item: []const u8) Allocator.Error!void {
    for (list.items) |existing| {
        if (std.mem.eql(u8, existing, item)) return;
    }
    try list.append(a, item);
}

fn isKnownPureBuiltin(name: []const u8) bool {
    const Kind = enum { cpu_feature, cfg, concat, stringify, option_env, env, include_str, include_bytes, line, column, file, module_path, compile_error, format_args, assert, assert_eq, assert_ne, debug_assert, panic, unreachable_macro, todo, unimplemented, vec, format, println, eprintln, write, writeln };
    const names = std.StaticStringMap(Kind).initComptime(.{
        .{ "is_x86_feature_detected", .cpu_feature },
        .{ "is_aarch64_feature_detected", .cpu_feature },
        .{ "is_arm_feature_detected", .cpu_feature },
        .{ "cfg", .cfg },
        .{ "concat", .concat },
        .{ "stringify", .stringify },
        .{ "option_env", .option_env },
        .{ "env", .env },
        .{ "include_str", .include_str },
        .{ "include_bytes", .include_bytes },
        .{ "line", .line },
        .{ "column", .column },
        .{ "file", .file },
        .{ "module_path", .module_path },
        .{ "compile_error", .compile_error },
        .{ "format_args", .format_args },
        .{ "assert", .assert },
        .{ "assert_eq", .assert_eq },
        .{ "assert_ne", .assert_ne },
        .{ "debug_assert", .debug_assert },
        .{ "panic", .panic },
        .{ "unreachable", .unreachable_macro },
        .{ "todo", .todo },
        .{ "unimplemented", .unimplemented },
        .{ "vec", .vec },
        .{ "format", .format },
        .{ "println", .println },
        .{ "eprintln", .eprintln },
        .{ "write", .write },
        .{ "writeln", .writeln },
    });
    return switch (names.get(name) orelse return false) {
        .cpu_feature, .cfg, .concat, .stringify, .option_env, .env, .include_str, .include_bytes, .line, .column, .file, .module_path, .compile_error, .format_args, .assert, .assert_eq, .assert_ne, .debug_assert, .panic, .unreachable_macro, .todo, .unimplemented, .vec, .format, .println, .eprintln, .write, .writeln => true,
    };
}

test "pending include path preserves the invocation and sibling modules" {
    const gpa = std.testing.allocator;
    const expanded = try MacroEngine.expandSource(gpa, "#[macro_use] mod defs; declare!();", &.{}, .{
        .virtual_files = &.{.{ .path = "defs.rs", .content =
        \\macro_rules! declare { () => {
        \\    pub mod generated;
        \\    include!(concat!(env!("OUT_DIR"), "/private.rs"));
        \\} }
        }},
    }) orelse return error.ExpectedExpansion;
    defer gpa.free(expanded);
    try std.testing.expect(std.mem.indexOf(u8, expanded, "pub mod generated;") != null);
    try std.testing.expect(std.mem.indexOf(u8, expanded, "include") != null);
    try std.testing.expect(std.mem.indexOf(u8, expanded, "OUT_DIR") != null);
}

test "source builtins preserve original positions and quote paths" {
    const gpa = std.testing.allocator;
    const src = "core::file!(); std::module_path!();\n/*é*/ column!(); line!();";
    const result = try MacroEngine.expandSource(gpa, src, &.{}, .{
        .file_path = "a\\b.rs",
        .module_path = "a::b",
    }) orelse return error.ExpectedExpansion;
    defer gpa.free(result);
    try std.testing.expectEqualStrings("\"a\\\\b.rs\"; \"a::b\"; 7; 2;", result);
}

test "compile_error is reached only in active expansions" {
    const gpa = std.testing.allocator;
    const src =
        \\macro_rules! cfg_if { ($($t:tt)*) => {}; }
        \\macro_rules! fail { () => { compile_error!("unused") } }
        \\#[cfg(false)] fn f<T: Into<Vec<u8>>>() -> Result<T, ()> where T: A, T: B { fail!(); }
        \\cfg_if! { if #[cfg(any())] { compile_error!("off"); } else { line!() } }
    ;
    const result = try MacroEngine.expandSource(gpa, src, &.{}, .{}) orelse return error.ExpectedExpansion;
    defer gpa.free(result);
    try std.testing.expect(std.mem.endsWith(u8, result, "4"));
    inline for (.{ "compile_error!(\"msg\")", "core::compile_error!(concat!(\"a\", \"b\"))", src ++ "\nfail!();" }) |active|
        try std.testing.expectError(error.CompileError, MacroEngine.expandSource(gpa, active, &.{}, .{}));
}

test "generic item boundaries and missing delimiters" {
    var engine = MacroEngine.init(std.testing.allocator);
    defer engine.deinit();
    inline for (.{
        "struct Foo<A, B> { x: A, y: B }",
        "struct Bar<A, B>(A, B);",
        "impl<A, B> Trait<A> for Foo<A, B> {}",
        "type T<A, B> = Result<Vec<A>, B>;",
        "fn f<T: Into<Vec<u8>>>() -> Result<T, ()> where T: A, T: B {}",
    }) |item| {
        const tokens = try lexToMTokens(engine.alloc(), item ++ " next", 0);
        try std.testing.expectEqual(tokens.len - 1, skipFollowingItem(tokens, 0));
    }
    try std.testing.expect(findMatchingDelim(&.{}, 0) == null);
    try std.testing.expectError(error.NoMatchingRule, MacroEngine.expandSource(std.testing.allocator, "line!(", &.{}, .{}));
}

test "front integration transcribed declarations share block scope" {
    const a = std.testing.allocator;
    const result = try MacroEngine.expandSource(a,
        \\macro_rules! install { () => {
        \\    macro_rules! emit { () => { struct Local; static COUNT: i32 = 42; } }
        \\    emit!();
        \\} }
        \\fn f() { install!(); emit!(); }
        \\fn g() { emit!(); }
    , &.{}, .{}) orelse return error.ExpectedExpansion;
    defer a.free(result);
    try std.testing.expectEqual(4, std.mem.count(u8, result, "COUNT"));
}

test "front integration shorthand macro" {
    const a = std.testing.allocator;
    const result = try MacroEngine.expandSource(a,
        \\macro define($name:ident, $ret:ty $body:block) { fn $name() -> $ret $body }
        \\fn f() { define!(answer, u32 { 42 }); }
    , &.{}, .{}) orelse return error.ExpectedExpansion;
    defer a.free(result);
    try std.testing.expect(std.mem.indexOf(u8, result, "fn answer") != null);
}

test "front integration included macro accepts closure parameter commas" {
    const a = std.testing.allocator;
    const result = try MacroEngine.expandSource(a,
        \\macro_rules! apply { ($op:expr, $x:expr) => { const VALUE: u8 = $x; } }
        \\include!("calls.rs");
    , &.{}, .{ .virtual_files = &.{.{ .path = "calls.rs", .content = "apply!(move |a: u8, b: u8| a | b, 1);" }} }) orelse return error.ExpectedExpansion;
    defer a.free(result);
    try std.testing.expect(std.mem.indexOf(u8, result, "VALUE : u8 = 1;") != null);
}

test "front integration empty nested invocation leaves no attributed semicolon" {
    const a = std.testing.allocator;
    const result = try MacroEngine.expandSource(a,
        \\macro_rules! erase { () => {} }
        \\macro_rules! emit { () => { erase!(); struct Kept; } }
        \\#[cfg(all())] emit!();
    , &.{}, .{}) orelse return error.ExpectedExpansion;
    defer a.free(result);
    var lexed = try lexer.lex(a, result);
    defer lexed.deinit(a);
    var ast = try @import("parser.zig").parse(a, result, &lexed.tokens);
    defer ast.deinit(a);
    try std.testing.expectEqual(0, ast.summary.error_count);
    try std.testing.expectEqual(3, ast.rootItems().len);
}

test "front integration nested concat consumes grouped expr literals" {
    const a = std.testing.allocator;
    const result = try MacroEngine.expandSource(a,
        \\macro_rules! symbol { ($ty:expr) => { concat!("_RMC0", $ty, "E") } }
        \\symbol!(concat!("TT", "p", "B3_"));
    , &.{}, .{}) orelse return error.ExpectedExpansion;
    defer a.free(result);
    try std.testing.expect(std.mem.endsWith(u8, result, "\"_RMC0TTpB3_E\";"));
}
