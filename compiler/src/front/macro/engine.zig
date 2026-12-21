const std = @import("std");
const Allocator = std.mem.Allocator;
const lexer = @import("../lexer.zig");
const MacroDef = @import("mod.zig").MacroDef;
const TextualEffect = @import("mod.zig").TextualEffect;
const MacroRule = @import("mod.zig").MacroRule;
const ExpandOptions = @import("mod.zig").ExpandOptions;
const ExpandError = @import("mod.zig").ExpandError;
const HygieneId = @import("token.zig").HygieneId;
const MToken = @import("token.zig").MToken;
const isOpenDelim = @import("token.zig").isOpenDelim;
const tokEql = @import("token.zig").tokEql;
const matchingClose = @import("token.zig").matchingClose;
const findMatchingDelim = @import("token.zig").findMatchingDelim;
const lexToMTokens = @import("token.zig").lexToMTokens;
const tokenRange = @import("token.zig").tokenRange;
const token = @import("token.zig");
const CfgEnv = @import("cfg.zig").CfgEnv;
const Bindings = @import("match.zig").Bindings;
const matchPattern = @import("match.zig").matchPattern;
const substInto = @import("transcribe.zig").substInto;
const Budget = @import("budget.zig").Budget;
const isKnownPureBuiltin = @import("builtins.zig").isKnownPureBuiltin;
const isQualifiedBuiltin = @import("builtins.zig").isQualifiedBuiltin;
const builtins = @import("builtins.zig").builtins;
const source = @import("source.zig");
const builtin_ops = @import("builtins.zig");
pub const MacroEngine = struct {
    pub const Expansion = enum { none, local, include };

    pub const expandSource = source.expandSource;
    pub const expandLexed = source.expandLexed;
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
    budget: Budget = undefined,
    defs: std.ArrayListUnmanaged(MacroDef) = .empty,
    latest: std.StringHashMapUnmanaged(usize) = .empty,
    shadows: std.ArrayListUnmanaged(struct { name: []const u8, previous: ?usize }) = .empty,
    effects: std.ArrayListUnmanaged(TextualEffect) = .empty,
    edition: @import("../edition.zig").Edition = .rust2024,
    input_origins: @import("../edition.zig").Origins = .{},
    next_hygiene: HygieneId = 1,

    pub fn init(gpa: Allocator) MacroEngine {
        return .{ .arena = std.heap.ArenaAllocator.init(gpa) };
    }

    pub fn deinit(self: *MacroEngine) void {
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn alloc(self: *MacroEngine) Allocator {
        return self.arena.allocator();
    }

    pub fn pushDef(self: *MacroEngine, def: MacroDef) Allocator.Error!void {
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

    pub fn shrinkDefs(self: *MacroEngine, mark: usize) void {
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
        const toks = try lexToMTokens(a, owned_src, .{ .edition = self.edition });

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
                        if (!source.builtinDeclaration(toks, i)) {
                            try self.registerRules(name, .{ .stable = body_toks }, .rules);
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
            const decl = try tokenRange(self.alloc(), src, tokens, .{ .edition = self.edition, .origins = self.input_origins }, name, limit);
            const close = findMatchingDelim(decl, 1) orelse return error.NoMatchingRule;
            if (close + 1 >= decl.len or decl[close + 1].tag != .l_brace or decl[decl.len - 1].tag != .r_brace) return error.NoMatchingRule;
            return self.registerRules(decl[0].text, .{ .stable = decl[1..] }, .shorthand);
        }
        if (tags[limit - 1] != matchingClose(tags[name + 1])) return error.NoMatchingRule;
        const decl = try tokenRange(self.alloc(), src, tokens, .{ .edition = self.edition, .origins = self.input_origins }, name, limit - 1);
        try self.registerRules(decl[0].text, .{ .stable = decl[2..] }, .rules);
    }

    pub const RuleBody = union(enum) {
        stable: []const MToken,
        frame: []const MToken,
    };

    pub fn registerRules(self: *MacroEngine, name: []const u8, input: RuleBody, syntax: enum { rules, shorthand }) Allocator.Error!void {
        const a = self.alloc();
        // Generated declarations may outlive their producing invocation.
        const body = switch (input) {
            .stable => |tokens| tokens,
            .frame => |tokens| try a.dupe(MToken, tokens),
        };
        const shorthand = syntax == .shorthand;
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
        var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer scratch.deinit();
        const arg_toks = try lexToMTokens(scratch.allocator(), owned_args, .{ .edition = opts.edition, .origins = opts.input_origins });
        self.budget = Budget.init(a, opts);
        self.budget.output = scratch.allocator();
        defer self.budget.output = a;
        const expanded = try self.invoke(.{ .local = .{ .tag = .ident, .text = name, .edition = opts.edition } }, arg_toks, cfg_env, opts, 0);
        const filtered = try source.filterCfgItems(self, expanded, cfg_env);
        var track = token.Tracker{ .origins = opts.origins, .current = opts.edition };
        return token.renderRuns(out_gpa, &.{filtered}, &track);
    }

    pub const Target = union(enum) {
        local: MToken,
        qualified: struct { def: MacroDef, qualifier: []const u8 },
    };

    /// Only token headers escape a frame. Spelling lives in source or the
    /// engine arena, as do declarations needed by subsequent siblings.
    pub fn invoke(self: *MacroEngine, target: Target, args: []const MToken, cfg_env: *const CfgEnv, opts: ExpandOptions, depth: u32) ExpandError![]const MToken {
        const parent = self.budget.output;
        const site = self.budget.site;
        defer self.budget.site = site;
        const name = switch (target) {
            .local => |call| call.text,
            .qualified => |call| call.def.name,
        };
        try self.budget.enter(opts.file_path, name, depth);
        // The caller may itself be a bump arena. Use a reclaiming backing
        // allocator so sibling invocations do not retain previous frames.
        var frame = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer frame.deinit();
        self.budget.output = frame.allocator();
        defer self.budget.output = parent;
        const result = switch (target) {
            .qualified => |call| try self.expandRules(call.def, call.qualifier, args, cfg_env, opts, depth),
            .local => |call| blk: {
                if (builtins.get(name)) |kind| {
                    if (kind != .thread_local or self.findDefIndex(name) == null)
                        break :blk try builtin_ops.expand(self, kind, call, args, cfg_env, opts, depth);
                }
                const idx = self.findDefIndex(name) orelse return error.UnknownMacro;
                break :blk try self.expandRules(self.defs.items[idx], "crate", args, cfg_env, opts, depth);
            },
        };
        return parent.dupe(MToken, result);
    }
    fn expandRules(self: *MacroEngine, def: MacroDef, qualifier: []const u8, args: []const MToken, cfg_env: *const CfgEnv, opts: ExpandOptions, depth: u32) ExpandError![]const MToken {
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
            if (std.mem.eql(u8, cur_def.name, "cfg_if")) {
                if (try builtin_ops.expandCfgIf(self, cur_args, cfg_env, opts, cur_depth)) |body| return body;
            }
            const call_hygiene = self.nextHygiene();

            rules: for (cur_def.rules) |rule| {
                for (rule.pattern, 0..) |lit, k| {
                    if (lit.tag == .dollar or isOpenDelim(lit.tag)) break;
                    if (k >= cur_args.len or !tokEql(lit, cur_args[k])) continue :rules;
                }
                var scratch = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
                defer scratch.deinit();
                const a = scratch.allocator();
                var bindings = Bindings{};
                if (try matchPattern(a, rule.pattern, cur_args, &bindings)) {
                    var root: [1]MToken = undefined;
                    root[0] = .{ .tag = if (std.mem.eql(u8, cur_qualifier, "crate")) .kw_crate else .ident, .text = cur_qualifier, .edition = if (rule.template.len == 0) opts.edition else rule.template[0].edition };
                    try bindings.setSingle(a, "crate", &root, false);
                    const out = &buffers[write];
                    out.clearRetainingCapacity();

                    var rep_stack: [16]usize = undefined;
                    try substInto(&self.budget, a, rule.template, &bindings, rep_stack[0..0], &rep_stack, call_hygiene, out);
                    const raw_out = out.items;
                    // Filter disabled `#[cfg(...)]` branches BEFORE expanding nested macros inside them!
                    const single_call = raw_out.len >= 4 and raw_out[0].tag.isIdentLike() and raw_out[1].tag == .bang and isOpenDelim(raw_out[2].tag) and findMatchingDelim(raw_out, 2) == raw_out.len - 1;
                    // A complete call is an opaque token tree to the cfg filter.
                    const active_out = if (single_call) raw_out else try source.filterCfgItems(self, raw_out, cfg_env);
                    if (active_out.len >= 4 and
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
                                try self.budget.enter(opts.file_path, cur_def.name, cur_depth);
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

    pub fn expandStream(
        self: *MacroEngine,
        input: []const MToken,
        cfg_env: *const CfgEnv,
        opts: ExpandOptions,
        depth: u32,
    ) ExpandError![]const MToken {
        return self.expandActive(try source.filterCfgItems(self, input, cfg_env), cfg_env, opts, depth);
    }

    fn expandActive(self: *MacroEngine, toks: []const MToken, cfg_env: *const CfgEnv, opts: ExpandOptions, depth: u32) ExpandError![]const MToken {
        // A failed transcription must not leak partial declarations.
        const mark = self.defs.items.len;
        errdefer self.shrinkDefs(mark);
        // Transcribed tokens can declare macros and local items too.
        const runs = try source.expandItems(self, toks, cfg_env, opts, depth) orelse return toks;
        return std.mem.concat(self.budget.output, MToken, runs);
    }
    pub fn nextHygiene(self: *MacroEngine) HygieneId {
        const id = self.next_hygiene;
        self.next_hygiene += 1;
        return id;
    }
};
fn appendUniqueStr(a: Allocator, list: *std.ArrayListUnmanaged([]const u8), item: []const u8) Allocator.Error!void {
    for (list.items) |existing| {
        if (std.mem.eql(u8, existing, item)) return;
    }
    try list.append(a, item);
}

test "internal dispatch cannot be captured by an earlier public arm" {
    const gpa = std.testing.allocator;
    var engine = MacroEngine.init(gpa);
    defer engine.deinit();
    _ = try engine.registerFromSource(
        \\macro_rules! check {
        \\    ($a:expr, $b:expr, $($arg:tt)+) => { check!(@inner $a, $b, format_args!($($arg)+)) };
        \\    (@inner $a:expr, $b:expr, $msg:expr) => { done };
        \\}
        \\macro_rules! masks {
        \\    ($ty:ty, $($name:ident,)+) => { masks!(@one; $ty; $($name,)+) };
        \\    (@one; $ty:ty; $($name:ident,)+) => { $($name)* };
        \\}
        \\macro_rules! reduce {
        \\    ($a:expr, $b:expr, $($x:expr),+ => $f:path) => { many };
        \\    ($a:expr, $b:expr => $f:path) => { pair };
        \\}
    );
    // sharded-slab's debug_assert_eq_in_drop! places @inner last.
    const check = try engine.expandInvocation(gpa, "check", "a, b, msg", &.{}, .{ .max_calls = 2 });
    defer gpa.free(check);
    try std.testing.expectEqualStrings("done", check);
    const masks = try engine.expandInvocation(gpa, "masks", "u8, A, B,", &.{}, .{ .max_calls = 2 });
    defer gpa.free(masks);
    try std.testing.expectEqualStrings("A B", masks);
    const reduce = try engine.expandInvocation(gpa, "reduce", "a, b, c => min", &.{}, .{});
    defer gpa.free(reduce);
    try std.testing.expectEqualStrings("many", reduce);
}

test "unresolved outer call owns its input even inside a transcription" {
    const gpa = std.testing.allocator;
    var engine = MacroEngine.init(gpa);
    defer engine.deinit();
    _ = try engine.registerFromSource(
        \\macro_rules! emit { ($($t:tt)*) => { pending!(emit!($($t)* $($t)*)) } }
    );
    const result = try engine.expandInvocation(gpa, "emit", "x", &.{}, .{ .max_calls = 1 });
    defer gpa.free(result);
    try std.testing.expectEqualStrings("pending !(emit !(x x))", result);
}

test "source limits propagate across sibling builtins, tail calls and nested expansions" {
    const gpa = std.testing.allocator;
    var limit: @import("budget.zig").Limit = undefined;
    const src =
        \\macro_rules! grow { ($($t:tt)*) => { grow!($($t)* $($t)*) } }
        \\grow!(seed);
    ;
    try std.testing.expectError(error.ExpansionLimit, MacroEngine.expandSource(gpa, src, &.{}, .{
        .max_tokens = 32,
        .file_path = "grow.rs",
        .limit = &limit,
    }));
    try std.testing.expectEqual(.tokens, limit.kind);
    try std.testing.expectEqualStrings("grow.rs", limit.filePath());
    try std.testing.expectEqualStrings("grow", limit.macroName());
    try std.testing.expectError(error.MaxExpansionDepth, MacroEngine.expandSource(gpa, src, &.{}, .{
        .max_depth = 2,
        .limit = &limit,
    }));
    try std.testing.expectEqual(.depth, limit.kind);
    try std.testing.expectError(error.ExpansionLimit, MacroEngine.expandSource(gpa, "line!(); concat!(file!());", &.{}, .{
        .max_calls = 2,
        .limit = &limit,
    }));
    try std.testing.expectEqual(.calls, limit.kind);
    try std.testing.expectEqualStrings("file", limit.macroName());
}

test "imported rules and nested includes share the source budget and report the failing site" {
    const gpa = std.testing.allocator;
    var lib = MacroEngine.init(gpa);
    defer lib.deinit();
    _ = try lib.registerFromSource("macro_rules! emit { () => { include!(\"sub.rs\") } }");
    var limit: @import("budget.zig").Limit = undefined;
    try std.testing.expectError(error.ExpansionLimit, MacroEngine.expandSource(gpa, "dep::emit!()", &.{}, .{
        .imports = &.{.{ .alias = "dep", .package_name = "dep", .engine = &lib }},
        .file_path = "root.rs",
        .virtual_files = &.{.{ .path = "sub.rs", .content = "line!()" }},
        .max_calls = 2,
        .limit = &limit,
    }));
    try std.testing.expectEqualStrings("sub.rs", limit.filePath());
    try std.testing.expectEqualStrings("line", limit.macroName());
}
