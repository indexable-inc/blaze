//! Hygienic `macro_rules!` Expander, `#[cfg]` / `#[cfg_attr]` Evaluator, and
//! Transitive `TextualEffect` Classifier.
//!
//! Fixes `libc`'s classic `s! -> s2!` / `cfg_if!` serialization bug by construction:
//! instead of marking every macro that calls another macro as scope-mutating,
//! `classifyTextualEffects` builds the macro call graph and computes the exact
//! fixed-point transitive closure over `{parallel_batchable, serial_scope_mutating}`.

const std = @import("std");

pub const MacroEngine = @import("engine.zig").MacroEngine;
pub const recursionLimit = @import("budget.zig").recursionLimit;
pub const Limit = @import("budget.zig").Limit;
const cfg = @import("cfg.zig");
const token = @import("token.zig");
pub const CfgEnv = cfg.CfgEnv;
pub const evalCfg = cfg.evalCfg;
pub const evalCfgTokens = cfg.evalCfgTokens;
pub const evalCfgAttr = cfg.evalCfgAttr;
pub const MToken = token.MToken;
pub const HygieneId = token.HygieneId;
pub const isOpenDelim = token.isOpenDelim;
pub const unquoteStr = token.unquoteStr;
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
    ExpansionLimit,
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

pub const ExpansionDiagnostic = struct {
    file: []const u8 = "",
    line: u32 = 0,
    col: u32 = 0,
    message: []const u8 = "invalid cfg_select! invocation",

    pub const Sink = struct {
        arena: std.mem.Allocator,
        result: *?*ExpansionDiagnostic,
        source: []const u8,

        pub fn record(self: Sink, name: []const u8, args: []const MToken) !void {
            if (self.result.* != null) return;
            const failure = try self.arena.create(ExpansionDiagnostic);
            failure.* = .{};
            const offset = @intFromPtr(name.ptr) -% @intFromPtr(self.source.ptr);
            if (offset < self.source.len) {
                const prefix = self.source[0..offset];
                failure.line = @intCast(1 + std.mem.countScalar(u8, prefix, '\n'));
                const start = if (std.mem.lastIndexOfScalar(u8, prefix, '\n')) |i| i + 1 else 0;
                failure.col = @intCast(1 + (std.unicode.utf8CountCodepoints(prefix[start..]) catch prefix[start..].len));
            }
            if (std.mem.eql(u8, name, "compile_error")) {
                failure.message = if (args.len > 0 and (args[0].tag == .str_lit or args[0].tag == .raw_str_lit))
                    token.decodeStringToken(self.arena, args[0]) catch |err| switch (err) {
                        error.OutOfMemory => return err,
                        error.InvalidLiteral => try self.arena.dupe(u8, args[0].text),
                    }
                else
                    try token.renderTokens(self.arena, args);
            }
            self.result.* = failure;
        }
    };
};

pub const ExpandOptions = struct {
    edition: @import("../edition.zig").Edition = .rust2024,
    input_origins: @import("../edition.zig").Origins = .{},
    origins: ?*@import("../edition.zig").Origins = null,
    diagnostic: ?ExpansionDiagnostic.Sink = null,
    out_dir: ?*const std.StringHashMapUnmanaged([]u8) = null,
    file_path: []const u8 = "",
    module_path: []const u8 = "",
    inherited: []const MacroDef = &.{},
    imports: []const MacroImport = &.{},
    env_vars: []const EnvVar = &.{},
    virtual_files: []const VirtualFile = &.{},
    io: ?std.Io = null,
    base_dir: ?[]const u8 = null,
    max_depth: ?u32 = null,
    max_tokens: usize = 2_000_000,
    max_calls: usize = 100_000,
    limit: ?*Limit = null,
};
