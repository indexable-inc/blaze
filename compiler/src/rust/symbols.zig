//! Lexer keywords occupy one contiguous range in tag order.
const std = @import("std");
const Symbol = @import("ids.zig").Symbol;
const Tag = @import("syntax/lexer.zig").TokenTag;
const A = std.mem.Allocator;

const first = @backingInt(Tag.kw_as);
const last = @backingInt(Tag.kw_gen);
const words = blk: {
    @setEvalBranchQuota(10000);
    var keywords: [last - first + 1][]const u8 = undefined;
    for (first..last + 1) |i| {
        const name = @tagName(@as(Tag, @fromBackingInt(@as(u8, i))));
        if (!std.mem.startsWith(u8, name, "kw_")) @compileError("keyword tag range changed");
        keywords[i - first] = name[3..];
    }
    break :blk [_][]const u8{""} ++ keywords ++ [_][]const u8{
        "_",           "'_",         "'static",           "abstract",         "become",
        "box",         "builtin",    "catch",             "deref",            "do",
        "final",       "is",         "macro",             "override",         "priv",
        "reuse",       "safe",       "typeof",            "unsized",          "virtual",
        "yield",       "yeet",       "contract_requires", "contract_ensures", "null",
        "bounds",      "ptr",        "ffi",               "transmute",        "uninit",
        "union_field", "inline_asm", "sync",              "contract",         "via",
        "with",        "using",      "inline",            "pure",             "f",
        "from",        "sealed",     "each",              "code",             "yields",
        "never",       "may",        "requires",          "ensures",          "result",
        "fail",        "Never",      "before",
    } ++ [_][]const u8{
        // Attributes and tools the front end compares by identity.
        // One a line, sorted: branches add words all the time.
        "allow",
        "blaze",
        "cfg",
        "cfg_attr",
        "clippy",
        "coerce_shared",
        "cold",
        "const_closures",
        "const_trait",
        "deny",
        "derive",
        "derive_const",
        "diagnostic",
        "doc",
        "expect",
        "export_name",
        "feature",
        "forbid",
        "fundamental",
        "gca_macroless_args",
        "gca_min_const_items",
        "generic_const_exprs",
        "ignore",
        "lang",
        "link",
        "link_name",
        "link_ordinal",
        "link_section",
        "linkage",
        "macro_escape",
        "macro_export",
        "macro_use",
        "marker",
        "may_dangle",
        "miri",
        "must_use",
        "no_core",
        "no_implicit_prelude",
        "no_main",
        "no_mangle",
        "naked",
        "no_std",
        "non_exhaustive",
        "panic_handler",
        "path",
        "prelude_import",
        "proc_macro",
        "proc_macro_attribute",
        "proc_macro_derive",
        "recursion_limit",
        "register_tool",
        "repr",
        "rust_analyzer",
        "panic_runtime",
        "rustc_allocator",
        "rustc_allocator_zeroed",
        "rustc_allow_incoherent_impl",
        "rustc_builtin_macro",
        "rustc_coherence_is_core",
        "rustc_allow_const_fn_unstable",
        "rustc_coinductive",
        "rustc_const_stable",
        "rustc_const_stable_indirect",
        "rustc_comptime",
        "rustc_const_unstable",
        "rustc_deallocator",
        "rustc_default_body_unstable",
        "rustc_deny_explicit_impl",
        "rustc_dyn_incompatible_trait",
        "rustc_diagnostic_item",
        "rustc_do_not_const_check",
        "rustc_has_incoherent_inherent_impls",
        "rustc_inherit_overflow_checks",
        "rustc_intrinsic",
        "rustc_macro_transparency",
        "rustc_non_const_trait_method",
        "rustc_nounwind",
        "rustc_deprecated_safe_2024",
        "rustc_paren_sugar",
        "rustc_preserve_ub_checks",
        "rustc_promotable",
        "rustc_reallocator",
        "rustc_scalable_vector",
        "rustc_skip_during_method_dispatch",
        "rustc_specialization_trait",
        "rustc_std_internal_symbol",
        "rustc_unsafe_specialization_marker",
        "rustdoc",
        "rustfmt",
        "should_panic",
        "stable",
        "target_feature",
        "test",
        "thread_local",
        "used",
        "track_caller",
        "unstable",
        "warn",
    };
};

/// Every word that `known` takes has a smaller number.
pub const count = words.len;

pub inline fn known(comptime spelling: []const u8) Symbol {
    return comptime blk: {
        @setEvalBranchQuota(20000);
        for (words, 0..) |word, i| {
            if (std.mem.eql(u8, spelling, word)) break :blk @fromBackingInt(@as(u32, i));
        }
        @compileError("unknown syntax word " ++ spelling);
    };
}

pub fn keyword(tag: Tag) Symbol {
    std.debug.assert(@backingInt(tag) >= first and @backingInt(tag) <= last);
    return @fromBackingInt(@as(u32, @backingInt(tag) - first + 1));
}

pub const Symbols = struct {
    table: @import("intern.zig").Interner(u8, 29, &words, .shared, .stored),

    pub fn init(self: *Symbols, a: A) A.Error!void {
        try self.table.init(a);
    }

    pub fn deinit(self: *Symbols) void {
        self.table.deinit();
    }

    pub fn intern(self: *Symbols, spelling: []const u8) A.Error!Symbol {
        return @fromBackingInt(self.table.intern(spelling) catch |err| return switch (err) {
            // After 2 GB of names.
            error.OutOfMemory, error.NoNumbers => error.OutOfMemory,
        });
    }

    pub fn get(self: *const Symbols, symbol: Symbol) []const u8 {
        return self.table.get(@backingInt(symbol));
    }
};

test "rust.syntax keyword ids match interned spellings" {
    const t = std.testing;
    const s = try t.allocator.create(Symbols);
    defer t.allocator.destroy(s);
    try s.init(t.allocator);
    defer s.deinit();
    try t.expectEqual(Symbol.empty, try s.intern(""));
    try t.expectEqual(known("_"), try s.intern("_"));
    for (first..last + 1) |i| {
        const tag: Tag = @fromBackingInt(@as(u8, @intCast(i)));
        try t.expectEqualStrings(@tagName(tag)[3..], s.get(keyword(tag)));
    }
}
