//! Pass a fresh arena per body and a local type interner per worker.
pub const formatConstructor = @import("check/builtin.zig").formatConstructor;
pub const lower = @import("lower/mod.zig").lower;
pub const hir = @import("hir.zig");
pub const passes = @import("passes/mod.zig");
pub const checkCached = @import("check/mod.zig").checkCached;
pub const check = @import("check/mod.zig").check;
pub const stored = @import("stored.zig");
