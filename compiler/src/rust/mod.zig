//! See README.md.
const std = @import("std");
pub const ids = @import("ids.zig");
pub const state = @import("state.zig");
pub const paths = @import("paths.zig");
pub const syntax = @import("syntax/parse.zig");
pub const tokens = @import("syntax/tokens.zig");
pub const tree = @import("syntax/tree.zig");
pub const entry = @import("syntax/entry.zig");
pub const intern = @import("intern.zig");
pub const ty = @import("types/ty.zig");
pub const types = @import("types/mod.zig");
pub const defs = @import("names/defs.zig");
pub const query = @import("types/query.zig");
pub const package = @import("package/mod.zig");
pub const body = @import("body/mod.zig");
pub const hir = @import("body/hir.zig");
pub const typed = @import("body/typed.zig");
pub const flow = @import("flow/mod.zig");
pub const graph = @import("flow/graph.zig");
pub const layout = @import("layout/mod.zig");
pub const code = @import("code/lower.zig");

test {
    _ = ids;
    _ = @import("probe.zig");
    _ = state;
    _ = flow;
    _ = body;
    _ = @import("body/check/calls.zig");
    _ = @import("types/outlives.zig");
    _ = @import("body/check/given.zig");
    _ = @import("body/check/associated.zig");
    _ = @import("body/check/operator.zig");
    _ = layout;
    _ = @import("code/eval.zig");
    _ = code;
    _ = @import("code/native_test.zig");
    _ = @import("code/bench.zig");
    _ = package;
    _ = syntax;
    _ = tokens;
    _ = tree;
    _ = &entry.Parsed;
    _ = intern;
    _ = ty;
    _ = types;
    _ = &defs.Row;
    _ = &query.SelfKey.of;
    // Contracts without users yet: resolve every field type.
    inline for (.{
        hir.Node,        hir.PatNode,      hir.Stmt,        hir.Body,         hir.Closure, hir.Format,
        hir.Asm,         typed.Typed,      typed.Adjust,    typed.Closure,    typed.Fault, graph.Body,
        graph.Statement, graph.Terminator, graph.BlockInfo, graph.Projection,
    }) |T| {
        _ = @sizeOf(T);
    }
}

pub const names = @import("names/crate.zig");

test {
    _ = names;
}

pub const items = @import("items/mod.zig");

test {
    _ = items;
}

pub const session = @import("session.zig");
pub const check = @import("check.zig");
pub const compile = @import("compile.zig");

test {
    _ = session;
}

pub const mono = @import("mono/mod.zig");

test {
    _ = mono;
}

pub const host = @import("host/mod.zig");

test {
    _ = host;
}
