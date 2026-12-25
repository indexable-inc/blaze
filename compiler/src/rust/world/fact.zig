//! Shared rows of world. Definition names are Outline ids. Strings and
//! edges live as long as the answer. The union tag is the kind column.
const std = @import("std");
const Digest = @import("digest.zig").Digest;
const S = []const u8;

/// Syntax index relative to the definition's root in the same tree.
/// A token selects the word to annotate, counted from the first of the
/// definition. Moving the definition changes neither coordinate.
pub const Place = struct {
    node: i64 = 0,
    token: ?u32 = null,
};

pub const Known = union(enum) {
    derived,
    proved,
    tried: struct { count: u64, seed: u64 },
    assumed: S,
    open,
    refuted: S,
    measured: Digest,
};

/// Leave an axis absent when the producer does not read it.
pub const Context = struct {
    arguments: ?Digest = null,
    machine: ?Digest = null,
    options: ?Digest = null,
};

pub const Key = struct {
    definition: S,
    place: Place,
    kind: Kind,
    context: Context = .{},
    ordinal: u32 = 0,
};

pub const Mode = enum { copy, move, constant, shared, exclusive };
pub const Effect = @import("../mono/effects/symbols.zig").Effect;
pub const Value = union(enum) {
    type: struct { name: S },
    argument: struct { index: u32, mode: Mode },
    end: struct { value: S },
    given: struct { source: Place },
    target: struct { definition: S },
    effect: Effect,
    failure: struct { name: S },
    range: struct { min: i128, max: i128 },
    check: struct { operation: S, state: enum { stays, gone }, reason: S },
    copy: struct { value: S, bytes: ?u64 = null },
    allocation: struct { bytes: ?u64 = null },
    inlined: struct { callee: S },
    vector_width: u32,
};
pub const Kind = std.meta.Tag(Value);

pub const Request = struct {
    definition: ?S = null,
    kind: ?Kind = null,

    pub fn machine(r: Request) bool {
        return r.wants(.inlined) or r.wants(.vector_width);
    }

    pub fn wants(r: Request, k: Kind) bool {
        return r.kind == null or r.kind == k;
    }
};

pub const Row = struct {
    definition: S,
    place: Place,
    value: Value,
    known: Known = .derived,
    because: []const Key = &.{},
    context: Context = .{},
    ordinal: u32 = 0,

    pub fn kind(row: Row) Kind {
        return row.value;
    }

    pub fn key(row: Row) Key {
        return .{
            .definition = row.definition,
            .place = row.place,
            .kind = row.kind(),
            .context = row.context,
            .ordinal = row.ordinal,
        };
    }
};
