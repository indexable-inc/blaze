//! What Zig standard library functions become. `$1`.. are the arguments as written in Zig,
//! `$0` the value a method is called on. A function not listed here is a gap.
const std = @import("std");

pub const Rule = struct {
    text: []const u8,
    /// The expression binds like a comparison, not like a call.
    prec: u8 = 20,
    /// A method that does not write its receiver.
    reads: bool = false,
    /// The value is copied out, so it must be one that copies.
    copies: bool = false,
    /// The same for a map with no values, which becomes a set.
    any_kind: bool = false,
    /// A method of something that is not a container kept by `std::cap`.
    any_receiver: bool = false,
    /// The function of `support` it calls.
    support: []const u8 = "",
};

/// Keyed by the file below `lib/std` and the name.
pub const functions = std.StaticStringMap(Rule).initComptime(.{
    .{ "debug.assert", Rule{ .text = "assert!($1)" } },
    .{ "mem.eql", Rule{ .text = "$2 == $3", .prec = 11 } },
    .{ "mem.startsWith", Rule{ .text = "$2.starts_with($3)" } },
    .{ "mem.endsWith", Rule{ .text = "$2.ends_with($3)" } },
    .{ "mem.findScalar", Rule{ .text = "$2.iter().position(|x| *x == $3)" } },
    .{ "mem.indexOfScalar", Rule{ .text = "$2.iter().position(|x| *x == $3)" } },
    .{ "mem.findScalarLast", Rule{ .text = "$2.iter().rposition(|x| *x == $3)" } },
    .{ "mem.lastIndexOfScalar", Rule{ .text = "$2.iter().rposition(|x| *x == $3)" } },
    .{ "mem.lessThan", Rule{ .text = "$2 < $3", .prec = 11 } },
    .{ "mem.reverse", Rule{ .text = "$2.reverse()" } },
    .{ "mem.swap", Rule{ .text = "core::mem::swap($2, $3)" } },
    .{ "mem.trim", Rule{ .text = "crate::zig::trim($2, $3)", .support = "trim" } },
    .{ "mem.trimStart", Rule{ .text = "crate::zig::trim_start($2, $3)", .support = "trim_start" } },
    .{ "mem.trimEnd", Rule{ .text = "crate::zig::trim_end($2, $3)", .support = "trim_end" } },
    .{ "mem.cutScalar", Rule{ .text = "crate::zig::cut($2, $3)", .support = "cut" } },
    .{ "mem.find", Rule{ .text = "crate::zig::find($2, $3)", .support = "find" } },
    .{ "mem.indexOf", Rule{ .text = "crate::zig::find($2, $3)", .support = "find" } },
    .{ "mem.splitScalar", Rule{ .text = "$2.split(|x| *x == $3)" } },
    .{ "mem.splitAny", Rule{ .text = "$2.split(|x| $3.contains(x))" } },
    .{ "mem.tokenizeScalar", Rule{ .text = "$2.split(|x| *x == $3).filter(|x| !x.is_empty())" } },
    .{ "mem.tokenizeAny", Rule{ .text = "$2.split(|x| $3.contains(x)).filter(|x| !x.is_empty())" } },
    .{ "mem.next", Rule{ .text = "$0.next()", .any_receiver = true } },
    .{ "mem.order", Rule{ .text = "<[$1]>::cmp($2, $3)" } },
    .{ "math.order", Rule{ .text = "$1.cmp(&$2)" } },
    .{ "math.maxInt", Rule{ .text = "$1::MAX" } },
    .{ "math.minInt", Rule{ .text = "$1::MIN" } },
    .{ "math.cast", Rule{ .text = "$1::try_from($2).ok()" } },
    .{ "math.isPowerOfTwo", Rule{ .text = "$1.is_power_of_two()" } },
    .{ "math.rotl", Rule{ .text = "$2.rotate_left(($3) as u32)" } },
    .{ "math.rotr", Rule{ .text = "$2.rotate_right(($3) as u32)" } },
    .{ "ascii.isDigit", Rule{ .text = "$1.is_ascii_digit()" } },
    .{ "ascii.isAlphabetic", Rule{ .text = "$1.is_ascii_alphabetic()" } },
    .{ "ascii.isAlphanumeric", Rule{ .text = "$1.is_ascii_alphanumeric()" } },
    .{ "ascii.isUpper", Rule{ .text = "$1.is_ascii_uppercase()" } },
    .{ "ascii.isLower", Rule{ .text = "$1.is_ascii_lowercase()" } },
    .{ "ascii.isHex", Rule{ .text = "$1.is_ascii_hexdigit()" } },
    .{ "ascii.toLower", Rule{ .text = "$1.to_ascii_lowercase()" } },
    .{ "ascii.toUpper", Rule{ .text = "$1.to_ascii_uppercase()" } },
    .{ "meta.eql", Rule{ .text = "$1 == $2", .prec = 11 } },
    .{ "testing.expect", Rule{ .text = "assert!($1)" } },
    .{ "testing.expectEqual", Rule{ .text = "assert_eq!($1, $2)" } },
    .{ "testing.expectEqualStrings", Rule{ .text = "assert_eq!($1, $2)" } },
    .{ "testing.expectEqualSlices", Rule{ .text = "assert_eq!($2, $3)" } },
    .{ "testing.expectError", Rule{ .text = "assert_eq!($2.err(), Some($1))" } },
    // The unmanaged list: `$1` is the allocator where Zig passes one.
    .{ "array_list.append", Rule{ .text = "$0.try_push($2).map_err(|_| {oom})" } },
    .{ "array_list.appendSlice", Rule{ .text = "$0.try_extend_from_slice($2).map_err(|_| {oom})" } },
    .{ "array_list.ensureUnusedCapacity", Rule{ .text = "$0.try_reserve($2).map_err(|_| {oom})" } },
    .{ "array_list.appendAssumeCapacity", Rule{ .text = "$0.push($1)" } },
    .{ "array_list.pop", Rule{ .text = "$0.pop()" } },
    .{ "array_list.getLastOrNull", Rule{ .text = "$0.last().copied()", .reads = true, .copies = true } },
    .{ "array_list.last", Rule{ .text = "$0.last().copied()", .reads = true, .copies = true } },
    .{ "array_list.clearRetainingCapacity", Rule{ .text = "$0.clear()" } },
    .{ "array_list.shrinkRetainingCapacity", Rule{ .text = "$0.truncate($1)" } },
    .{ "array_list.orderedRemove", Rule{ .text = "$0.remove($1)" } },
    .{ "array_list.swapRemove", Rule{ .text = "$0.swap_remove($1)" } },
    .{ "array_list.deinit", Rule{ .text = "$0.free()" } },
    // The unmanaged map; "set" is the one whose values are `void`.
    .{ "hash_map.put", Rule{ .text = "$0.try_insert($2, $3).map(|_| ()).map_err(|_| {oom})" } },
    .{ "hash_map.put set", Rule{ .text = "$0.try_insert($2).map(|_| ()).map_err(|_| {oom})" } },
    .{ "hash_map.get", Rule{ .text = "$0.get(&$1).copied()", .reads = true, .copies = true } },
    .{ "hash_map.getPtr", Rule{ .text = "$0.get_mut(&$1)" } },
    .{ "hash_map.contains", Rule{ .text = "$0.contains_key(&$1)", .reads = true } },
    .{ "hash_map.contains set", Rule{ .text = "$0.contains(&$1)", .reads = true } },
    .{ "hash_map.remove", Rule{ .text = "$0.remove(&$1).is_some()" } },
    .{ "hash_map.remove set", Rule{ .text = "$0.remove(&$1)" } },
    .{ "hash_map.count", Rule{ .text = "($0.len() as u32)", .reads = true, .any_kind = true } },
    .{ "hash_map.clearRetainingCapacity", Rule{ .text = "$0.clear()", .any_kind = true } },
    .{
        "hash_map.ensureUnusedCapacity",
        Rule{ .text = "$0.try_reserve($2 as usize).map_err(|_| {oom})", .any_kind = true },
    },
    .{ "hash_map.putAssumeCapacity", Rule{ .text = "$0.insert($1, $2)" } },
    .{ "hash_map.deinit", Rule{ .text = "$0.free()", .any_kind = true } },
    .{ "array_hash_map.count", Rule{ .text = "$0.len()", .reads = true } },
    .{ "array_hash_map.deinit", Rule{ .text = "$0.free()" } },
});

pub const support = std.StaticStringMap([]const u8).initComptime(.{
    .{
        "trim",
        "pub fn trim<'a, T: Copy + PartialEq>(s: &'a [T], set: &[T]) -> &'a [T] {\n    trim_end(trim_start(s, set), set)\n}\n",
    },
    .{
        "trim_start",
        "pub fn trim_start<'a, T: Copy + PartialEq>(s: &'a [T], set: &[T]) -> &'a [T] {\n    let mut i = 0;\n    while i < s.len() && set.contains(&s[i]) {\n        i += 1;\n    }\n    &s[i..]\n}\n",
    },
    .{
        "trim_end",
        "pub fn trim_end<'a, T: Copy + PartialEq>(s: &'a [T], set: &[T]) -> &'a [T] {\n    let mut i = s.len();\n    while i > 0 && set.contains(&s[i - 1]) {\n        i -= 1;\n    }\n    &s[..i]\n}\n",
    },
    .{
        "cut",
        "pub fn cut<'a, T: Copy + PartialEq>(s: &'a [T], at: T) -> Option<(&'a [T], &'a [T])> {\n    let i = s.iter().position(|x| *x == at)?;\n    Some((&s[..i], &s[i + 1..]))\n}\n",
    },
    .{
        "find",
        "pub fn find<T: Copy + PartialEq>(s: &[T], part: &[T]) -> Option<usize> {\n    if part.len() > s.len() {\n        return None;\n    }\n    (0..s.len() - part.len() + 1).find(|i| &s[*i..*i + part.len()] == part)\n}\n",
    },
});
