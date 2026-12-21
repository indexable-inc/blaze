//! Clap 4. Unit value enums and scalar arguments only.
const std = @import("std");
const shape = @import("shape.zig");
const S = []const u8;
const A = std.mem.Allocator;
fn eq(x: S, y: S) bool {
    return std.mem.eql(u8, x, y);
}
const List = std.ArrayList(u8);

pub fn expand(a: A, item: shape.Item, name: S) error{OutOfMemory}!?S {
    if (std.mem.trim(u8, item.attrs, " \r\n\t").len != 0) return null;
    var out: List = .empty;
    if (eq(name, "ValueEnum")) {
        if (item.kind != .enumeration or item.variants.len == 0) return null;
        try out.print(a, "impl ::clap::ValueEnum for {s} {{ fn value_variants<'a>() -> &'a [Self] {{ &[", .{item.name});
        for (item.variants) |v| {
            if (v.kind != .unit or v.attrs.len != 0) return null;
            try out.print(a, "Self::{s},", .{v.name});
        }
        try out.appendSlice(a, "] } fn to_possible_value(&self) -> ::core::option::Option<::clap::builder::PossibleValue> { match self {");
        for (item.variants) |v| {
            try out.print(a, "Self::{s} => ::core::option::Option::Some(::clap::builder::PossibleValue::new(\"", .{v.name});
            for (v.name, 0..) |c, i| {
                if (!std.ascii.isAlphabetic(c)) return null;
                if (i > 0 and std.ascii.isUpper(c) and (std.ascii.isLower(v.name[i - 1]) or (i + 1 < v.name.len and std.ascii.isLower(v.name[i + 1])))) try out.append(a, '-');
                try out.append(a, std.ascii.toLower(c));
            }
            try out.appendSlice(a, "\")),");
        }
        try out.appendSlice(a, "} } }");
        return out.items;
    }
    if (item.kind != .named or (!eq(name, "Parser") and !eq(name, "Args"))) return null;
    var init: List = .empty;
    var update: List = .empty;
    var group: List = .empty;
    var commands = [_]List{ .empty, .empty };
    for (item.fields) |f| {
        const id = f.name;
        for (id) |c| if (!std.ascii.isLower(c) and c != '_') return null;
        const attr = std.mem.trim(u8, f.attrs, " \r\n\t");
        const long = eq(attr, "#[arg(long)]") or eq(attr, "#[arg(short, long)]");
        const short = eq(attr, "#[arg(short)]") or eq(attr, "#[arg(short, long)]");
        if (attr.len != 0 and !long and !short) return null;
        const flag = eq(f.ty, "bool");
        if (flag and !long and !short) return null;
        if (!flag and !eq(f.ty, "String") and std.meta.stringToEnum(enum { u8, u16, u32, u64, usize, i8, i16, i32, i64, isize, f32, f64 }, f.ty) == null) return null;
        const key = try a.dupe(u8, id);
        std.mem.replaceScalar(u8, key, '_', '-');
        try group.print(a, ".arg(\"{s}\")", .{id});
        for (&commands, 0..) |*cmd, i| {
            try cmd.print(a, ".arg(::clap::Arg::new(\"{s}\").value_name(\"{s}\").value_parser(::clap::value_parser!({s})).action(::clap::ArgAction::{s})", .{ id, try std.ascii.allocUpperString(a, id), f.ty, if (flag) @as(S, "SetTrue") else "Set" });
            if (i == 0 and !flag) try cmd.appendSlice(a, ".required(true)");
            if (long) try cmd.print(a, ".long(\"{s}\")", .{key});
            if (short) try cmd.print(a, ".short('{c}')", .{id[0]});
            try cmd.append(a, ')');
        }
        const read = try std.fmt.allocPrint(a, "m.remove_one::<{s}>(\"{s}\").ok_or_else(|| ::clap::Error::raw(::clap::error::ErrorKind::MissingRequiredArgument, \"the following required argument was not provided: {s}\"))?", .{ f.ty, id, id });
        try init.print(a, "{s}: {s},", .{ id, read });
        try update.print(a, "if m.contains_id(\"{s}\") {{ self.{s} = {s}; }}", .{ id, id, read });
    }
    try out.print(a, "impl ::clap::Args for {s} {{ fn group_id() -> ::core::option::Option<::clap::Id> {{ ::core::option::Option::Some(::clap::Id::from(\"{s}\")) }}", .{ item.name, item.name });
    for (commands, 0..) |cmd, i| try out.print(a, "fn augment_args{s}(cmd: ::clap::Command) -> ::clap::Command {{ cmd.group(::clap::ArgGroup::new(\"{s}\").multiple(true){s}){s} }}", .{ if (i == 0) @as(S, "") else "_for_update", item.name, group.items, cmd.items });
    try out.print(a, "}} impl ::clap::FromArgMatches for {s} {{", .{item.name});
    try out.appendSlice(a,
        \\fn from_arg_matches(m: &::clap::ArgMatches) -> ::core::result::Result<Self, ::clap::Error> { Self::from_arg_matches_mut(&mut m.clone()) }
        \\fn update_from_arg_matches(&mut self,m: &::clap::ArgMatches) -> ::core::result::Result<(), ::clap::Error> { self.update_from_arg_matches_mut(&mut m.clone()) }
    );
    try out.print(a, "fn from_arg_matches_mut(m: &mut ::clap::ArgMatches) -> ::core::result::Result<Self, ::clap::Error> {{ ::core::result::Result::Ok(Self {{ {s} }}) }} fn update_from_arg_matches_mut(&mut self,m: &mut ::clap::ArgMatches) -> ::core::result::Result<(), ::clap::Error> {{ {s} ::core::result::Result::Ok(()) }} }}", .{ init.items, update.items });
    if (eq(name, "Parser")) {
        try out.print(a, "impl ::clap::Parser for {s} {{}} impl ::clap::CommandFactory for {s} {{", .{ item.name, item.name });
        for ([_]S{ "", "_for_update" }) |suffix| try out.print(a, "fn command{s}() -> ::clap::Command {{ <Self as ::clap::Args>::augment_args{s}(::clap::Command::new(::core::option_env!(\"CARGO_PKG_NAME\").unwrap_or(\"\"))) }}", .{ suffix, suffix });
        try out.append(a, '}');
    }
    return out.items;
}

test "clap scalar flags, unsupported helpers, and kebab-case value enum" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var item: shape.Item = .{ .name = "Cli", .end = 0, .clean = "", .derives = &.{"Parser"}, .kind = .named, .fields = &.{.{ .name = "dry_run", .ty = "bool", .attrs = "#[arg(long)]" }} };
    const cli = try expand(a, item, "Parser") orelse return error.MissingExpansion;
    try std.testing.expect(std.mem.find(u8, cli, ".action(::clap::ArgAction::SetTrue).long(\"dry-run\")") != null);
    item.fields = &.{.{ .name = "dry_run", .ty = "bool", .attrs = "#[arg(skip)]" }};
    try std.testing.expect(try expand(a, item, "Parser") == null);
    item.kind = .enumeration;
    item.fields = &.{};
    item.variants = &.{.{ .name = "FastMode", .kind = .unit }};
    const values = try expand(a, item, "ValueEnum") orelse return error.MissingExpansion;
    try std.testing.expect(std.mem.find(u8, values, "PossibleValue::new(\"fast-mode\")") != null);
}
