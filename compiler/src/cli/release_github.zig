//! A tag names one root. Keep earlier releases reachable, as any of them
//! can hold an unchanged object. A draft is private until the last put.
const std = @import("std");
const eq = @import("../fast/command.zig").eq;
const S = []const u8;
const mem = std.mem;
const testing = std.testing;
const notes = "Blaze store objects. Keep this release while later releases refer to it.";
const Asset = struct { name: S, digest: ?S = null, state: S };
const Release = struct { tag_name: S, draft: bool, body: ?S = null, assets: []const Asset };

fn key(s: S) bool {
    return s.len == 64 and mem.findNone(u8, s, "0123456789abcdef") == null;
}

pub const Github = struct {
    a: mem.Allocator,
    io: std.Io,
    repo: S,
    tag: S,
    held: std.StringHashMapUnmanaged(S) = .empty,
    draft: bool = true,
    root: ?S = null,
    done: bool = false,

    pub fn open(init: std.process.Init) !Github {
        const env = init.environ_map;
        if (!eq(env.get("GITHUB_REF_TYPE") orelse "", "tag")) return error.ReleaseNeedsTag;
        if (!eq(env.get("GH_HOST") orelse "github.com", "github.com")) return error.InvalidGithubHost;
        if (eq(env.get("GH_TOKEN") orelse "", "")) return error.MissingGithubToken;
        var g: Github = .{
            .a = init.arena.allocator(),
            .io = init.io,
            .repo = env.get("GITHUB_REPOSITORY") orelse return error.MissingGithubRepository,
            .tag = env.get("GITHUB_REF_NAME") orelse return error.ReleaseNeedsTag,
        };
        const letters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789._-";
        var parts = mem.splitScalar(u8, g.repo, '/');
        for (0..2) |_| {
            const part = parts.next() orelse return error.InvalidGithubRepository;
            if (part.len == 0 or part[0] == '-' or eq(part, ".") or eq(part, "..") or
                mem.findNone(u8, part, letters) != null) return error.InvalidGithubRepository;
        }
        if (parts.next() != null) return error.InvalidGithubRepository;
        if (g.tag.len == 0 or g.tag[0] == '-') return error.ReleaseNeedsTag;
        const endpoint = try g.a.print("repos/{s}/releases?per_page=100", .{g.repo});
        const bytes = try g.run(&.{ "gh", "api", "--hostname", "github.com", "--paginate", "--slurp", endpoint });
        if (!try g.index(bytes)) {
            _ = try g.run(&.{
                "gh",      "release", "create", g.tag,  "--verify-tag", "--draft",
                "--notes", notes,     "--repo", g.repo,
            });
        }
        return g;
    }

    fn index(g: *Github, bytes: S) !bool {
        const pages = try std.json.parseFromSliceLeaky([]const []const Release, g.a, bytes, .{
            .ignore_unknown_fields = true,
        });
        var found = false;
        for (pages) |page| {
            for (page) |release| {
                const here = eq(release.tag_name, g.tag);
                if (release.draft and !here) continue;
                if (here) {
                    if (found) return error.AmbiguousRelease;
                    if (release.draft and !eq(release.body orelse "", notes)) return error.UnrelatedDraft;
                    found = true;
                    g.draft = release.draft;
                }
                for (release.assets) |asset| {
                    if (here and mem.startsWith(u8, asset.name, "root-") and key(asset.name[5..])) {
                        if (g.root != null) return error.AmbiguousRelease;
                        g.root = asset.name;
                    } else if (!key(asset.name)) continue;
                    if (!eq(asset.state, "uploaded")) continue;
                    const digest = asset.digest orelse continue;
                    const row = try g.held.getOrPut(g.a, asset.name);
                    if (row.found_existing and !eq(row.value_ptr.*, digest)) return error.ConflictingAsset;
                    row.value_ptr.* = digest;
                }
            }
        }
        return found;
    }

    pub fn put(g: *Github, name: S, path: S, sha256: [32]u8) !void {
        const root = mem.startsWith(u8, name, "root-");
        if (g.done or !key(if (root) name[5..] else name) or !eq(std.fs.path.basename(path), name) or
            path[0] == '-' or mem.findScalar(u8, path, '#') != null) return error.InvalidReleaseAsset;
        if (root and g.root != null and !eq(g.root.?, name)) return error.ConflictingReleaseRoot;
        const digest = try g.a.print("sha256:{s}", .{std.fmt.bytesToHex(sha256, .lower)});
        if (g.held.get(name)) |old| {
            if (!eq(old, digest)) return error.ConflictingAsset;
        } else {
            _ = try g.run(&.{ "gh", "release", "upload", g.tag, path, "--repo", g.repo });
            try g.held.put(g.a, try g.a.dupe(u8, name), digest);
        }
        if (root) {
            if (g.draft) _ = try g.run(&.{ "gh", "release", "edit", g.tag, "--draft=false", "--repo", g.repo });
            g.done = true;
        }
    }

    fn run(g: *Github, argv: []const S) !S {
        const result = try std.process.run(g.a, g.io, .{
            .argv = argv,
            .stdout_limit = .limited(64 << 20),
            .stderr_limit = .limited(64 << 10),
        });
        if (!result.term.success()) return error.GithubReleaseFailed;
        return result.stdout;
    }
};

test "a previous release shares its objects but never its root or draft" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var g: Github = .{ .a = arena.allocator(), .io = testing.io, .repo = "owner/repo", .tag = "v2" };
    const id = "0000000000000000000000000000000000000000000000000000000000000000";
    const other = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const asset = "{\"name\":\"" ++ id ++ "\",\"state\":\"uploaded\",\"digest\":\"sha256:" ++ id ++ "\"}";
    const root = "{\"name\":\"root-" ++ other ++ "\",\"state\":\"uploaded\"}";
    const pages = "[[{\"tag_name\":\"v2\",\"draft\":false,\"assets\":[" ++ root ++ "]}]," ++
        "[{\"tag_name\":\"v1\",\"draft\":false,\"assets\":[" ++ asset ++ "," ++ root ++ "]}]," ++
        "[{\"tag_name\":\"v3\",\"draft\":true,\"assets\":[]}]]";
    try testing.expect(try g.index(pages));
    try testing.expectEqualStrings("root-" ++ other, g.root.?);
    try testing.expectEqualStrings("sha256:" ++ id, g.held.get(id).?);
}
