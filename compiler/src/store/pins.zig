//! What blaze builds with and does not hold itself. `release` (tools/release) puts each at `origin`, and
//! project/inputs.zig fetches it from there.
const S = []const u8;

pub const origin = "https://blaze-releases.ix.dev/native/";

/// An archive with one folder. Its name at `origin` ends in the first 16 digits of `sha256`.
pub const Input = struct {
    name: S,
    sha256: *const [64]u8,
    form: enum { gz, xz },
    says: S,
    /// Its files cannot be written after they are unpacked.
    read_only: bool = false,

    pub fn file(comptime i: Input) S {
        return i.name ++ "-" ++ i.sha256[0..16] ++ ".tar." ++ @tagName(i.form);
    }
};

/// The digest that library/DIGEST names.
pub const library_digest = "5767e5cf3bb939536b8df172852ff7f804eb02e929fe997db22cfc24338172e6";
/// Made by `release library`, which refuses another checksum.
pub const library: Input = .{
    .name = "library-" ++ library_digest[0..16],
    .sha256 = "7a1c255d80dcbbc2a0df22cf81b1f4cef5f7637977532d1de977e6a6ab934049",
    .form = .gz,
    .says = "the source of the standard library",
    .read_only = true,
};

pub const zig_version = "0.17.1";
/// As ziglang.org published it, and as .github/actions/zig has it.
pub const zig_macos: Input = .{
    .name = "zig-aarch64-macos-" ++ zig_version,
    .sha256 = "75f1bc7a1e9852f17ec9a0c1895f767c4ec56d46bc8a834920eece1d0359dd8d",
    .form = .xz,
    .says = "Zig, whose C compiler build scripts use",
};
pub const zig_macos_source = "https://ziglang.org/download/" ++ zig_version ++ "/zig-aarch64-macos-" ++ zig_version ++ ".tar.xz";
