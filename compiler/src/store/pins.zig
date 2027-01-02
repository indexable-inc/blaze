//! What blaze builds with and does not hold itself. `release` (tools/release) puts each at `origin`, and
//! project/inputs.zig fetches it from there.
const S = []const u8;

pub const origin = "https://blaze-releases.ix.dev/native/";

/// An archive with one folder. Its name at `origin` ends in the first 16 digits of `sha256`.
pub const Input = struct {
    name: S,
    sha256: *const [64]u8,
    form: enum { gz, xz, zip },
    says: S,
    /// Its files cannot be written after they are unpacked.
    read_only: bool = false,

    pub fn file(comptime i: Input) S {
        return switch (i.form) {
            .zip => i.name ++ "-" ++ i.sha256[0..16] ++ ".zip",
            .gz, .xz => i.name ++ "-" ++ i.sha256[0..16] ++ ".tar." ++ @tagName(i.form),
        };
    }
};

/// The digest that library/DIGEST names.
pub const library_digest = "709530214a4fd5cd22173b0261f1f6a7bc9f9c8b54610aa74a2bdd6c62a9c489";
/// Made by `release library`, which refuses another checksum.
pub const library: Input = .{
    .name = "library-" ++ library_digest[0..16],
    .sha256 = "863b69788b1571cadd7b304e1e5c4834e56cd081a72a15b60d1d56815493c0d8",
    .form = .gz,
    .says = "the source of the standard library",
    .read_only = true,
};

pub const zig_version = "0.17.1";
/// As ziglang.org published them, and as .github/actions/zig has them.
pub const zigs = [_]Zig{
    .of("aarch64-macos", "75f1bc7a1e9852f17ec9a0c1895f767c4ec56d46bc8a834920eece1d0359dd8d"),
    .of("aarch64-linux", "a1546d5646eb184437918d6635ca6b762a0e889eac09cef720ee7a1ed3fe7795"),
    .of("x86_64-linux", "3581863e3cbcfd0fce0efc682ce7e9e93da96668a977791d356a26d2a7e9b17a"),
    .ofZip("x86_64-windows", "b03f477a1943673e02aca0f570e8030dffd536ce1f45cbc4d3326ec31159562e"),
};
pub const Zig = struct {
    system: S,
    input: Input,
    /// Where it was published.
    source: S,

    fn of(comptime system: S, comptime sha256: *const [64]u8) Zig {
        const name = "zig-" ++ system ++ "-" ++ zig_version;
        return .{
            .system = system,
            .input = .{
                .name = name,
                .sha256 = sha256,
                .form = .xz,
                .says = "Zig, whose C compiler build scripts use",
            },
            .source = "https://ziglang.org/download/" ++ zig_version ++ "/" ++ name ++ ".tar.xz",
        };
    }

    fn ofZip(comptime system: S, comptime sha256: *const [64]u8) Zig {
        const name = "zig-" ++ system ++ "-" ++ zig_version;
        return .{
            .system = system,
            .input = .{
                .name = name,
                .sha256 = sha256,
                .form = .zip,
                .says = "Zig, whose C compiler build scripts use",
            },
            .source = "https://ziglang.org/download/" ++ zig_version ++ "/" ++ name ++ ".zip",
        };
    }
};
