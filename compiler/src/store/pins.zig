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
pub const library_digest = "cc8a2d4e2143cdab1828be7c6b5f845112baa5c25d0ba085931b5217c4e23157";
/// Made by `release library`, which refuses another checksum.
pub const library: Input = .{
    .name = "library-" ++ library_digest[0..16],
    .sha256 = "4e35c3229048ba9f7a7453b731a308771377131229b00113da7ed8484dc728b9",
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
};
