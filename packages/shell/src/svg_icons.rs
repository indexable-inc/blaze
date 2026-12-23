//! Open-source IntelliJ New UI file icons (`packages/harness/harness-native-render/icons/files/`)
//! and the two-tone macOS blue folder icon (`packages/site-web/static/logos/folder.svg`), parsed directly
//! from SVG and rasterized on demand at native Retina resolution into an RGBA8 Metal icon atlas.
//!
//! Two halves: the SVG reader ([`parse_svg`], [`icon_name_for_file`]) is sans-IO logic on
//! blaze-own with the allocator handed in and a typed [`SvgError`]; [`IconAtlas`] is the macOS
//! driver that rasterizes with CoreGraphics (objc2 framework calls, the app's driver boundary).

#[cfg(target_os = "macos")]
use std::collections::HashMap;

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};
use blaze_sh::Scoped;
use blaze_text::{Put, Quoted, Show, Writes};

/// One absolute SVG path segment (user coordinates, y down).
#[derive(Clone, Copy, PartialEq)]
pub enum Seg {
    Move([f64; 2]),
    Line([f64; 2]),
    Quad([f64; 2], [f64; 2]),
    Cubic([f64; 2], [f64; 2], [f64; 2]),
    Close,
}

/// One painted vector layer of an SVG icon.
pub struct Layer {
    pub segs: cap::Vec<Seg>,
    pub fill: Option<[f32; 4]>,
    pub even_odd: bool,
    pub stroke: Option<([f32; 4], f64)>,
}

/// Parsed multi-layer vector icon with its SVG viewBox.
pub struct SvgArt {
    pub view: [f64; 4],
    pub layers: cap::Vec<Layer>,
}

impl<'a> DropWith<Alloc<'a>> for Layer {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.segs.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for SvgArt {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.layers.drop_with_alloc_elems(alloc);
    }
}

/// Why an SVG did not parse, naming the element, attribute or byte offset. `'s` is the SVG
/// text's: the error quotes the offending piece of it.
#[derive(Clone, Copy, PartialEq)]
pub enum SvgError<'s> {
    /// A comment, processing instruction or closing tag opened by `open` and never closed.
    Unclosed { open: &'static str },
    /// A `<` with no `>` after it.
    UnclosedTag,
    /// `<title>` with no `</title>` after it.
    UnclosedTitle,
    /// `<tag attr="value">` where the attribute must be a number.
    NotANumber { tag: &'s str, attr: &'s str, value: &'s str },
    /// The `<svg>` element has no `viewBox`.
    NoViewBox,
    /// A `viewBox` token that is not a number.
    ViewBoxNumber { token: &'s str },
    /// A `viewBox` with other than four numbers (`found` of them; 5 means "more than four").
    ViewBoxCount { found: usize },
    /// A `<path>` with no `d`.
    PathWithoutD,
    /// A `points` token of `<polyline>`/`<polygon>` that is not a number.
    PointNumber { token: &'s str },
    /// An attribute with no `=`: the rest of the tag from there.
    AttrWithoutEquals { rest: &'s str },
    /// An attribute value not in quotes.
    AttrUnquoted { name: &'s str },
    /// An attribute value whose closing quote is missing.
    AttrUnclosed { name: &'s str },
    /// A `#rgb`/`#rrggbb`/`#rrggbbaa` colour with a byte that is not hex.
    BadHex { color: &'s str },
    /// A colour that is neither hex nor one of the names read (`none`, `white`, `black`, ..).
    UnsupportedColor { color: &'s str },
    /// Path data with a malformed number at byte `at` of `d`.
    PathNumber { at: usize },
    /// Path data with an arc flag other than `0`/`1` at byte `at` of `d`.
    ArcFlag { at: usize },
    /// Path data that does not start with a command.
    PathWithoutCommand,
    /// A path command letter this reader does not know.
    PathCommand { command: char },
    /// A byte at `at` of `d` that is neither a number nor a command.
    PathStrayByte { at: usize },
    /// No `<svg>` element at all.
    NoSvg,
    /// The allocator refused memory for the parsed geometry.
    Alloc(AllocFailure),
}

impl Show for SvgError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            SvgError::Unclosed { open } => _ = out.str("unclosed ").str(open),
            SvgError::UnclosedTag => _ = out.str("unclosed tag"),
            SvgError::UnclosedTitle => _ = out.str("<title> not closed"),
            SvgError::NotANumber { tag, attr, value } => {
                _ = out.str("<").str(tag).str("> ").str(attr).str("=").show(&Quoted(value)).str(" is not a number")
            }
            SvgError::NoViewBox => _ = out.str("<svg> has no viewBox"),
            SvgError::ViewBoxNumber { token } => _ = out.str("bad viewBox number ").show(&Quoted(token)),
            SvgError::ViewBoxCount { found } => _ = out.str("viewBox has ").int(found).str(" numbers, not 4"),
            SvgError::PathWithoutD => _ = out.str("<path> missing d"),
            SvgError::PointNumber { token } => _ = out.str("bad point ").show(&Quoted(token)),
            SvgError::AttrWithoutEquals { rest } => _ = out.str("attr ").show(&Quoted(rest)).str(" has no ="),
            SvgError::AttrUnquoted { name } => _ = out.str("attr ").str(name).str(" is unquoted"),
            SvgError::AttrUnclosed { name } => _ = out.str("attr ").str(name).str(" is unclosed"),
            SvgError::BadHex { color } => _ = out.str("bad hex colour ").show(&Quoted(color)),
            SvgError::UnsupportedColor { color } => _ = out.str("unsupported colour ").show(&Quoted(color)),
            SvgError::PathNumber { at } => _ = out.str("bad path number at byte ").int(at),
            SvgError::ArcFlag { at } => _ = out.str("bad arc flag at byte ").int(at),
            SvgError::PathWithoutCommand => _ = out.str("path missing command"),
            SvgError::PathCommand { command } => _ = out.str("unknown path command '").char(command).str("'"),
            SvgError::PathStrayByte { at } => _ = out.str("stray path byte at ").int(at),
            SvgError::NoSvg => _ = out.str("no <svg>"),
            SvgError::Alloc(why) => _ = out.str("the allocator refused memory for `").str(why.what()).str("`"),
        }
    }
}

/// `try_push` with the refusal as an [`SvgError`].
fn push(into: &mut cap::Vec<Seg>, value: Seg) -> Result<(), SvgError<'static>> using alloc: Alloc<'_> {
    into.try_push(value).map_err(|refused| SvgError::Alloc(refused.why))
}

/// Authentic two-tone macOS Finder blue folder SVG (matching `ix.dev/blaze`'s `target/`).
const MACOS_FOLDER_SVG: &str = r##"<svg width="16" height="16" viewBox="0 0 16 16" fill="none" xmlns="http://www.w3.org/2000/svg">
<path d="M1.2 3.2C1.2 2.48 1.78 1.9 2.5 1.9H6.0C6.42 1.9 6.81 2.1 7.06 2.44L7.85 3.45H13.5C14.22 3.45 14.8 4.03 14.8 4.75V12.4C14.8 13.12 14.22 13.7 13.5 13.7H2.5C1.78 13.7 1.2 13.12 1.2 12.4V3.2Z" fill="#3B89E6"/>
<rect x="1.2" y="4.8" width="13.6" height="8.9" rx="1.45" fill="#63B4FB"/>
<line x1="2.4" y1="5.1" x2="13.6" y2="5.1" stroke="#8ECEFF" stroke-width="0.6"/>
</svg>"##;

/// Warm amber excluded build-directory folder (`target/`, `.blaze/`, `node_modules/`), matching RustRover.
const EXCLUDED_FOLDER_SVG: &str = r##"<svg width="16" height="16" viewBox="0 0 16 16" fill="none" xmlns="http://www.w3.org/2000/svg">
<path d="M1.2 3.2C1.2 2.48 1.78 1.9 2.5 1.9H6.0C6.42 1.9 6.81 2.1 7.06 2.44L7.85 3.45H13.5C14.22 3.45 14.8 4.03 14.8 4.75V12.4C14.8 13.12 14.22 13.7 13.5 13.7H2.5C1.78 13.7 1.2 13.12 1.2 12.4V3.2Z" fill="#B57234"/>
<rect x="1.2" y="4.8" width="13.6" height="8.9" rx="1.45" fill="#D49253"/>
<line x1="2.4" y1="5.1" x2="13.6" y2="5.1" stroke="#E8B27A" stroke-width="0.6"/>
</svg>"##;

/// RustRover / IntelliJ New UI `Cargo.toml` icon: 3 Cargo orange crate boxes + circular TOML badge.
const CARGO_TOML_SVG: &str = r##"<svg width="16" height="16" viewBox="0 0 16 16" fill="none" xmlns="http://www.w3.org/2000/svg">
<rect x="1.6" y="1.6" width="5.0" height="5.0" rx="0.9" fill="#3B2719" stroke="#D98245" stroke-width="1.25"/>
<rect x="8.6" y="1.6" width="5.0" height="5.0" rx="0.9" fill="#3B2719" stroke="#D98245" stroke-width="1.25"/>
<rect x="1.6" y="8.6" width="5.0" height="5.0" rx="0.9" fill="#3B2719" stroke="#D98245" stroke-width="1.25"/>
<circle cx="11.7" cy="11.7" r="3.1" fill="#232529" stroke="#CED0D6" stroke-width="1.15"/>
<path d="M10.1 10.6H13.3M11.7 10.6V13.4" stroke="#CED0D6" stroke-width="1.1" stroke-linecap="round"/>
</svg>"##;

/// RustRover / IntelliJ New UI `Cargo.lock` icon: 3 Cargo orange crate boxes + silver padlock badge.
const CARGO_LOCK_SVG: &str = r##"<svg width="16" height="16" viewBox="0 0 16 16" fill="none" xmlns="http://www.w3.org/2000/svg">
<rect x="1.6" y="1.6" width="5.0" height="5.0" rx="0.9" fill="#3B2719" stroke="#D98245" stroke-width="1.25"/>
<rect x="8.6" y="1.6" width="5.0" height="5.0" rx="0.9" fill="#3B2719" stroke="#D98245" stroke-width="1.25"/>
<rect x="1.6" y="8.6" width="5.0" height="5.0" rx="0.9" fill="#3B2719" stroke="#D98245" stroke-width="1.25"/>
<path d="M10.2 10.4V9.3C10.2 8.45 10.85 7.8 11.7 7.8C12.55 7.8 13.2 8.45 13.2 9.3V10.4" stroke="#CED0D6" stroke-width="1.15" stroke-linecap="round"/>
<rect x="9.1" y="10.4" width="5.2" height="4.2" rx="0.9" fill="#232529" stroke="#CED0D6" stroke-width="1.15"/>
</svg>"##;

/// Blaze `blaze.lock` icon: 3 blaze-ember crate boxes (`#E0461A`) + silver padlock badge.
const BLAZE_LOCK_SVG: &str = r##"<svg width="16" height="16" viewBox="0 0 16 16" fill="none" xmlns="http://www.w3.org/2000/svg">
<rect x="1.6" y="1.6" width="5.0" height="5.0" rx="0.9" fill="#3D1C14" stroke="#E85A30" stroke-width="1.25"/>
<rect x="8.6" y="1.6" width="5.0" height="5.0" rx="0.9" fill="#3D1C14" stroke="#E85A30" stroke-width="1.25"/>
<rect x="1.6" y="8.6" width="5.0" height="5.0" rx="0.9" fill="#3D1C14" stroke="#E85A30" stroke-width="1.25"/>
<path d="M10.2 10.4V9.3C10.2 8.45 10.85 7.8 11.7 7.8C12.55 7.8 13.2 8.45 13.2 9.3V10.4" stroke="#CED0D6" stroke-width="1.15" stroke-linecap="round"/>
<rect x="9.1" y="10.4" width="5.2" height="4.2" rx="0.9" fill="#232529" stroke="#CED0D6" stroke-width="1.15"/>
</svg>"##;

/// Open-perspective Apple MacBook Pro vector icon: glossy jet-black display with diagonal
/// reflection, brushed-silver trapezoidal aluminum deck, black chiclet keyboard, & trackpad.
const MACBOOK_PRO_SVG: &str = r##"<svg width="16" height="16" viewBox="0 0 16 16" fill="none" xmlns="http://www.w3.org/2000/svg">
<path d="M2.25 1.75C2.2 1.3 2.55 0.95 3.0 0.95H13.0C13.45 0.95 13.8 1.3 13.75 1.75L13.2 8.2H2.8L2.25 1.75Z" fill="#090A0C" stroke="#A2A7B0" stroke-width="0.72"/>
<path d="M8.9 1.3H13.15L12.78 7.85H11.45L8.9 1.3Z" fill="#3A3D43"/>
<rect x="2.8" y="8.0" width="10.4" height="0.55" fill="#4C5058"/>
<path d="M2.7 8.45H13.3L14.9 14.15C15.0 14.55 14.7 14.95 14.25 14.95H1.75C1.3 14.95 1.0 14.55 1.1 14.15L2.7 8.45Z" fill="#C9CCD1"/>
<path d="M1.2 14.35H14.8L14.6 14.88C14.5 14.95 14.38 14.98 14.25 14.98H1.75C1.62 14.98 1.5 14.95 1.4 14.88L1.2 14.35Z" fill="#989DA6"/>
<rect x="6.5" y="14.38" width="3.0" height="0.55" rx="0.25" fill="#6D727A"/>
<rect x="3.2" y="9.0" width="1.25" height="0.65" rx="0.18" fill="#1F2125"/>
<rect x="4.75" y="9.0" width="1.25" height="0.65" rx="0.18" fill="#1F2125"/>
<rect x="6.3" y="9.0" width="1.25" height="0.65" rx="0.18" fill="#1F2125"/>
<rect x="7.85" y="9.0" width="1.25" height="0.65" rx="0.18" fill="#1F2125"/>
<rect x="9.4" y="9.0" width="1.25" height="0.65" rx="0.18" fill="#1F2125"/>
<rect x="10.95" y="9.0" width="1.85" height="0.65" rx="0.18" fill="#1F2125"/>
<rect x="2.9" y="10.0" width="1.55" height="0.68" rx="0.18" fill="#1F2125"/>
<rect x="4.75" y="10.0" width="1.3" height="0.68" rx="0.18" fill="#1F2125"/>
<rect x="6.35" y="10.0" width="1.3" height="0.68" rx="0.18" fill="#1F2125"/>
<rect x="7.95" y="10.0" width="1.3" height="0.68" rx="0.18" fill="#1F2125"/>
<rect x="9.55" y="10.0" width="1.3" height="0.68" rx="0.18" fill="#1F2125"/>
<rect x="11.15" y="10.0" width="1.95" height="0.68" rx="0.18" fill="#1F2125"/>
<rect x="2.6" y="11.02" width="1.9" height="0.72" rx="0.18" fill="#1F2125"/>
<rect x="4.85" y="11.02" width="6.3" height="0.72" rx="0.18" fill="#1F2125"/>
<rect x="11.5" y="11.02" width="1.9" height="0.72" rx="0.18" fill="#1F2125"/>
<path d="M5.65 12.18H10.35L10.75 14.08H5.25L5.65 12.18Z" fill="#9DA1A8"/>
</svg>"##;

/// Modern dark-slate remote server rack vector icon with crisp luminous status LEDs.
const SERVER_RACK_SVG: &str = r##"<svg width="16" height="16" viewBox="0 0 16 16" fill="none" xmlns="http://www.w3.org/2000/svg">
<rect x="1.8" y="2.2" width="12.4" height="5.0" rx="1.1" fill="#22252B" stroke="#8A92A0" stroke-width="0.9"/>
<rect x="1.8" y="8.8" width="12.4" height="5.0" rx="1.1" fill="#22252B" stroke="#8A92A0" stroke-width="0.9"/>
<circle cx="4.2" cy="4.7" r="1.05" fill="#52C482"/>
<circle cx="4.2" cy="11.3" r="1.05" fill="#5CA4E8"/>
<line x1="7.2" y1="4.7" x2="12.0" y2="4.7" stroke="#6E7684" stroke-width="1.0" stroke-linecap="round"/>
<line x1="7.2" y1="11.3" x2="12.0" y2="11.3" stroke="#6E7684" stroke-width="1.0" stroke-linecap="round"/>
</svg>"##;

/// IntelliJ New UI Dark backup file icon (`.bak`, `.backup`, `.orig`, `.old`, `.swp`, `*~`):
/// folded dark document sheet + warm-amber circular rewind/history badge.
const BACKUP_FILE_SVG: &str = r##"<svg width="16" height="16" viewBox="0 0 16 16" fill="none" xmlns="http://www.w3.org/2000/svg">
<path d="M3.0 2.0C2.45 2.0 2.0 2.45 2.0 3.0V13.0C2.0 13.55 2.45 14.0 3.0 14.0H9.2V12.8H3.2V3.2H8.4V5.8C8.4 6.24 8.76 6.6 9.2 6.6H11.8V8.4H13.0V5.6L9.4 2.0H3.0Z" fill="#25272C" stroke="#8C93A1" stroke-width="0.9"/>
<line x1="4.4" y1="7.8" x2="8.8" y2="7.8" stroke="#6E7684" stroke-width="1.0" stroke-linecap="round"/>
<line x1="4.4" y1="10.2" x2="7.6" y2="10.2" stroke="#6E7684" stroke-width="1.0" stroke-linecap="round"/>
<circle cx="11.6" cy="11.6" r="3.4" fill="#3B2B18" stroke="#E5B567" stroke-width="1.15"/>
<path d="M10.1 11.1C10.3 10.2 11.1 9.6 12.0 9.8C12.8 10.0 13.3 10.8 13.2 11.7C13.1 12.6 12.3 13.2 11.4 13.1C10.9 13.05 10.5 12.8 10.2 12.4" stroke="#F0C987" stroke-width="1.05" stroke-linecap="round"/>
<path d="M9.6 10.2L10.0 11.4L11.2 11.0" stroke="#F0C987" stroke-width="1.05" stroke-linecap="round" stroke-linejoin="round"/>
</svg>"##;

/// All vendored SVG icons embedded directly in the binary (zero external runtime files).
pub const SVG_SOURCES: &[(&str, &str)] = &[
    // Two-tone macOS blue folder & RustRover excluded amber folder.
    ("folder_macos", MACOS_FOLDER_SVG),
    ("folder_target", EXCLUDED_FOLDER_SVG),
    // Modern MacBook Pro & remote server icons for prompt host segment & Agent Hub.
    ("macbook_pro", MACBOOK_PRO_SVG),
    ("server_rack", SERVER_RACK_SVG),
    // RustRover / IntelliJ New UI Cargo, Blaze, & Backup file icons.
    ("cargo_toml", CARGO_TOML_SVG),
    ("cargo_lock", CARGO_LOCK_SVG),
    ("blaze_lock", BLAZE_LOCK_SVG),
    ("backup_dark", BACKUP_FILE_SVG),
    // Open-source IntelliJ New UI dark file icons (Apache-2.0, see harness-native-render/icons/files/NOTICE).
    ("gitignore", include_str!("../../harness/harness-native-render/icons/files/gitignore.svg")),
    ("archive_dark", include_str!("../../harness/harness-native-render/icons/files/archive_dark.svg")),
    ("binaryData_dark", include_str!("../../harness/harness-native-render/icons/files/binaryData_dark.svg")),
    ("c_dark", include_str!("../../harness/harness-native-render/icons/files/c_dark.svg")),
    ("config_dark", include_str!("../../harness/harness-native-render/icons/files/config_dark.svg")),
    ("cpp_dark", include_str!("../../harness/harness-native-render/icons/files/cpp_dark.svg")),
    ("css_dark", include_str!("../../harness/harness-native-render/icons/files/css_dark.svg")),
    ("csv_dark", include_str!("../../harness/harness-native-render/icons/files/csv_dark.svg")),
    ("docker_dark", include_str!("../../harness/harness-native-render/icons/files/docker_dark.svg")),
    ("editorConfig_dark", include_str!("../../harness/harness-native-render/icons/files/editorConfig_dark.svg")),
    ("folderGithub_dark", include_str!("../../harness/harness-native-render/icons/files/folderGithub_dark.svg")),
    ("font_dark", include_str!("../../harness/harness-native-render/icons/files/font_dark.svg")),
    ("go_dark", include_str!("../../harness/harness-native-render/icons/files/go_dark.svg")),
    ("graphql_dark", include_str!("../../harness/harness-native-render/icons/files/graphql_dark.svg")),
    ("h_dark", include_str!("../../harness/harness-native-render/icons/files/h_dark.svg")),
    ("html_dark", include_str!("../../harness/harness-native-render/icons/files/html_dark.svg")),
    ("image_dark", include_str!("../../harness/harness-native-render/icons/files/image_dark.svg")),
    ("java_dark", include_str!("../../harness/harness-native-render/icons/files/java_dark.svg")),
    ("javaScript_dark", include_str!("../../harness/harness-native-render/icons/files/javaScript_dark.svg")),
    ("json_dark", include_str!("../../harness/harness-native-render/icons/files/json_dark.svg")),
    ("kotlin_dark", include_str!("../../harness/harness-native-render/icons/files/kotlin_dark.svg")),
    ("lockFile_dark", include_str!("../../harness/harness-native-render/icons/files/lockFile_dark.svg")),
    ("markdown_dark", include_str!("../../harness/harness-native-render/icons/files/markdown_dark.svg")),
    ("nix_dark", include_str!("../../harness/harness-native-render/icons/files/nix_dark.svg")),
    ("python_dark", include_str!("../../harness/harness-native-render/icons/files/python_dark.svg")),
    ("ruby_dark", include_str!("../../harness/harness-native-render/icons/files/ruby_dark.svg")),
    ("rust_dark", include_str!("../../harness/harness-native-render/icons/files/rust_dark.svg")),
    ("shell_dark", include_str!("../../harness/harness-native-render/icons/files/shell_dark.svg")),
    ("sql_dark", include_str!("../../harness/harness-native-render/icons/files/sql_dark.svg")),
    ("swiftLang_dark", include_str!("../../harness/harness-native-render/icons/files/swiftLang_dark.svg")),
    ("terraform_dark", include_str!("../../harness/harness-native-render/icons/files/terraform_dark.svg")),
    ("text_dark", include_str!("../../harness/harness-native-render/icons/files/text_dark.svg")),
    ("toml_dark", include_str!("../../harness/harness-native-render/icons/files/toml_dark.svg")),
    ("typeScript_dark", include_str!("../../harness/harness-native-render/icons/files/typeScript_dark.svg")),
    ("xml_dark", include_str!("../../harness/harness-native-render/icons/files/xml_dark.svg")),
    ("yaml_dark", include_str!("../../harness/harness-native-render/icons/files/yaml_dark.svg")),
];

/// Parse the vendored SVG icon called `name` into `alloc`; `None` when no icon has that name.
/// Each call parses (no process-wide table): the atlas parses an icon once, when it first
/// rasterizes it, and keeps only the pixels.
pub fn parse_vendored_svg<'a>(name: &str, alloc: Alloc<'a>) -> Option<Result<Scoped<'a, SvgArt>, SvgError<'static>>> {
    let &(_, svg) = SVG_SOURCES.iter().find(|(k, _)| *k == name)?;
    with alloc = alloc { Some(parse_svg(svg)) }
}

/// Map a file or folder name + optional `ls` type (`"dir"`, `"file"`, `"symlink"`) to its
/// canonical macOS folder or IntelliJ New UI dark SVG icon name.
pub fn icon_name_for_file(path: &str, kind: Option<&str>) -> &'static str {
    let is_dir = kind.is_some_and(blaze_sniff::is_dir_label) || path.ends_with('/');
    let base_raw = path.trim_end_matches('/').rsplit('/').next().unwrap_or(path);
    if is_dir {
        return match base_raw {
            ".github" => "folderGithub_dark",
            "target" | ".blaze" | "node_modules" | "dist" | "build" | "out" | "__pycache__" => {
                "folder_target"
            }
            _ => "folder_macos",
        };
    }
    // Every comparison ignores ASCII case, in place: no lowercased copy of the name.
    let base = base_raw;
    if let Some(&(_, icon)) = FILE_NAME_ICONS.iter().find(|(n, _)| n.eq_ignore_ascii_case(base)) {
        return icon;
    }
    let has_prefix = |p: &str| base.get(..p.len()).is_some_and(|h| h.eq_ignore_ascii_case(p));
    let has_suffix = |s: &str| {
        base.len() >= s.len() && base.get(base.len() - s.len()..).is_some_and(|t| t.eq_ignore_ascii_case(s))
    };
    if ["license", "licence", "copying", "notice"].iter().any(|l| {
        has_prefix(l) && base.get(l.len()..).is_some_and(|r| r.is_empty() || r.starts_with(['-', '.']))
    }) {
        return "text_dark";
    }
    if has_prefix("dockerfile.") || has_suffix(".dockerfile") {
        return "docker_dark";
    }
    let ext = base.rsplit_once('.').map_or("", |(_, e)| e);
    if let Some(&(_, icon)) = EXTENSION_ICONS.iter().find(|(e, _)| e.eq_ignore_ascii_case(ext)) {
        return icon;
    }
    if base_raw.ends_with('~') { "backup_dark" } else { "text_dark" }
}

/// Whole file names (compared ignoring ASCII case) and their icons, read before extensions.
const FILE_NAME_ICONS: &[(&str, &str)] = &[
    (".git", "gitignore"),
    ("cargo.toml", "cargo_toml"),
    ("cargo.lock", "cargo_lock"),
    ("blaze.lock", "blaze_lock"),
    ("flake.nix", "nix_dark"),
    ("default.nix", "nix_dark"),
    ("shell.nix", "nix_dark"),
    ("flake.lock", "lockFile_dark"),
    ("package-lock.json", "lockFile_dark"),
    ("yarn.lock", "lockFile_dark"),
    ("bun.lock", "lockFile_dark"),
    ("bun.lockb", "lockFile_dark"),
    ("pnpm-lock.yaml", "lockFile_dark"),
    ("uv.lock", "lockFile_dark"),
    ("poetry.lock", "lockFile_dark"),
    ("gemfile.lock", "lockFile_dark"),
    ("go.sum", "lockFile_dark"),
    (".gitignore", "gitignore"),
    (".gitattributes", "gitignore"),
    (".gitmodules", "gitignore"),
    (".gitkeep", "gitignore"),
    (".ignore", "gitignore"),
    (".dockerignore", "gitignore"),
    (".npmignore", "gitignore"),
    (".prettierignore", "gitignore"),
    (".bashrc", "shell_dark"),
    (".zshrc", "shell_dark"),
    (".profile", "shell_dark"),
    (".bash_profile", "shell_dark"),
    (".zprofile", "shell_dark"),
    (".zshenv", "shell_dark"),
    (".envrc", "shell_dark"),
    ("dockerfile", "docker_dark"),
    ("containerfile", "docker_dark"),
    ("docker-compose.yml", "docker_dark"),
    ("docker-compose.yaml", "docker_dark"),
    ("compose.yml", "docker_dark"),
    ("compose.yaml", "docker_dark"),
    (".editorconfig", "editorConfig_dark"),
    ("makefile", "config_dark"),
    ("gnumakefile", "config_dark"),
    ("justfile", "config_dark"),
    (".env", "config_dark"),
    (".npmrc", "config_dark"),
    (".clang-format", "config_dark"),
    ("rustfmt.toml", "config_dark"),
    (".rustfmt.toml", "config_dark"),
    ("gemfile", "ruby_dark"),
    ("rakefile", "ruby_dark"),
];

/// File extensions (compared ignoring ASCII case) and their icons.
const EXTENSION_ICONS: &[(&str, &str)] = &[
    ("rs", "rust_dark"),
    ("ts", "typeScript_dark"),
    ("mts", "typeScript_dark"),
    ("cts", "typeScript_dark"),
    ("tsx", "typeScript_dark"),
    ("js", "javaScript_dark"),
    ("mjs", "javaScript_dark"),
    ("cjs", "javaScript_dark"),
    ("jsx", "javaScript_dark"),
    ("json", "json_dark"),
    ("jsonc", "json_dark"),
    ("json5", "json_dark"),
    ("jsonl", "json_dark"),
    ("ndjson", "json_dark"),
    ("toml", "toml_dark"),
    ("yaml", "yaml_dark"),
    ("yml", "yaml_dark"),
    ("md", "markdown_dark"),
    ("mdx", "markdown_dark"),
    ("markdown", "markdown_dark"),
    ("nix", "nix_dark"),
    ("sh", "shell_dark"),
    ("bash", "shell_dark"),
    ("zsh", "shell_dark"),
    ("fish", "shell_dark"),
    ("nu", "shell_dark"),
    ("py", "python_dark"),
    ("pyi", "python_dark"),
    ("go", "go_dark"),
    ("html", "html_dark"),
    ("htm", "html_dark"),
    ("css", "css_dark"),
    ("scss", "css_dark"),
    ("sass", "css_dark"),
    ("less", "css_dark"),
    ("png", "image_dark"),
    ("jpg", "image_dark"),
    ("jpeg", "image_dark"),
    ("gif", "image_dark"),
    ("webp", "image_dark"),
    ("svg", "image_dark"),
    ("ico", "image_dark"),
    ("bmp", "image_dark"),
    ("tiff", "image_dark"),
    ("avif", "image_dark"),
    ("heic", "image_dark"),
    ("lock", "lockFile_dark"),
    ("c", "c_dark"),
    ("cc", "cpp_dark"),
    ("cpp", "cpp_dark"),
    ("cxx", "cpp_dark"),
    ("c++", "cpp_dark"),
    ("mm", "cpp_dark"),
    ("h", "h_dark"),
    ("hh", "h_dark"),
    ("hpp", "h_dark"),
    ("hxx", "h_dark"),
    ("java", "java_dark"),
    ("kt", "kotlin_dark"),
    ("kts", "kotlin_dark"),
    ("rb", "ruby_dark"),
    ("swift", "swiftLang_dark"),
    ("sql", "sql_dark"),
    ("xml", "xml_dark"),
    ("plist", "xml_dark"),
    ("xhtml", "xml_dark"),
    ("csv", "csv_dark"),
    ("tsv", "csv_dark"),
    ("graphql", "graphql_dark"),
    ("gql", "graphql_dark"),
    ("tf", "terraform_dark"),
    ("tfvars", "terraform_dark"),
    ("hcl", "terraform_dark"),
    ("zip", "archive_dark"),
    ("tar", "archive_dark"),
    ("gz", "archive_dark"),
    ("xz", "archive_dark"),
    ("zst", "archive_dark"),
    ("bz2", "archive_dark"),
    ("7z", "archive_dark"),
    ("rar", "archive_dark"),
    ("ttf", "font_dark"),
    ("otf", "font_dark"),
    ("woff", "font_dark"),
    ("woff2", "font_dark"),
    ("wasm", "binaryData_dark"),
    ("bin", "binaryData_dark"),
    ("o", "binaryData_dark"),
    ("a", "binaryData_dark"),
    ("dylib", "binaryData_dark"),
    ("so", "binaryData_dark"),
    ("dll", "binaryData_dark"),
    ("exe", "binaryData_dark"),
    ("parquet", "binaryData_dark"),
    ("ini", "config_dark"),
    ("cfg", "config_dark"),
    ("conf", "config_dark"),
    ("env", "config_dark"),
    ("bak", "backup_dark"),
    ("backup", "backup_dark"),
    ("orig", "backup_dark"),
    ("old", "backup_dark"),
    ("swp", "backup_dark"),
    ("swo", "backup_dark"),
    ("tmp", "backup_dark"),
];

// =============================================================================
// Pure-Rust SVG & Path Parser (identical subset to harness-native-render)
// =============================================================================

const KAPPA: f64 = 0.552_284_749_830_793_4;

/// Parse the SVG subset these icons are written in (`<svg viewBox>`, `<path>`, `<rect>`,
/// `<circle>`, `<ellipse>`, `<line>`, `<polyline>`, `<polygon>`, fills, strokes, opacities)
/// into `alloc`. Other elements are skipped; a malformed one is an [`SvgError`] naming it.
/// Inputs larger than 2 MiB are refused before allocating geometry.
pub fn parse_svg<'s, 'a>(svg: &'s str) -> Result<Scoped<'a, SvgArt>, SvgError<'s>> using alloc: Alloc<'a> {
    if svg.len() > 2 * 1024 * 1024 {
        return Err(SvgError::Alloc(AllocFailure::Refused {
            what: "SVG geometry (2 MiB source limit)",
            layout: core::alloc::Layout::for_value(svg.as_bytes()),
        }));
    }
    let mut view = None;
    let mut root_fill = Some([0.0, 0.0, 0.0, 1.0]);
    let mut layers = LinearGuard::new(cap::Vec::<Layer>::new(), |layers| layers.drop_with_alloc_elems(alloc));
    let mut rest = svg;
    while let Some(at) = rest.find('<') {
        rest = rest.get(at..).ok_or(SvgError::UnclosedTag)?;
        if let Some((open, close)) =
            [("<!--", "-->"), ("<?", "?>"), ("</", ">")].into_iter().find(|(o, _)| rest.starts_with(o))
        {
            rest = rest.split_once(close).ok_or(SvgError::Unclosed { open })?.1;
            continue;
        }
        let end = tag_end(rest).ok_or(SvgError::UnclosedTag)?;
        let tag = rest.get(1..end).ok_or(SvgError::UnclosedTag)?;
        rest = rest.get(end + 1..).ok_or(SvgError::UnclosedTag)?;
        let tag = tag.strip_suffix('/').unwrap_or(tag);
        let (name, attrs) = tag.split_once(|c: char| c.is_ascii_whitespace()).unwrap_or((tag, ""));
        // A tag's attributes are read where asked for: a walk of the tag's text, no list.
        let attr = |k: &str| -> Result<Option<&'s str>, SvgError<'s>> {
            for found in (Attributes { rest: attrs }) {
                let (n, v) = found?;
                if n == k {
                    return Ok(Some(v));
                }
            }
            Ok(None)
        };
        let num = |k: &str| -> Result<f64, SvgError<'s>> {
            match attr(k)? {
                None => Ok(0.0),
                Some(value) => value.trim().parse::<f64>().ok().filter(|v| v.is_finite())
                    .ok_or_else(|| SvgError::NotANumber {
                        tag: name,
                        attr: attr_name(attrs, k),
                        value,
                    }),
            }
        };
        // Every attribute is checked once, so a malformed one is refused even when no rule
        // below asks for it.
        for found in (Attributes { rest: attrs }) {
            found?;
        }
        if name == "title" {
            rest = rest.split_once("</title>").ok_or(SvgError::UnclosedTitle)?.1;
            continue;
        }
        if name == "svg" {
            let mut v = [0.0f64; 4];
            let mut found = 0usize;
            for token in attr("viewBox")?
                .ok_or(SvgError::NoViewBox)?
                .split(|c: char| c.is_ascii_whitespace() || c == ',')
                .filter(|t| !t.is_empty())
            {
                let n = token.parse::<f64>().ok().filter(|v| v.is_finite())
                    .ok_or(SvgError::ViewBoxNumber { token })?;
                *v.get_mut(found).ok_or(SvgError::ViewBoxCount { found: found + 1 })? = n;
                found += 1;
            }
            if found != 4 {
                return Err(SvgError::ViewBoxCount { found });
            }
            view = Some(v);
            if let Some(f) = attr("fill")? {
                root_fill = parse_color(f)?;
            }
            continue;
        }
        let mut segs = LinearGuard::new(cap::Vec::<Seg>::new(), |segs| segs.drop_with(alloc));
        match name {
            "path" => parse_path_d(attr("d")?.ok_or(SvgError::PathWithoutD)?, &mut segs)?,
            "rect" => {
                let rx = attr("rx")?.map(|_| num("rx")).transpose()?;
                let ry = attr("ry")?.map(|_| num("ry")).transpose()?;
                rect_segs(
                    [num("x")?, num("y")?, num("width")?, num("height")?],
                    [rx.or(ry).unwrap_or(0.0), ry.or(rx).unwrap_or(0.0)],
                    &mut segs,
                )?;
            }
            "circle" => ellipse_segs([num("cx")?, num("cy")?], [num("r")?, num("r")?], &mut segs)?,
            "ellipse" => ellipse_segs([num("cx")?, num("cy")?], [num("rx")?, num("ry")?], &mut segs)?,
            "line" => {
                push(&mut segs, Seg::Move([num("x1")?, num("y1")?]))?;
                push(&mut segs, Seg::Line([num("x2")?, num("y2")?]))?;
            }
            "polyline" | "polygon" => {
                let mut held: Option<f64> = None;
                for token in attr("points")?
                    .unwrap_or("")
                    .split(|c: char| c.is_ascii_whitespace() || c == ',')
                    .filter(|t| !t.is_empty())
                {
                    let n = token.parse::<f64>().ok().filter(|v| v.is_finite())
                        .ok_or(SvgError::PointNumber { token })?;
                    match held.take() {
                        None => held = Some(n),
                        Some(x) => {
                            let p = [x, n];
                            let seg = if segs.is_empty() { Seg::Move(p) } else { Seg::Line(p) };
                            push(&mut segs, seg)?;
                        }
                    }
                }
                if name == "polygon" {
                    push(&mut segs, Seg::Close)?;
                }
            }
            _ => continue,
        }
        let opacity = attr("opacity")?.map(|_| num("opacity")).transpose()?.unwrap_or(1.0);
        let faded = |ink: Option<[f32; 4]>, k: &str| -> Result<Option<[f32; 4]>, SvgError<'s>> {
            let a = attr(k)?.map(|_| num(k)).transpose()?.unwrap_or(1.0) * opacity;
            Ok(ink.map(|[r, g, b, alpha]| [r, g, b, alpha * crate::finite_f32(a)])
                .filter(|[_, _, _, alpha]| *alpha > 0.0))
        };
        let fill = match attr("fill")? {
            Some(f) => parse_color(f)?,
            None => root_fill,
        };
        let stroke = attr("stroke")?.map(parse_color).transpose()?.flatten();
        let width = attr("stroke-width")?.map(|_| num("stroke-width")).transpose()?.unwrap_or(1.0);
        let even_odd = matches!(attr("fill-rule")?, Some("evenodd"));
        let stroke = faded(stroke, "stroke-opacity")?.filter(|_| width > 0.0).map(|c| (c, width));
        let fill = faded(fill, "fill-opacity")?;
        let layer = Layer { segs: LinearGuard::dismiss(segs), fill, even_odd, stroke };
        if let Err(refused) = layers.try_push(layer) {
            refused.value.drop_with(alloc);
            return Err(SvgError::Alloc(refused.why));
        }
    }
    let view = view.ok_or(SvgError::NoSvg)?;
    Ok(Scoped::new(SvgArt { view, layers: LinearGuard::dismiss(layers) }, alloc))
}

/// The attribute name `k` as the tag's own text spells it (so an error borrows only the SVG).
fn attr_name<'s>(attrs: &'s str, k: &str) -> &'s str {
    Attributes { rest: attrs }.flatten().find(|(n, _)| *n == k).map_or("", |(n, _)| n)
}

fn tag_end(s: &str) -> Option<usize> {
    let mut quote = None;
    for (i, c) in s.char_indices() {
        match (quote, c) {
            (None, '"' | '\'') => quote = Some(c),
            (Some(q), c) if c == q => quote = None,
            (None, '>') => return Some(i),
            (None, _) | (Some(_), _) => {}
        }
    }
    None
}

/// A tag's attributes in order, `name="value"` or `name='value'`, read from its text after
/// the element name; the first malformed one ends the walk with its error.
struct Attributes<'s> {
    rest: &'s str,
}

impl<'s> Iterator for Attributes<'s> {
    type Item = Result<(&'s str, &'s str), SvgError<'s>>;

    fn next(&mut self) -> Option<Self::Item> {
        let s = self.rest.trim_start();
        if s.is_empty() {
            self.rest = s;
            return None;
        }
        // Each error ends the walk: nothing after a malformed attribute is read as one.
        self.rest = "";
        let Some((key, value)) = s.split_once('=') else {
            return Some(Err(SvgError::AttrWithoutEquals { rest: s }));
        };
        let name = key.trim();
        let v = value.trim_start();
        let Some(q) = v.chars().next().filter(|c| matches!(c, '"' | '\'')) else {
            return Some(Err(SvgError::AttrUnquoted { name }));
        };
        let Some((value, tail)) = v.strip_prefix(q).and_then(|body| body.split_once(q)) else {
            return Some(Err(SvgError::AttrUnclosed { name }));
        };
        self.rest = tail;
        Some(Ok((name, value)))
    }
}

fn parse_color<'s>(v: &'s str) -> Result<Option<[f32; 4]>, SvgError<'s>> {
    let v = v.trim();
    // One digit (`#abc`'s) or two.
    let byte = |digits: &[u8]| {
        let one = match digits {
            [d] => blaze_hex::nibble(*d),
            _ => blaze_hex::decode_array::<1>(digits).ok().map(|[b]| b),
        };
        one.ok_or(SvgError::BadHex { color: v })
    };
    let hex = |digits: &[u8]| byte(digits).map(|b| f32::from(b) / 255.0);
    Ok(Some(match v {
        "none" | "transparent" => return Ok(None),
        "white" | "currentColor" | "currentcolor" => [1.0, 1.0, 1.0, 1.0],
        "black" => [0.0, 0.0, 0.0, 1.0],
        _ => match v.strip_prefix('#') {
            Some(h) if matches!(h.len(), 6 | 8) && h.is_ascii() => {
                let mut pairs = h.as_bytes().chunks_exact(2);
                let mut channel = || hex(pairs.next().ok_or(SvgError::BadHex { color: v })?);
                [channel()?, channel()?, channel()?, if h.len() == 8 { channel()? } else { 1.0 }]
            }
            Some(h) if h.len() == 3 && h.is_ascii() => {
                // `#abc` is `#aabbcc`: one hex digit `d` is the byte `d * 17`.
                let d = |i: usize| {
                    let digit = h.as_bytes().get(i).ok_or(SvgError::BadHex { color: v })?;
                    byte(core::slice::from_ref(digit)).map(|one| f32::from(one * 17) / 255.0)
                };
                [d(0)?, d(1)?, d(2)?, 1.0]
            }
            Some(_) | None => return Err(SvgError::UnsupportedColor { color: v }),
        },
    }))
}

fn rect_segs([x, y, w, h]: [f64; 4], [rx, ry]: [f64; 2], out: &mut cap::Vec<Seg>)
    -> Result<(), SvgError<'static>> using alloc: Alloc<'_> {
    // A negative extent is not drawable and would invert the radius clamp.
    if w < 0.0 || h < 0.0 {
        return Ok(());
    }
    let (rx, ry) = (rx.clamp(0.0, w * 0.5), ry.clamp(0.0, h * 0.5));
    let (kx, ky) = (rx * KAPPA, ry * KAPPA);
    let (r, b) = (x + w, y + h);
    if rx == 0.0 || ry == 0.0 {
        let square = [Seg::Move([x, y]), Seg::Line([r, y]), Seg::Line([r, b]), Seg::Line([x, b]), Seg::Close];
        return out.try_extend_from_slice(&square).map_err(SvgError::Alloc);
    }
    let rounded = [
        Seg::Move([x + rx, y]),
        Seg::Line([r - rx, y]),
        Seg::Cubic([r - rx + kx, y], [r, y + ry - ky], [r, y + ry]),
        Seg::Line([r, b - ry]),
        Seg::Cubic([r, b - ry + ky], [r - rx + kx, b], [r - rx, b]),
        Seg::Line([x + rx, b]),
        Seg::Cubic([x + rx - kx, b], [x, b - ry + ky], [x, b - ry]),
        Seg::Line([x, y + ry]),
        Seg::Cubic([x, y + ry - ky], [x + rx - kx, y], [x + rx, y]),
        Seg::Close,
    ];
    out.try_extend_from_slice(&rounded).map_err(SvgError::Alloc)
}

fn ellipse_segs([cx, cy]: [f64; 2], [rx, ry]: [f64; 2], out: &mut cap::Vec<Seg>)
    -> Result<(), SvgError<'static>> using alloc: Alloc<'_> {
    let (kx, ky) = (rx * KAPPA, ry * KAPPA);
    let ellipse = [
        Seg::Move([cx + rx, cy]),
        Seg::Cubic([cx + rx, cy + ky], [cx + kx, cy + ry], [cx, cy + ry]),
        Seg::Cubic([cx - kx, cy + ry], [cx - rx, cy + ky], [cx - rx, cy]),
        Seg::Cubic([cx - rx, cy - ky], [cx - kx, cy - ry], [cx, cy - ry]),
        Seg::Cubic([cx + kx, cy - ry], [cx + rx, cy - ky], [cx + rx, cy]),
        Seg::Close,
    ];
    out.try_extend_from_slice(&ellipse).map_err(SvgError::Alloc)
}

struct PathLex<'a> {
    s: &'a [u8],
    i: usize,
}

impl PathLex<'_> {
    fn skip(&mut self) {
        while self.s.get(self.i).is_some_and(|c| c.is_ascii_whitespace() || *c == b',') {
            self.i += 1;
        }
    }

    fn command(&mut self) -> Option<u8> {
        self.skip();
        let c = *self.s.get(self.i)?;
        c.is_ascii_alphabetic().then(|| {
            self.i += 1;
            c
        })
    }

    fn more(&mut self) -> bool {
        self.skip();
        self.s.get(self.i).is_some_and(|c| c.is_ascii_digit() || matches!(c, b'-' | b'+' | b'.'))
    }

    fn number(&mut self) -> Result<f64, SvgError<'static>> {
        self.skip();
        let start = self.i;
        let at = |i: usize| self.s.get(i).copied().unwrap_or(0);
        let mut i = self.i;
        if matches!(at(i), b'-' | b'+') {
            i += 1;
        }
        let mut dot = false;
        while at(i).is_ascii_digit() || (at(i) == b'.' && !dot) {
            dot |= at(i) == b'.';
            i += 1;
        }
        if matches!(at(i), b'e' | b'E')
            && (at(i + 1).is_ascii_digit()
                || (matches!(at(i + 1), b'-' | b'+') && at(i + 2).is_ascii_digit()))
        {
            i += 2;
            while at(i).is_ascii_digit() {
                i += 1;
            }
        }
        self.i = i;
        core::str::from_utf8(self.s.get(start..i).ok_or(SvgError::PathNumber { at: start })?)
            .ok()
            .and_then(|t| t.parse::<f64>().ok())
            .filter(|v| v.is_finite())
            .ok_or(SvgError::PathNumber { at: start })
    }

    fn flag(&mut self) -> Result<bool, SvgError<'static>> {
        self.skip();
        let c = self.s.get(self.i).copied();
        self.i += 1;
        match c {
            Some(b'0') => Ok(false),
            Some(b'1') => Ok(true),
            Some(_) | None => Err(SvgError::ArcFlag { at: self.i - 1 }),
        }
    }
}

/// Path data `d` as absolute segments, pushed onto `out`.
fn parse_path_d(d: &str, out: &mut cap::Vec<Seg>) -> Result<(), SvgError<'static>> using alloc: Alloc<'_> {
    let mut lx = PathLex { s: d.as_bytes(), i: 0 };
    if d.trim().is_empty() {
        return Ok(());
    }
    let (mut cur, mut start) = ([0.0f64; 2], [0.0f64; 2]);
    let mut last_c: Option<(u8, [f64; 2])> = None;
    let mut cmd = lx.command().ok_or(SvgError::PathWithoutCommand)?;
    loop {
        let rel = cmd.is_ascii_lowercase();
        let up = cmd.to_ascii_uppercase();
        let [x0, y0] = cur;
        let [base_x, base_y] = if rel { cur } else { [0.0, 0.0] };
        let pt = |lx: &mut PathLex<'_>| -> Result<[f64; 2], SvgError<'static>> {
            Ok([base_x + lx.number()?, base_y + lx.number()?])
        };
        let reflect = |kind: u8| match last_c {
            Some((k, [x, y])) if k == kind => [2.0 * x0 - x, 2.0 * y0 - y],
            Some(_) | None => cur,
        };
        match up {
            b'M' => {
                let p = pt(&mut lx)?;
                push(out, Seg::Move(p))?;
                (cur, start) = (p, p);
                last_c = None;
                cmd = if rel { b'l' } else { b'L' };
                if lx.more() {
                    continue;
                }
            }
            b'L' => {
                let p = pt(&mut lx)?;
                push(out, Seg::Line(p))?;
                cur = p;
                last_c = None;
            }
            b'H' => {
                cur = [base_x + lx.number()?, y0];
                push(out, Seg::Line(cur))?;
                last_c = None;
            }
            b'V' => {
                cur = [x0, base_y + lx.number()?];
                push(out, Seg::Line(cur))?;
                last_c = None;
            }
            b'C' | b'S' => {
                let c1 = if up == b'C' { pt(&mut lx)? } else { reflect(b'C') };
                let c2 = pt(&mut lx)?;
                let p = pt(&mut lx)?;
                push(out, Seg::Cubic(c1, c2, p))?;
                cur = p;
                last_c = Some((b'C', c2));
            }
            b'Q' | b'T' => {
                let c = if up == b'Q' { pt(&mut lx)? } else { reflect(b'Q') };
                let p = pt(&mut lx)?;
                push(out, Seg::Quad(c, p))?;
                cur = p;
                last_c = Some((b'Q', c));
            }
            b'A' => {
                let (rx, ry, rot) = (lx.number()?, lx.number()?, lx.number()?);
                let (large, sweep) = (lx.flag()?, lx.flag()?);
                let p = pt(&mut lx)?;
                arc_cubics(cur, [rx, ry], rot, [large, sweep], p, out)?;
                cur = p;
                last_c = None;
            }
            b'Z' => {
                push(out, Seg::Close)?;
                cur = start;
                last_c = None;
            }
            _ => return Err(SvgError::PathCommand { command: char::from(cmd) }),
        }
        if up != b'Z' && lx.more() {
            continue;
        }
        match lx.command() {
            Some(c) => cmd = c,
            None if lx.i >= lx.s.len() => break,
            None => return Err(SvgError::PathStrayByte { at: lx.i }),
        }
    }
    Ok(())
}

/// The elliptical arc from `a` to `b` (SVG `A`: radii `r`, x-axis rotation, `[large, sweep]`
/// flags) as cubic segments of at most a quarter turn each, pushed onto `out`.
fn arc_cubics(
    a: [f64; 2],
    r: [f64; 2],
    rot_deg: f64,
    [large, sweep]: [bool; 2],
    b: [f64; 2],
    out: &mut cap::Vec<Seg>,
) -> Result<(), SvgError<'static>> using alloc: Alloc<'_> {
    let [ax, ay] = a;
    let [bx, by] = b;
    let [mut rx, mut ry] = r.map(f64::abs);
    if a == b {
        return Ok(());
    }
    if rx == 0.0 || ry == 0.0 {
        return push(out, Seg::Cubic(a, b, b));
    }
    let (sn, cs) = rot_deg.to_radians().sin_cos();
    let (hx, hy) = ((ax - bx) * 0.5, (ay - by) * 0.5);
    let (x1, y1) = (cs * hx + sn * hy, -sn * hx + cs * hy);
    let lam = (x1 * x1) / (rx * rx) + (y1 * y1) / (ry * ry);
    if lam > 1.0 {
        let k = lam.sqrt();
        rx *= k;
        ry *= k;
    }
    let num = (rx * rx * ry * ry - rx * rx * y1 * y1 - ry * ry * x1 * x1).max(0.0);
    let den = rx * rx * y1 * y1 + ry * ry * x1 * x1;
    let mut co = (num / den).sqrt();
    if large == sweep {
        co = -co;
    }
    let (cxp, cyp) = (co * rx * y1 / ry, -co * ry * x1 / rx);
    let (cx, cy) =
        (cs * cxp - sn * cyp + (ax + bx) * 0.5, sn * cxp + cs * cyp + (ay + by) * 0.5);
    let angle = |ux: f64, uy: f64, vx: f64, vy: f64| (ux * vy - uy * vx).atan2(ux * vx + uy * vy);
    let t1 = angle(1.0, 0.0, (x1 - cxp) / rx, (y1 - cyp) / ry);
    let mut dt = angle((x1 - cxp) / rx, (y1 - cyp) / ry, (-x1 - cxp) / rx, (-y1 - cyp) / ry);
    if !sweep && dt > 0.0 {
        dt -= core::f64::consts::TAU;
    } else if sweep && dt < 0.0 {
        dt += core::f64::consts::TAU;
    }
    let turns = dt.abs() / core::f64::consts::FRAC_PI_2;
    let n = 1 + u8::from(turns > 1.0) + u8::from(turns > 2.0) + u8::from(turns > 3.0);
    let step = dt / f64::from(n);
    let k = 4.0 / 3.0 * (step / 4.0).tan();
    let at = |t: f64| {
        let (s, c) = t.sin_cos();
        [cx + rx * c * cs - ry * s * sn, cy + rx * c * sn + ry * s * cs]
    };
    let dir = |t: f64| {
        let (s, c) = t.sin_cos();
        [-rx * s * cs - ry * c * sn, -rx * s * sn + ry * c * cs]
    };
    out.try_reserve(usize::from(n)).map_err(SvgError::Alloc)?;
    let mut p0 = a;
    for i in 0..n {
        let (ta, tb) = (t1 + step * f64::from(i), t1 + step * f64::from(i + 1));
        let p3 = if i + 1 == n { b } else { at(tb) };
        let [x0, y0] = p0;
        let [x3, y3] = p3;
        let ([dax, day], [dbx, dby]) = (dir(ta), dir(tb));
        push(
            out,
            Seg::Cubic([x0 + k * dax, y0 + k * day], [x3 - k * dbx, y3 - k * dby], p3),
        )?;
        p0 = p3;
    }
    Ok(())
}

// =============================================================================
// macOS CoreGraphics Retina RGBA8 Icon Atlas
// =============================================================================

pub const ICON_ATLAS_SIZE: usize = 512;

#[derive(Clone, Copy, Debug)]
pub struct IconSlot {
    pub x: usize,
    pub y: usize,
    pub w: usize,
    pub h: usize,
}

#[cfg(target_os = "macos")]
impl IconSlot {
    fn glyph(self, [x, y, w, h]: [f32; 4], color: [f32; 4], clip_id: u32) -> blaze_ui::shaders::GlyphInst {
        let inv = 1.0 / crate::count_f32(ICON_ATLAS_SIZE);
        blaze_ui::shaders::GlyphInst {
            rect: [x, y, x + w, y + h],
            uv: [
                crate::count_f32(self.x) * inv,
                crate::count_f32(self.y) * inv,
                crate::count_f32(self.x.saturating_add(self.w)) * inv,
                crate::count_f32(self.y.saturating_add(self.h)) * inv,
            ],
            color,
            clip_info: [clip_id, 0, 0, 0],
        }
    }
}

#[cfg(target_os = "macos")]
pub struct IconAtlas {
    cell_px: usize,
    slots: HashMap<&'static str, Option<IconSlot>>,
    emoji_slots: HashMap<(String, usize), Option<IconSlot>>,
    custom_slots: HashMap<(String, u64, usize, usize), Option<IconSlot>>,
    next_x: usize,
    next_y: usize,
    row_h: usize,
    /// Newly rasterized `(slot, straight RGBA8 bytes)` waiting for Metal upload.
    pub pending: Vec<(IconSlot, Vec<u8>)>,
    /// Where an icon's SVG is parsed while it is rasterized (the parse is dropped after).
    alloc: Alloc<'static>,
}

#[cfg(target_os = "macos")]
impl IconAtlas {
    /// An empty atlas for a backing `scale`, parsing icons in `alloc` as they are first drawn.
    pub fn new(scale: f64, alloc: Alloc<'static>) -> Self {
        let cell_px = crate::pixel_count((16.0 * scale.max(1.0)).round().clamp(16.0, 64.0));
        Self {
            cell_px,
            slots: HashMap::new(),
            emoji_slots: HashMap::new(),
            custom_slots: HashMap::new(),
            next_x: 0,
            next_y: 0,
            row_h: 0,
            pending: Vec::new(),
            alloc,
        }
    }

    /// Start over at a new backing `scale` (a display change or a zoom): every slot is
    /// rasterized again when next drawn, in the same allocator.
    pub fn rescale(&mut self, scale: f64) {
        *self = IconAtlas::new(scale, self.alloc);
    }

    pub fn rasterize_quads(
        &mut self,
        quads: &[crate::view::IconQuad],
    ) -> Vec<blaze_ui::shaders::GlyphInst> {
        let mut out = Vec::with_capacity(quads.len().min(4096));
        for q in quads {
            let Some(slot) = self.slot(q.name) else {
                continue;
            };
            out.push(slot.glyph([q.x, q.y, q.w, q.h], [1.0, 1.0, 1.0, q.alpha], q.clip_id));
        }
        out
    }

    /// Rasterize full-color Apple Color Emoji / custom Unicode symbols (e.g. `"🦑"`, `"👋🌎"`)
    /// directly into the RGBA8 Metal icon atlas and append their quads into `out`.
    pub fn rasterize_emoji_quads_into(
        &mut self,
        quads: &[crate::view::EmojiQuad],
        out: &mut Vec<blaze_ui::shaders::GlyphInst>,
    ) {
        for q in quads {
            if q.text.is_empty() || q.h <= 0.0 {
                continue;
            }
            let aspect = (q.w / q.h).clamp(0.8, 6.0);
            let w_px = crate::pixel_count((crate::count_f32(self.cell_px) * aspect).round().clamp(16.0, 224.0));
            let Some(slot) = self.emoji_slot(&q.text, w_px) else {
                continue;
            };
            out.push(slot.glyph([q.x, q.y, q.w, q.h], [1.0, 1.0, 1.0, q.alpha], q.clip_id));
        }
    }

    /// Rasterize custom symbols registered via the Blaze Terminal API (SVG, in-memory font glyph,
    /// PNG bitmap, or composite text) into the RGBA8 Metal icon atlas and append their quads into `out`.
    pub fn rasterize_custom_symbol_quads_into(
        &mut self,
        quads: &[crate::view::CustomSymbolQuad],
        out: &mut Vec<blaze_ui::shaders::GlyphInst>,
    ) {
        for q in quads {
            if q.name.is_empty() || q.w <= 0.0 || q.h <= 0.0 {
                continue;
            }
            let Some(sym) = crate::term_server::lookup_global_symbol(&q.name) else {
                continue;
            };
            let h_px = self.cell_px;
            let aspect = (q.w / q.h).clamp(0.5, 4.0);
            let w_px = crate::pixel_count((crate::count_f32(h_px) * aspect).round().clamp(16.0, 256.0));
            let Some(slot) = self.custom_symbol_slot(&sym, w_px, h_px) else {
                continue;
            };
            let color = if let Some([r, g, b, a]) = q.tint {
                [r, g, b, a * q.alpha]
            } else {
                [1.0, 1.0, 1.0, q.alpha]
            };
            out.push(slot.glyph([q.x, q.y, q.w, q.h], color, q.clip_id));
        }
    }

    fn custom_symbol_slot(
        &mut self,
        sym: &crate::term_server::SymbolSnapshot,
        w_px: usize,
        h_px: usize,
    ) -> Option<IconSlot> {
        let key = (sym.name.clone(), sym.revision, w_px, h_px);
        if let Some(&cached) = self.custom_slots.get(&key) {
            return cached;
        }
        let rgba = match &sym.source {
            // Report an invalid symbol once per cached revision and size.
            crate::term_server::SymbolSourceSnapshot::Svg { markup, monochrome } => {
                let parsed = with alloc = self.alloc { parse_svg(markup) };
                match parsed {
                    Ok(art) => rasterize_svg_art_rgba(art.inner(), w_px, h_px, *monochrome),
                    Err(e) => {
                        eprintln!("blaze-shell: SVG symbol `{}` failed to parse: {}", sym.name, blaze_text::Shown(e));
                        None
                    }
                }
            }
            crate::term_server::SymbolSourceSnapshot::FontGlyph {
                font_name,
                font_data,
                codepoint,
                tint,
            } => crate::image_atlas::rasterize_custom_font_glyph_rgba(
                font_name.as_deref(),
                font_data.as_deref(),
                *codepoint,
                w_px,
                h_px,
                *tint,
            ),
            crate::term_server::SymbolSourceSnapshot::Png { data } => {
                crate::image_atlas::rasterize_png_bytes_rgba(data, w_px, h_px)
            }
            crate::term_server::SymbolSourceSnapshot::Text { text } => {
                crate::image_atlas::rasterize_coretext_rgba(text, w_px, h_px)
            }
        };
        let slot = rgba.and_then(|bytes| self.enqueue(w_px, h_px, bytes));
        self.custom_slots.insert(key, slot);
        slot
    }

    fn enqueue(&mut self, w_px: usize, h_px: usize, rgba: Vec<u8>) -> Option<IconSlot> {
        if w_px == 0 || h_px == 0 || w_px.checked_mul(h_px)?.checked_mul(4)? != rgba.len() {
            return None;
        }
        let step_w = w_px.checked_add(2)?;
        let step_h = h_px.checked_add(2)?;
        if step_w > ICON_ATLAS_SIZE || step_h > ICON_ATLAS_SIZE {
            return None;
        }
        if self.next_x + step_w > ICON_ATLAS_SIZE {
            self.next_x = 0;
            self.next_y += self.row_h;
            self.row_h = 0;
        }
        if self.next_y + step_h > ICON_ATLAS_SIZE {
            return None;
        }
        let slot = IconSlot { x: self.next_x + 1, y: self.next_y + 1, w: w_px, h: h_px };
        self.next_x += step_w;
        self.row_h = self.row_h.max(step_h);
        self.pending.push((slot, rgba));
        Some(slot)
    }

    fn emoji_slot(&mut self, text: &str, w_px: usize) -> Option<IconSlot> {
        let key = (text.to_owned(), w_px);
        if let Some(&cached) = self.emoji_slots.get(&key) {
            return cached;
        }
        let h_px = self.cell_px;
        let s = crate::image_atlas::rasterize_coretext_rgba(text, w_px, h_px)
            .and_then(|rgba| self.enqueue(w_px, h_px, rgba));
        self.emoji_slots.insert(key, s);
        s
    }

    fn slot(&mut self, name: &'static str) -> Option<IconSlot> {
        if let Some(&cached) = self.slots.get(name) {
            return cached;
        }
        let s = self.rasterize(name);
        self.slots.insert(name, s);
        s
    }

    fn rasterize(&mut self, name: &'static str) -> Option<IconSlot> {
        let art = match parse_vendored_svg(name, self.alloc)? {
            Ok(art) => art,
            Err(e) => {
                eprintln!("blaze-shell: cannot load icon `{name}`: {}", blaze_text::Shown(e));
                return None;
            }
        };
        let sz = self.cell_px;
        let buf = rasterize_svg_art_rgba(art.inner(), sz, sz, false)?;
        self.enqueue(sz, sz, buf)
    }
}

/// Rasterize a parsed [`SvgArt`] at Retina resolution (`w_px x h_px`) into straight-RGBA8 bytes
/// using CoreGraphics. When `monochrome` is true, every fill/stroke renders white RGB while
/// preserving layer alpha so Metal's `GlyphInst.color` tints it on the GPU.
#[cfg(target_os = "macos")]
fn rasterize_svg_art_rgba(
    art: &SvgArt,
    w_px: usize,
    h_px: usize,
    monochrome: bool,
) -> Option<Vec<u8>> {
    let [vx, vy, vw, vh] = art.view;
    if w_px == 0 || h_px == 0 || vw <= 0.0 || vh <= 0.0 {
        return None;
    }

    use objc2_core_graphics::{CGContext, CGLineCap, CGLineJoin};
    let width = f64::from(u32::try_from(w_px).ok()?);
    let height = f64::from(u32::try_from(h_px).ok()?);
    crate::image_atlas::with_rgba_bitmap(w_px, h_px, |ctx| {
        CGContext::set_should_antialias(Some(ctx), true);
        CGContext::set_allows_antialiasing(Some(ctx), true);
        CGContext::set_line_cap(Some(ctx), CGLineCap::Round);
        CGContext::set_line_join(Some(ctx), CGLineJoin::Round);

        let s = (width / vw).min(height / vh);
        let ox = (width - vw * s) * 0.5 - vx * s;
        let oy = (height - vh * s) * 0.5 - vy * s;
        // CoreGraphics origin is bottom-left; SVG y goes down, so flip y into [0, h_px].
        let map = |[x, y]: [f64; 2]| -> (f64, f64) { (ox + x * s, height - (oy + y * s)) };

        let color = |ink: [f32; 4]| {
            if monochrome {
                let [_, _, _, alpha] = ink;
                [1.0, 1.0, 1.0, f64::from(alpha)]
            } else {
                ink.map(f64::from)
            }
        };
        for layer in art.layers.iter() {
            let emit_path = |ctx: &CGContext| {
                CGContext::begin_path(Some(ctx));
                for seg in layer.segs.iter() {
                    match *seg {
                        Seg::Move(p) => {
                            let (x, y) = map(p);
                            CGContext::move_to_point(Some(ctx), x, y);
                        }
                        Seg::Line(p) => {
                            let (x, y) = map(p);
                            CGContext::add_line_to_point(Some(ctx), x, y);
                        }
                        Seg::Quad(c, p) => {
                            let (cx, cy) = map(c);
                            let (x, y) = map(p);
                            CGContext::add_quad_curve_to_point(Some(ctx), cx, cy, x, y);
                        }
                        Seg::Cubic(c1, c2, p) => {
                            let (x1, y1) = map(c1);
                            let (x2, y2) = map(c2);
                            let (x, y) = map(p);
                            CGContext::add_curve_to_point(Some(ctx), x1, y1, x2, y2, x, y);
                        }
                        Seg::Close => CGContext::close_path(Some(ctx)),
                    }
                }
            };

            if let Some(ink) = layer.fill {
                emit_path(ctx);
                let [r, g, b, a] = color(ink);
                CGContext::set_rgb_fill_color(Some(ctx), r, g, b, a);
                if layer.even_odd {
                    CGContext::eo_fill_path(Some(ctx));
                } else {
                    CGContext::fill_path(Some(ctx));
                }
            }
            if let Some((ink, w)) = layer.stroke {
                emit_path(ctx);
                let [r, g, b, a] = color(ink);
                CGContext::set_rgb_stroke_color(Some(ctx), r, g, b, a);
                CGContext::set_line_width(Some(ctx), (w * s).max(0.75));
                CGContext::stroke_path(Some(ctx));
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::{Seg, SvgError, icon_name_for_file, parse_color, parse_svg};

    fn refused(svg: &str) -> SvgError<'_> {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        let parsed = with alloc = erased.handle() { parse_svg(svg) };
        let error = match parsed {
            Ok(_) => panic!("parsed, wanted a refusal: {svg}"),
            Err(e) => e,
        };
        if let Err(leak) = counting.check() {
            panic!("malformed SVG left live allocations: {leak:?}");
        }
        error
    }

    #[test]
    fn layer_and_segment_allocation_failures_release_partial_art() {
        let svg = r#"<svg viewBox="0 0 16 16"><path d="M1 1 L2 2"/><circle r="3"/></svg>"#;
        let events = blaze_own::testing::every_failure(&blaze_own::testing::heap().alloc(), |allocator| {
            let erased = blaze_own::Erased::new(allocator);
            let parsed = with alloc = erased.handle() { parse_svg(svg) };
            match parsed {
                Ok(art) => {
                    assert_eq!(art.inner().layers.len(), 2);
                    Ok(())
                }
                Err(SvgError::Alloc(why)) => Err(why),
                Err(error) => panic!("{}", blaze_text::Shown(error)),
            }
        });
        let events = match events {
            Ok(events) => events,
            Err(error) => panic!("SVG allocation failure must release all layers and segments: {error:?}"),
        };
        assert!(events >= 3);
    }

    #[test]
    fn each_malformed_piece_is_named() {
        assert!(refused("<svg>") == SvgError::NoViewBox);
        assert!(refused(r#"<svg viewBox="0 0 16">"#) == SvgError::ViewBoxCount { found: 3 });
        assert!(refused(r#"<svg viewBox="0 0 16 16 1">"#) == SvgError::ViewBoxCount { found: 5 });
        assert!(refused(r#"<svg viewBox="0 0 x 16">"#) == SvgError::ViewBoxNumber { token: "x" });
        assert!(refused(r#"<svg viewBox="0 0 16 16"><path/>"#) == SvgError::PathWithoutD);
        assert!(refused(r#"<svg viewBox="0 0 16 16"><path d="M1 1 X2"/>"#) == SvgError::PathCommand { command: 'X' });
        assert!(
            refused(r#"<svg viewBox="0 0 16 16"><rect width="w"/>"#)
                == SvgError::NotANumber { tag: "rect", attr: "width", value: "w" }
        );
        assert!(
            refused(r##"<svg viewBox="0 0 16 16"><line/><circle r="3" fill="#12"/>"##)
                == SvgError::UnsupportedColor { color: "#12" }
        );
        assert!(refused(r#"<svg viewBox="0 0 16 16"><rect x=1/>"#) == SvgError::AttrUnquoted { name: "x" });
        assert!(refused("<!-- open") == SvgError::Unclosed { open: "<!--" });
        assert!(refused(r#"<svg viewBox="0 0 16 16"><path"#) == SvgError::UnclosedTag);
        assert!(refused("") == SvgError::NoSvg);
    }

    #[test]
    fn short_hex_is_the_doubled_long_form_and_names_ignore_case() {
        assert!(parse_color("#abc") == parse_color("#aabbcc"));
        assert!(parse_color("#ABC") == parse_color("#aabbcc"));
        assert_eq!(icon_name_for_file("CARGO.TOML", Some("file")), "cargo_toml");
        assert_eq!(icon_name_for_file("Main.RS", Some("file")), "rust_dark");
        assert_eq!(icon_name_for_file("LICENSE-MIT", Some("file")), "text_dark");
        assert_eq!(icon_name_for_file("Dockerfile.dev", Some("file")), "docker_dark");
        assert_eq!(icon_name_for_file("notes~", Some("file")), "backup_dark");
        assert_eq!(icon_name_for_file("README", Some("file")), "text_dark");
    }

    #[test]
    fn arcs_and_shapes_become_segments() {
        let alloc = blaze_own::testing::heap().alloc();
        let svg = r#"<svg viewBox="0 0 16 16"><path d="M2 8 A6 6 0 1 1 14 8 Z"/><circle cx="8" cy="8" r="2"/></svg>"#;
        let parsed = with alloc = alloc { parse_svg(svg) };
        let art = match parsed {
            Ok(art) => art,
            Err(e) => panic!("{}", blaze_text::Shown(e)),
        };
        assert_eq!(art.inner().layers.len(), 2);
        // A half turn is two or three cubics (rounding at the quarter-turn split) between the
        // move and the close.
        let mut layers = art.inner().layers.iter();
        let Some(layer) = layers.next() else { panic!("missing arc layer") };
        let arc = &layer.segs;
        assert!(arc.len() == 4 || arc.len() == 5, "{} segments", arc.len());
        let mut segments = arc.iter();
        assert!(segments.next() == Some(&Seg::Move([2.0, 8.0])));
        assert!(segments.next_back() == Some(&Seg::Close));
        assert!(segments.all(|s| matches!(s, Seg::Cubic(..))));
        let Some(circle) = layers.next() else { panic!("missing circle layer") };
        assert_eq!(circle.segs.len(), 6);
    }
}
