//! Linker-defined names for Rust-only exports.

/// Rust `#[link_name]` marker that suppresses platform name mangling.
pub(crate) const VERBATIM: u8 = 1;

use crate::input::Platform;

/// A linker-defined name, parsed: what [`of`] read from the name's bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Synthetic<'n> {
    /// `___dso_handle` (Mach-O), `__dso_handle` (ELF): the image's header.
    DsoHandle,
    /// `__mh_dylib_header`: the header of a dylib image.
    DylibHeader,
    /// The header of an image of another kind than a dylib: `kind` names it (an executable's
    /// `__mh_execute_header`, a bundle's `__mh_bundle_header`). Refused in this image.
    OtherHeader { kind: &'static str },
    /// Section boundary symbol: Mach-O `section$start$<segment>$<section>` / `section$end$...`,
    /// or ELF `__start_<section>` / `__stop_<section>` (with `segment = b""`).
    Section { segment: &'n [u8], section: &'n [u8], end: bool },
    /// `segment$start$<segment>` or `segment$end$<segment>`.
    Segment { segment: &'n [u8], end: bool },
}

/// `name` as a linker-defined name of `platform`'s images (platform-mangled spelling, with optional
/// leading `VERBATIM` `0x01`), or `None` for an ordinary name.
pub fn of(platform: Platform, name: &[u8]) -> Option<Synthetic<'_>> {
    match platform {
        Platform::LinuxArm64 | Platform::LinuxX86_64 => elf(name),
        Platform::WindowsArm64 | Platform::WindowsX86_64 => None,
        Platform::MacosArm64 => macho(name),
    }
}

/// `name` as a linker-defined name from an unmangled Rust `extern` / `#[link_name]` declaration
/// (no extra Mach-O leading `_`, unless prefixed with `VERBATIM` `0x01`), or `None` for an
/// ordinary external name.
pub fn of_unmangled(platform: Platform, name: &[u8]) -> Option<Synthetic<'_>> {
    match platform {
        Platform::LinuxArm64 | Platform::LinuxX86_64 => elf(name),
        Platform::WindowsArm64 | Platform::WindowsX86_64 => None,
        Platform::MacosArm64 => {
            if let Some(rest) = name.strip_prefix(&[VERBATIM]) {
                return macho(rest);
            }
            match name {
                b"__dso_handle" => Some(Synthetic::DsoHandle),
                b"_mh_dylib_header" => Some(Synthetic::DylibHeader),
                b"_mh_execute_header" => Some(Synthetic::OtherHeader { kind: "an executable" }),
                b"_mh_bundle_header" => Some(Synthetic::OtherHeader { kind: "a bundle" }),
                _ => macho(name),
            }
        }
    }
}

/// GNU ld / lld ELF rule: an output section gets `__start_<sec>` / `__stop_<sec>` iff `<sec>` is
/// representable as a C identifier (`[A-Za-z_][A-Za-z0-9_]*`).
fn is_c_identifier(name: &[u8]) -> bool {
    let Some((&first, rest)) = name.split_first() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == b'_') && rest.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_')
}

fn elf(name: &[u8]) -> Option<Synthetic<'_>> {
    let name = name.strip_prefix(&[VERBATIM]).unwrap_or(name);
    if name == b"__dso_handle" {
        return Some(Synthetic::DsoHandle);
    }
    if let Some(sec) = name.strip_prefix(b"__start_") {
        return is_c_identifier(sec).then_some(Synthetic::Section { segment: b"", section: sec, end: false });
    }
    if let Some(sec) = name.strip_prefix(b"__stop_") {
        return is_c_identifier(sec).then_some(Synthetic::Section { segment: b"", section: sec, end: true });
    }
    None
}

fn macho(name: &[u8]) -> Option<Synthetic<'_>> {
    let name = name.strip_prefix(&[VERBATIM]).unwrap_or(name);
    match name {
        b"___dso_handle" => return Some(Synthetic::DsoHandle),
        b"__mh_dylib_header" => return Some(Synthetic::DylibHeader),
        b"__mh_execute_header" => return Some(Synthetic::OtherHeader { kind: "an executable" }),
        b"__mh_bundle_header" => return Some(Synthetic::OtherHeader { kind: "a bundle" }),
        _ => {}
    }
    // Accept both verbatim `section$start$...` (from `\x01` / `__asm`) and C-mangled `_section$start$...`.
    let boundary = name.strip_prefix(b"_").unwrap_or(name);
    if let Some(rest) = boundary.strip_prefix(b"section$start$") {
        return section(rest, false);
    }
    if let Some(rest) = boundary.strip_prefix(b"section$end$") {
        return section(rest, true);
    }
    if let Some(rest) = boundary.strip_prefix(b"segment$start$") {
        return segment(rest, false);
    }
    if let Some(rest) = boundary.strip_prefix(b"segment$end$") {
        return segment(rest, true);
    }
    None
}

/// `<segment>$<section>`, both non-empty (a segment name holds no `$`).
fn section(rest: &[u8], end: bool) -> Option<Synthetic<'_>> {
    let separator = rest.iter().position(|&b| b == b'$')?;
    let segment = &rest[..separator];
    let section = &rest[separator + 1..];
    (!segment.is_empty() && !section.is_empty()).then_some(Synthetic::Section { segment, section, end })
}

/// `<segment>`, non-empty, with no `$`.
fn segment(rest: &[u8], end: bool) -> Option<Synthetic<'_>> {
    (!rest.is_empty() && !rest.contains(&b'$')).then_some(Synthetic::Segment { segment: rest, end })
}

