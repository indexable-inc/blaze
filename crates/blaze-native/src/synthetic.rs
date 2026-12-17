//! The names a linker defines itself: no object of the link defines them, the linker gives each
//! an address in the image it writes (NATIVE.md 3.3). One closed table: a name is one of these
//! or it is an ordinary name (defined by a member, a Rust word, or an import).
//!
//! What each is, as lld's MachO port and ld64 make them. Read from memory of lld's source
//! (`lld/MachO/Driver.cpp` `createSyntheticSymbols`, `lld/MachO/SymbolTable.cpp`
//! `handleSectionBoundarySymbol` / `handleSegmentBoundarySymbol`, `lld/ELF/Writer.cpp`
//! `addReservedSymbols`); NOT checked against the source in this tree (none is vendored, and
//! this lane has no network): each row says so where it matters.
//!
//! | name (as the symbol table spells it) | platform | address |
//! |---|---|---|
//! | `___dso_handle` | Mach-O | the image's Mach-O header (address 0 of the image): C and C++ static initializers pass it to `__cxa_atexit`, tying a destructor to its image. lld: a private-extern header symbol in every output kind |
//! | `__mh_dylib_header` | Mach-O | the header too, defined only in a dylib, which this image is (W4 native_dylib.rs) |
//! | `__mh_execute_header` | Mach-O | an executable's header: refused by name in a dylib image |
//! | `__mh_bundle_header` | Mach-O | a bundle's header: refused by name in a dylib image |
//! | `section$start$<seg>$<sect>`, `section$end$<seg>$<sect>` | Mach-O | ld64's boundary names: the first byte, and the byte past the last, of the laid section `<seg>,<sect>` (with optional leading `\x01` or `_` for Rust `#[link_name]`). Synthesizes a 0-byte empty range `[at, at)` when no input defines the section, matching lld/ld64 for empty `linkme` distributed slices |
//! | `segment$start$<seg>`, `segment$end$<seg>` | Mach-O | the bounds of segment `<seg>` of the written dylib: `__TEXT`, `__DATA_CONST` (the GOT, when there is one), `__DATA` (native_dylib.rs's segment table) |
//! | `__dso_handle` | ELF | the image's ELF header (address 0), hidden (lld ELF: `ElfSym`, `__dso_handle` at the ELF header) |
//! | `__start_<sec>`, `__stop_<sec>` | ELF | GNU ld / lld ELF section encapsulation symbols for any valid C-identifier section name `<sec>` (with optional leading `\x01`): the first byte, and the byte past the last, of the contiguous merged `<sec>` section, or an empty 0-byte range `[at, at)` when 0 elements are present (`linkme` `#[distributed_slice]`) |
//!
//! The table is consulted only for a name that no pulled member defines and no Rust word is
//! (resolve.rs `finish`): a member defining one of these names wins, as a definition does in
//! lld (a synthetic symbol is added only where the name is still undefined).

use crate::Platform;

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
        Platform::MacosArm64 => macho(name),
    }
}

/// `name` as a linker-defined name from an unmangled Rust `extern` / `#[link_name]` declaration
/// (no extra Mach-O leading `_`, unless prefixed with `VERBATIM` `0x01`), or `None` for an
/// ordinary external name.
pub fn of_unmangled(platform: Platform, name: &[u8]) -> Option<Synthetic<'_>> {
    match platform {
        Platform::LinuxArm64 | Platform::LinuxX86_64 => elf(name),
        Platform::MacosArm64 => {
            if let Some(rest) = name.strip_prefix(&[crate::resolve::VERBATIM]) {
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

/// A glibc `libc_nonshared.a` stub synthesized into an ELF shared object on Linux ARM64.
///
/// On glibc Linux, `libc.so` is a linker script grouping `libc.so.6` with static archive
/// `libc_nonshared.a`. Its members (`pthread_atfork`, `atexit`, `at_quick_exit`,
/// `__stack_chk_fail_local`) are `STV_HIDDEN` static wrappers that pass the defining DSO's own
/// `__dso_handle` to dynamic symbols in `libc.so.6`, so `dlsym` cannot find them in `libc.so.6`.
/// Synthesizing these stubs inside each guest ELF image gives the image its own DSO-bound
/// exports (passing its own `__dso_handle`, ELF header at address 0) without a host sysroot.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum NonsharedStub {
    /// `pthread_atfork` / `__pthread_atfork`: forwards `(x0, x1, x2, __dso_handle)` to `__register_atfork`.
    PthreadAtfork,
    /// `atexit`: forwards `(x0, NULL, __dso_handle)` to `__cxa_atexit`.
    Atexit,
    /// `at_quick_exit`: forwards `(x0, __dso_handle)` to `__cxa_at_quick_exit`.
    AtQuickExit,
    /// `__stack_chk_fail_local`: tail-calls `__stack_chk_fail`.
    StackChkFailLocal,
}

impl NonsharedStub {
    /// Every glibc `libc_nonshared.a` stub, in deterministic layout order.
    pub const ALL: [NonsharedStub; 4] = [
        NonsharedStub::PthreadAtfork,
        NonsharedStub::Atexit,
        NonsharedStub::AtQuickExit,
        NonsharedStub::StackChkFailLocal,
    ];

    /// Matches a symbol name to its Linux glibc `libc_nonshared.a` stub, if any.
    pub fn of(platform: Platform, name: &[u8]) -> Option<NonsharedStub> {
        if !platform.is_linux() {
            return None;
        }
        match name {
            b"pthread_atfork" | b"__pthread_atfork" => Some(NonsharedStub::PthreadAtfork),
            b"atexit" => Some(NonsharedStub::Atexit),
            b"at_quick_exit" => Some(NonsharedStub::AtQuickExit),
            b"__stack_chk_fail_local" => Some(NonsharedStub::StackChkFailLocal),
            _ => None,
        }
    }

    /// The dynamic symbol in `libc.so.6`, exported alias name(s), and encoded AArch64 stub size.
    const fn info(self) -> (&'static [u8], &'static [&'static [u8]], u64) {
        match self {
            NonsharedStub::PthreadAtfork => (b"__register_atfork", &[b"pthread_atfork", b"__pthread_atfork"], 20),
            NonsharedStub::Atexit => (b"__cxa_atexit", &[b"atexit"], 24),
            NonsharedStub::AtQuickExit => (b"__cxa_at_quick_exit", &[b"at_quick_exit"], 20),
            NonsharedStub::StackChkFailLocal => (b"__stack_chk_fail", &[b"__stack_chk_fail_local"], 12),
        }
    }

    /// Whether this stub passes the image's `__dso_handle` (loaded from its GOT cell).
    pub const fn needs_dso_handle(self) -> bool {
        !matches!(self, NonsharedStub::StackChkFailLocal)
    }

    /// The dynamic symbol in `libc.so.6` that this stub tail-calls through the GOT.
    pub const fn backing(self) -> &'static [u8] {
        self.info().0
    }

    /// The ELF symbol name(s) exported at this stub's address.
    pub const fn export_names(self) -> &'static [&'static [u8]] {
        self.info().1
    }

    /// The encoded AArch64 stub size in bytes (4-byte aligned).
    pub const fn len(self) -> u64 {
        self.info().2
    }

    /// The encoded stub size in bytes for `platform`.
    pub const fn len_for(self, platform: Platform) -> u64 {
        if platform.is_x86_64() {
            match self {
                NonsharedStub::PthreadAtfork | NonsharedStub::Atexit | NonsharedStub::AtQuickExit => 16,
                NonsharedStub::StackChkFailLocal => 8,
            }
        } else {
            self.len()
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
    let name = name.strip_prefix(&[crate::resolve::VERBATIM]).unwrap_or(name);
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
    let name = name.strip_prefix(&[crate::resolve::VERBATIM]).unwrap_or(name);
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
    let mut parts = rest.splitn(2, |&b| b == b'$');
    let segment = parts.next()?;
    let section = parts.next()?;
    (!segment.is_empty() && !section.is_empty()).then_some(Synthetic::Section { segment, section, end })
}

/// `<segment>`, non-empty, with no `$`.
fn segment(rest: &[u8], end: bool) -> Option<Synthetic<'_>> {
    (!rest.is_empty() && !rest.contains(&b'$')).then_some(Synthetic::Segment { segment: rest, end })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each row of the table parses to what it is, and a near miss stays an ordinary name.
    #[test]
    fn the_table_parses_each_name_and_nothing_else() {
        let mac = |n: &'static [u8]| of(Platform::MacosArm64, n);
        assert_eq!(mac(b"___dso_handle"), Some(Synthetic::DsoHandle));
        assert_eq!(mac(b"__mh_dylib_header"), Some(Synthetic::DylibHeader));
        assert_eq!(mac(b"__mh_execute_header"), Some(Synthetic::OtherHeader { kind: "an executable" }));
        assert_eq!(mac(b"section$start$__DATA$__mod_init_func"), Some(Synthetic::Section { segment: b"__DATA", section: b"__mod_init_func", end: false }));
        assert_eq!(mac(b"section$end$__TEXT$__cstring"), Some(Synthetic::Section { segment: b"__TEXT", section: b"__cstring", end: true }));
        assert_eq!(mac(b"\x01section$start$__DATA$__linkme"), Some(Synthetic::Section { segment: b"__DATA", section: b"__linkme", end: false }));
        assert_eq!(mac(b"\x01section$end$__DATA$__linkme"), Some(Synthetic::Section { segment: b"__DATA", section: b"__linkme", end: true }));
        assert_eq!(mac(b"_section$start$__DATA$__linkme"), Some(Synthetic::Section { segment: b"__DATA", section: b"__linkme", end: false }));
        assert_eq!(mac(b"_section$end$__DATA$__linkme"), Some(Synthetic::Section { segment: b"__DATA", section: b"__linkme", end: true }));
        assert_eq!(mac(b"segment$end$__DATA"), Some(Synthetic::Segment { segment: b"__DATA", end: true }));
        // Controls: the ELF spelling on Mach-O, a boundary with no section, a plain C name.
        assert_eq!(mac(b"__dso_handle"), None);
        assert_eq!(mac(b"__start_linkme_ITEMS"), None);
        assert_eq!(mac(b"section$start$__DATA"), None);
        assert_eq!(mac(b"segment$start$__DATA$__data"), None);
        assert_eq!(mac(b"_dso_handle_user"), None);
        assert_eq!(of(Platform::LinuxArm64, b"__dso_handle"), Some(Synthetic::DsoHandle));
        assert_eq!(of(Platform::LinuxArm64, b"___dso_handle"), None);
        assert_eq!(
            of(Platform::LinuxArm64, b"__start_linkme_ITEMS"),
            Some(Synthetic::Section { segment: b"", section: b"linkme_ITEMS", end: false })
        );
        assert_eq!(
            of(Platform::LinuxArm64, b"__stop_linkme_ITEMS"),
            Some(Synthetic::Section { segment: b"", section: b"linkme_ITEMS", end: true })
        );
        assert_eq!(
            of(Platform::LinuxArm64, b"\x01__start_linkm2_ITEMS"),
            Some(Synthetic::Section { segment: b"", section: b"linkm2_ITEMS", end: false })
        );
        assert_eq!(of(Platform::LinuxArm64, b"__start_"), None);
        assert_eq!(of(Platform::LinuxArm64, b"__stop_"), None);
        assert_eq!(of(Platform::LinuxArm64, b"__start_.rodata"), None);
        assert_eq!(of(Platform::LinuxArm64, b"__start_1bad"), None);
        assert_eq!(of(Platform::LinuxArm64, b"section$start$__DATA$__linkme"), None);
        assert_eq!(of_unmangled(Platform::MacosArm64, b"__dso_handle"), Some(Synthetic::DsoHandle));
        assert_eq!(
            of_unmangled(Platform::MacosArm64, b"\x01section$start$__DATA$__linkme"),
            Some(Synthetic::Section { segment: b"__DATA", section: b"__linkme", end: false })
        );

        assert_eq!(NonsharedStub::of(Platform::LinuxArm64, b"pthread_atfork"), Some(NonsharedStub::PthreadAtfork));
        assert_eq!(NonsharedStub::of(Platform::LinuxArm64, b"__pthread_atfork"), Some(NonsharedStub::PthreadAtfork));
        assert_eq!(NonsharedStub::of(Platform::LinuxArm64, b"atexit"), Some(NonsharedStub::Atexit));
        assert_eq!(NonsharedStub::of(Platform::LinuxArm64, b"at_quick_exit"), Some(NonsharedStub::AtQuickExit));
        assert_eq!(NonsharedStub::of(Platform::LinuxArm64, b"__stack_chk_fail_local"), Some(NonsharedStub::StackChkFailLocal));
        assert_eq!(NonsharedStub::of(Platform::MacosArm64, b"pthread_atfork"), None);
        assert_eq!(NonsharedStub::of(Platform::LinuxArm64, b"puts"), None);
    }
}
