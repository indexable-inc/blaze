//! What the host's memory offers, as one plain value: the process's huge-page choice
//! (`BLAZE_HUGE_PAGES`) and Linux's overcommit mode, transparent huge page policy and
//! 2 MiB hugetlb pool size.
//!
//! A caller with both THP settings can use [`ThpSetting::from_settings`] at boot
//! and pass [`HostMemory`] to [`huge::chosen_in`](crate::huge::chosen_in).
//! [`huge::chosen`](crate::huge::chosen) reads `enabled` through the OS layer and
//! picks up `defrag` in [`ThpSetting::parse`]. Each later
//! [`Region::reserve_huge`](crate::Region::reserve_huge) takes the choice made then.

/// Which pages a region that asks for huge pages is made of, as the process chose it
/// (`BLAZE_HUGE_PAGES`; huge.rs's table says what each costs).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HugeChoice {
    /// Unset, empty or `transparent`: Linux's transparent huge pages where the host offers
    /// them, else base pages.
    Transparent,
    /// `reserved`: Linux's hugetlb pool, which must have pages.
    Reserved,
    /// `off`: base pages only, to measure what huge pages save.
    Never,
}

impl HugeChoice {
    /// The choice when the variable is not set.
    pub const UNSET: HugeChoice = HugeChoice::Transparent;

    /// The choice the variable's `value` names, or `None` when it names none (the caller's
    /// error names the variable and the value).
    pub fn from_setting(value: &str) -> Option<HugeChoice> {
        match value {
            "" | "transparent" => Some(HugeChoice::Transparent),
            "reserved" => Some(HugeChoice::Reserved),
            "off" => Some(HugeChoice::Never),
            _ => None,
        }
    }
}

/// Linux's `vm.overcommit_memory` (`/proc/sys/vm/overcommit_memory`): only to word the error
/// of a refused reservation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Overcommit {
    /// `0`: the kernel's heuristic; `MAP_NORESERVE` is honored.
    Heuristic,
    /// `1`: every reservation passes.
    Always,
    /// `2`: every writable reservation is charged whole to the commit limit.
    Strict,
    /// Not read: not Linux, or the file could not be read or parsed.
    Unread,
}

impl Overcommit {
    /// The mode the file's `text` holds; `None` for any other text.
    pub fn parse(text: &str) -> Option<Overcommit> {
        match text.trim() {
            "0" => Some(Overcommit::Heuristic),
            "1" => Some(Overcommit::Always),
            "2" => Some(Overcommit::Strict),
            _ => None,
        }
    }

    /// The mode as an error's text says it.
    pub fn shown(self) -> &'static str {
        match self {
            Overcommit::Heuristic => "0",
            Overcommit::Always => "1",
            Overcommit::Strict => "2",
            Overcommit::Unread => "unread",
        }
    }
}

/// Linux's transparent huge page policy for advised mappings.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ThpSetting {
    /// `[always]` with no direct compaction on advised faults.
    Always,
    /// `[madvise]` with no direct compaction on advised faults.
    Madvise,
    /// `[never]`.
    Never,
    /// Enabled, but the defrag policy may stall faults for synchronous compaction.
    DefragBlocked,
    /// No setting: not Linux, a kernel without transparent huge pages, or a file not read.
    Missing,
}

/// A sysfs mode list marks exactly one complete token with brackets.
fn active_mode(text: &str) -> Option<&str> {
    let mut active = None;
    for token in text.split_ascii_whitespace() {
        if token.contains('[') || token.contains(']') {
            let mode = token.strip_prefix('[')?.strip_suffix(']')?;
            if active.is_some() || mode.is_empty() || mode.contains('[') || mode.contains(']') {
                return None;
            }
            active = Some(mode);
        }
    }
    active
}

#[cfg(target_os = "linux")]
fn read_defrag(buffer: &mut [u8]) -> Option<&str> {
    use blaze_sys::posix::io::{OpenFlags, open, read};

    let path = blaze_sys::Path::new(c"/sys/kernel/mm/transparent_hugepage/defrag");
    let file = open(path, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0).ok()?;
    let len = read(file.fd(), buffer).ok()?;
    if len == buffer.len() {
        return None;
    }
    core::str::from_utf8(&buffer[..len]).ok()
}

impl ThpSetting {
    /// Capture the host policy when the OS reader supplies `transparent_hugepage/enabled`.
    pub fn parse(text: &str) -> Option<ThpSetting> {
        #[cfg(target_os = "linux")]
        {
            Self::from_settings(text, read_defrag(&mut [0; 128]))
        }
        #[cfg(not(target_os = "linux"))]
        {
            Self::from_settings(text, None)
        }
    }

    /// Decide from the two sysfs files. Even `defer+madvise` compacts synchronously
    /// for advised mappings. An unreadable or unfamiliar policy cannot rule out a stall.
    pub fn from_settings(enabled: &str, defrag: Option<&str>) -> Option<ThpSetting> {
        let setting = match active_mode(enabled)? {
            "always" => Self::Always,
            "madvise" => Self::Madvise,
            "never" => return Some(Self::Never),
            _ => return None,
        };
        if matches!(defrag.and_then(active_mode), Some("never" | "defer")) {
            Some(setting)
        } else {
            Some(Self::DefragBlocked)
        }
    }

    /// Whether Linux offers THP without direct compaction on advised faults.
    pub fn offers(self) -> bool {
        matches!(self, ThpSetting::Always | ThpSetting::Madvise)
    }
}

/// The pages the 2 MiB hugetlb pool holds, from the text of
/// `/sys/kernel/mm/hugepages/hugepages-2048kB/nr_hugepages`; `None` for other text.
pub fn parse_pool(text: &str) -> Option<u64> {
    text.trim().parse::<u64>().ok()
}

/// The host's memory facts, read once at boot and passed down.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HostMemory {
    /// The process's huge-page choice (`BLAZE_HUGE_PAGES`).
    pub huge_pages: HugeChoice,
    /// `vm.overcommit_memory`, for the error of a refused reservation.
    pub overcommit: Overcommit,
    /// The transparent huge page setting.
    pub thp: ThpSetting,
    /// The 2 MiB hugetlb pool's size in pages; `None` when there is none to read.
    pub huge_pool_2m: Option<u64>,
}

impl HostMemory {
    /// Whether this host makes transparent huge pages for an advised region: Linux only.
    pub fn transparent_offered(&self) -> bool {
        cfg!(target_os = "linux") && self.thp.offers()
    }
}

#[cfg(test)]
mod tests {
    use super::{HostMemory, HugeChoice, Overcommit, ThpSetting};
    use crate::huge::{Pages, pages_for};

    #[test]
    fn advice_requires_enabled_thp_and_asynchronous_or_disabled_defrag() {
        for (enabled, available) in [
            ("[always] madvise never", true),
            ("always [madvise] never\n", true),
            ("always madvise [never]", false),
            ("[defer]", false),
            ("[defer+madvise]", false),
            ("[always] [never]", false),
            ("x[madvise]", false),
            ("always madvise never", false),
            ("", false),
        ] {
            for (defrag, safe) in [
                (Some("[always] defer defer+madvise madvise never"), false),
                (Some("always [defer] defer+madvise madvise never"), true),
                (Some("always defer [defer+madvise] madvise never"), false),
                (Some("always defer defer+madvise [madvise] never"), false),
                (Some("always defer defer+madvise madvise [never]\n"), true),
                (Some("[unknown]"), false),
                (Some("[defer] [always]"), false),
                (Some("[never"), false),
                (Some(""), false),
                (None, false),
            ] {
                let thp = ThpSetting::from_settings(enabled, defrag).unwrap_or(ThpSetting::Missing);
                assert_eq!(thp.offers(), available && safe, "{enabled} {defrag:?}");
                let host = HostMemory {
                    huge_pages: HugeChoice::Transparent,
                    overcommit: Overcommit::Unread,
                    thp,
                    huge_pool_2m: None,
                };
                let advise = cfg!(target_os = "linux") && available && safe;
                let expected = if advise { Pages::Transparent } else { Pages::Base };
                assert_eq!(pages_for(&host).expect("transparent policy"), expected, "{enabled} {defrag:?}");
            }
        }
    }

    /// `BLAZE_HUGE_PAGES=off` is base pages whatever the host offers (huge.rs's table: `off`
    /// -> [`Pages::Base`], "base pages, to measure what huge pages save"), as the old
    /// `huge::choose(Some("off"))` answered: the decision from a given [`HostMemory`] says no
    /// huge pages for [`HugeChoice::Never`] on every setting and pool, and still says huge
    /// pages are possible for the default where Linux offers them (so a decision that ignored
    /// the choice fails). Prints "test host::tests::never_is_base_pages ... ok".
    #[test]
    fn never_is_base_pages() {
        let settings = [
            ThpSetting::Always,
            ThpSetting::Madvise,
            ThpSetting::Never,
            ThpSetting::DefragBlocked,
            ThpSetting::Missing,
        ];
        for thp in settings {
            for huge_pool_2m in [None, Some(0), Some(4096)] {
                let host = HostMemory {
                    huge_pages: HugeChoice::Never,
                    overcommit: Overcommit::Heuristic,
                    thp,
                    huge_pool_2m,
                };
                let pages = pages_for(&host).expect("`off` is honored on every host");
                assert_eq!(pages, Pages::Base, "{host:?}");
                assert!(!pages.is_huge(), "{host:?}");
            }
        }
        let offered = HostMemory {
            huge_pages: HugeChoice::UNSET,
            overcommit: Overcommit::Heuristic,
            thp: ThpSetting::Madvise,
            huge_pool_2m: None,
        };
        let expected = if cfg!(target_os = "linux") { Pages::Transparent } else { Pages::Base };
        assert_eq!(pages_for(&offered).expect("the default"), expected);
        assert_eq!(HugeChoice::from_setting("off"), Some(HugeChoice::Never));
        assert_eq!(HugeChoice::from_setting("always"), None);
    }
}
