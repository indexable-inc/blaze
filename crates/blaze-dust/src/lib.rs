//! Pure `#![no_std]`, zero-unsafe, sans-IO progressive directory-size (`dust` / `du`) state
//! machine built on allocator capabilities.
//!
//! A thin host driver creates a [`DustMachine`], loops on [`DustMachine::next_need`], reads the
//! requested directory entries from the OS (or a deterministic simulation), and feeds them back
//! via [`DustMachine::feed_entry`]. Running byte/file totals are readable after every single
//! step so UIs like `blaze-shell`'s `ll` table can stream live folder sizes without blocking.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use blaze_own::cap::{BTreeSet, String, Vec};
use blaze_own::{Alloc, DropWith, FixedString, LinearGuard, replace_linear, take_option};

// Enough for an extended Windows path in UTF-8, even with three bytes per UTF-16 unit.
const MAX_PATH_BYTES: usize = 128usize.saturating_mul(1024);

/// Explicit traversal bounds so scanning a huge or recursive mount always terminates cleanly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DustLimits {
    /// Maximum entries visited, including duplicate hardlinks and special files.
    pub max_entries: u64,
    /// Maximum subdirectory nesting depth below the root.
    pub max_depth: u16,
    /// Maximum queued directories held in the work stack.
    pub max_queued_dirs: usize,
}

impl DustLimits {
    /// Fast interactive limits tuned for live `ll` folder-size streaming (~150k entries cap).
    pub const INTERACTIVE: Self = Self {
        max_entries: 150_000,
        max_depth: 32,
        max_queued_dirs: 32_768,
    };
}

/// Kind of filesystem entry reported by the driver for a directory read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EntryKind {
    File,
    Dir,
    Symlink,
    Other,
}

/// One directory entry fed into [`DustMachine::feed_entry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirEntryMeta<'a> {
    pub name: &'a str,
    pub kind: EntryKind,
    /// Prefer allocated disk bytes (`st_blocks * 512`) or logical `st_size`.
    pub bytes: u64,
    /// Optional `(dev, ino)` for hardlink deduplication when `nlink > 1`.
    pub inode: Option<(u64, u64)>,
    pub nlink: u64,
    /// Entry modification time in Unix nanoseconds (0 if unavailable).
    pub mtime_ns: i64,
}

/// Snapshot of live or completed folder-size & recursive-mtime progress.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DustProgress {
    pub bytes: u64,
    pub files: u64,
    pub dirs: u64,
    /// Most recent `mtime` (Unix nanoseconds) across all visited descendants (0 if empty).
    pub max_mtime_ns: i64,
    pub done: bool,
    /// A traversal bound, invalid component, allocation failure or byte overflow limited the result.
    pub capped: bool,
}

/// Next action requested by [`DustMachine::next_need`].
#[derive(Debug, PartialEq, Eq)]
pub enum DustNeed<'a> {
    /// Read the directory at `path` and feed its entries back via [`DustMachine::feed_entry`]
    /// followed by [`DustMachine::finish_dir`].
    ReadDir { path: &'a str, depth: u16 },
    /// Traversal finished (or reached [`DustLimits`]); read final [`DustProgress`].
    Done(DustProgress),
}

#[blaze::linear]
struct QueuedDir {
    path: String,
    depth: u16,
}

/// Sans-IO depth-first progressive directory-size accumulator.
#[blaze::linear]
pub struct DustMachine {
    limits: DustLimits,
    queue: Vec<QueuedDir>,
    active_dir: Option<QueuedDir>,
    /// Seen `(dev, ino)` pairs for multi-link files (`nlink > 1`) so hardlinks are counted once.
    seen_inodes: BTreeSet<(u64, u64)>,
    visited: u64,
    progress: DustProgress,
}

impl<'a> DropWith<Alloc<'a>> for QueuedDir {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { path, .. } = self;
        path.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for DustMachine {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { queue, active_dir, seen_inodes, .. } = self;
        active_dir.drop_with(alloc);
        queue.drop_with_alloc_elems(alloc);
        seen_inodes.drop_with(alloc);
    }
}

impl DustMachine {
    /// Start a scan rooted at `root_path`. Use the same allocator for all steps.
    /// Paths longer than 128 KiB are skipped and mark the result capped.
    /// Dropping the guard also releases any unread paths after cancellation.
    pub fn new_in<'a>(
        root_path: &str,
        limits: DustLimits,
    ) -> LinearGuard<Self, impl FnOnce(Self) + 'a> using alloc: Alloc<'a> {
        let machine = Self {
            limits,
            queue: Vec::new(),
            active_dir: None,
            seen_inodes: BTreeSet::new(),
            visited: 0,
            progress: DustProgress::default(),
        };
        let mut scan = LinearGuard::new(machine, move |m| m.drop_with(alloc));
        if root_path.len() > MAX_PATH_BYTES {
            scan.progress.capped = true;
            scan.progress.done = true;
            return scan;
        }
        let Ok(path) = String::try_from_str(root_path) else {
            scan.progress.capped = true;
            scan.progress.done = true;
            return scan;
        };
        if let Err(refused) = scan.queue.try_push(QueuedDir { path, depth: 0 }) {
            refused.value.drop_with(alloc);
            scan.progress.capped = true;
            scan.progress.done = true;
        }
        scan
    }

    /// Current live running totals (safe to read after every directory batch!).
    pub fn progress(&self) -> DustProgress {
        self.progress
    }

    /// Ask the machine for the next directory to read (or `Done`).
    pub fn next_need(&mut self) -> DustNeed<'_> using alloc: Alloc<'_> {
        if self.progress.done {
            return DustNeed::Done(self.progress);
        }
        if self.active_dir.is_none() {
            replace_linear(&mut self.active_dir, self.queue.pop()).drop_with(alloc);
        }
        let Some(cur) = self.active_dir.as_ref() else {
            self.progress.done = true;
            return DustNeed::Done(self.progress);
        };
        DustNeed::ReadDir {
            path: cur.path.as_str(),
            depth: cur.depth,
        }
    }

    /// Feed one entry discovered inside the currently active directory.
    /// Returns `false` if there is no active read or the entry budget is exhausted.
    pub fn feed_entry(&mut self, entry: DirEntryMeta<'_>) -> bool using alloc: Alloc<'_> {
        let Some(cur) = self.active_dir.as_ref() else {
            return false;
        };
        if self.visited >= self.limits.max_entries {
            self.progress.capped = true;
            self.progress.done = true;
            replace_linear(&mut self.queue, Vec::new()).drop_with_alloc_elems(alloc);
            take_option(&mut self.active_dir).drop_with(alloc);
            return false;
        }

        if self.visited == 0 || entry.mtime_ns > self.progress.max_mtime_ns {
            self.progress.max_mtime_ns = entry.mtime_ns;
        }
        self.visited += 1;
        match entry.kind {
            EntryKind::File | EntryKind::Symlink => {
                // The entry budget bounds the inode set too. Never follow a link.
                if entry.nlink > 1 {
                    if let Some(ino) = entry.inode {
                        match self.seen_inodes.try_insert(ino) {
                            Ok(true) => {}
                            Ok(false) => return true,
                            Err(_) => {
                                self.progress.capped = true;
                                return true;
                            }
                        }
                    }
                }
                if self.progress.files < self.visited {
                    self.progress.files += 1;
                }
                let (bytes, overflow) = self.progress.bytes.overflowing_add(entry.bytes);
                self.progress.capped |= overflow;
                self.progress.bytes = if overflow { u64::MAX } else { bytes };
            }
            EntryKind::Dir => {
                if self.progress.dirs < self.visited {
                    self.progress.dirs += 1;
                }
                let Some(depth) = cur.depth.checked_add(1).filter(|&d| d <= self.limits.max_depth) else {
                    self.progress.capped = true;
                    return true;
                };
                if self.queue.len() >= self.limits.max_queued_dirs
                    || entry.name.is_empty()
                    || entry.name == "."
                    || entry.name == ".."
                    || entry.name.contains('/')
                    || entry.name.contains('\0')
                    // Win32 may strip trailing dots and spaces, opening a different entry.
                    || (cfg!(windows)
                        && (entry.name.contains('\\')
                            || entry.name.contains(':')
                            || entry.name.ends_with('.')
                            || entry.name.ends_with(' ')))
                {
                    self.progress.capped = true;
                    return true;
                }
                let separator = !cur.path.as_str().is_empty() && !cur.path.as_str().ends_with('/');
                // Both lengths are at most isize::MAX, so their sum plus one fits usize.
                let Some(len) = cur.path.len().checked_add(usize::from(separator))
                    .and_then(|n| n.checked_add(entry.name.len()))
                    .filter(|&n| n <= MAX_PATH_BYTES) else {
                    self.progress.capped = true;
                    return true;
                };
                let Ok(mut child) = String::try_with_capacity(len) else {
                    self.progress.capped = true;
                    return true;
                };
                if child.try_push_str(cur.path.as_str()).is_err()
                    || (separator && child.try_push('/').is_err())
                    || child.try_push_str(entry.name).is_err()
                {
                    child.drop_with(alloc);
                    self.progress.capped = true;
                    return true;
                }
                if let Err(refused) = self.queue.try_push(QueuedDir { path: child, depth }) {
                    refused.value.drop_with(alloc);
                    self.progress.capped = true;
                }
            }
            EntryKind::Other => {}
        }
        true
    }

    /// Mark the currently active directory as finished (or unreadable/skipped).
    pub fn finish_dir(&mut self) using alloc: Alloc<'_> {
        take_option(&mut self.active_dir).drop_with(alloc);
        if self.queue.is_empty() {
            self.progress.done = true;
        }
    }
}

/// Binary IEC magnitude tier for subtle visual color-coding of `dust` size bars.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SizeTier {
    /// `< 1 KiB`
    Bytes,
    /// `1 KiB .. 1 MiB`
    KiB,
    /// `1 MiB .. 1 GiB`
    MiB,
    /// `>= 1 GiB`
    GiB,
}

/// Classify `bytes` into its IEC binary order of magnitude (`2^10`, `2^20`, `2^30`).
pub const fn size_tier(bytes: u64) -> SizeTier {
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * 1024;
    const GIB: u64 = 1024 * 1024 * 1024;
    if bytes < KIB {
        SizeTier::Bytes
    } else if bytes < MIB {
        SizeTier::KiB
    } else if bytes < GIB {
        SizeTier::MiB
    } else {
        SizeTier::GiB
    }
}

/// Pure `#![no_std]` IEEE-754 base-2 logarithm for positive finite `x >= 1.0`.
///
/// Exact on powers of two and accurate to `< 1e-4` across `[1, 2^64]`, matching IEC binary
/// orders of magnitude (`+10` = `1 KiB`, `+20` = `1 MiB`, `+30` = `1 GiB`).
fn log2_pos(value: u64) -> f64 {
    if value <= 1 {
        return 0.0;
    }
    // Convert both halves exactly, rounding only once when adding them.
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    let hi = u32::from_le_bytes([e, f, g, h]);
    let lo = u32::from_le_bytes([a, b, c, d]);
    let x = f64::from(hi) * 4_294_967_296.0 + f64::from(lo);
    let bits = x.to_bits();
    let [top, next, ..] = bits.to_be_bytes();
    let exp = f64::from(u16::from_be_bytes([top, next]) >> 4) - 1023.0;
    // Normalized mantissa `m` in `[1.0, 2.0)`.
    let m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | 0x3ff0_0000_0000_0000);
    // Minimax / Padé approximation of `log2(m)` on `[1, 2)` via `t = (m - 1) / (m + 1)`.
    let t = (m - 1.0) / (m + 1.0);
    let t2 = t * t;
    // `ln(m) = 2 * t * (1 + t^2/3 + t^4/5 + t^6/7)`, scaled by `1 / ln(2)`.
    let ln_m = 2.0 * t * (1.0 + t2 * (1.0 / 3.0 + t2 * (1.0 / 5.0 + t2 * (1.0 / 7.0))));
    exp + ln_m * core::f64::consts::LOG2_E
}

fn unit_fraction(value: f64) -> f32 {
    if !value.is_finite() || value <= 0.0 {
        0.0
    } else if value >= 1.0 {
        1.0
    } else {
        let bits = if value < f64::from(f32::MIN_POSITIVE) {
            // At 2^-97 a binary64 ulp is 2^-149, exactly one binary32 subnormal step.
            let bias = f64::from_bits((1023_u64 - 97) << 52);
            (value + bias).to_bits().abs_diff(bias.to_bits())
        } else {
            // Rebase the exponent and round the 29 excess fraction bits to nearest, ties to even.
            let rebased = value.to_bits().abs_diff((1023_u64 - 127) << 52);
            rebased.saturating_add((1 << 28) - 1).saturating_add((rebased >> 29) & 1) >> 29
        };
        let [a, b, c, d, ..] = bits.to_le_bytes();
        f32::from_bits(u32::from_le_bytes([a, b, c, d]))
    }
}

/// Compute a mathematically sound $\log_2$-scale `dust` bar fraction (`0.0..=1.0`):
///
/// $$\text{frac}(b, m) = \frac{\log_2(b + 1)}{\log_2(m + 1)}$$
///
/// Every logarithm base yields the identical ratio ($\log_b x / \log_b m$), and $\log_2$ aligns
/// naturally with IEC binary byte tiers (`KiB = 2^10`, `MiB = 2^20`, `GiB = 2^30`) so a `92 KiB`
/// `.git/` folder remains clearly visible beside a `44 MiB` `target/` directory instead of collapsing
/// to zero pixels.
pub fn bar_fraction(bytes: u64, max_bytes: u64) -> f32 {
    if bytes == 0 || max_bytes == 0 {
        return 0.0;
    }
    if bytes >= max_bytes {
        return 1.0;
    }
    let num = log2_pos(bytes.saturating_add(1));
    let den = log2_pos(max_bytes.saturating_add(1));
    if den <= 0.0 {
        return 0.0;
    }
    unit_fraction(num / den)
}

/// Pure `#![no_std]` $\log_2$-scale recency heat (`1.0` = just modified / red-hot, `0.0` = `>= 1 year` / cold).
///
/// Maps `age_secs` smoothly across orders of magnitude (`seconds -> minutes -> hours -> days ->
/// weeks -> months -> year`) so `5h ago` and `3d ago` stand out clearly from `13d ago` and `6mo ago`.
pub fn recency_heat(age_secs: u64) -> f32 {
    const FLOOR_SECS: u64 = 60; // 1 minute anchor
    const MAX_SECS: u64 = 365 * 86_400; // 1 year cold floor
    if age_secs >= MAX_SECS {
        return 0.0;
    }
    let lo = log2_pos(FLOOR_SECS);
    let hi = log2_pos(MAX_SECS + FLOOR_SECS);
    let cur = log2_pos(age_secs + FLOOR_SECS);
    unit_fraction(1.0 - (cur - lo) / (hi - lo))
}

/// Format `bytes` in IEC binary units (`8 B`, `44.9 KiB`, `43.9 MiB`, `2.1 GiB`, `1.4 TiB`) into `alloc`.
/// Returns an empty string if the allocator refuses the result.
pub fn format_iec_bytes_in<'a>(
    bytes: u64,
) -> LinearGuard<String, impl FnOnce(String) + 'a> using alloc: Alloc<'a> {
    use core::fmt::Write as _;
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * 1024;
    const GIB: u64 = 1024 * 1024 * 1024;
    const TIB: u64 = 1024 * 1024 * 1024 * 1024;
    // At most eight whole TiB digits, a decimal point, a tenth and " TiB".
    let mut out = FixedString::<14>::new();
    let (unit, suffix) = if bytes < KIB {
        (1, "B")
    } else if bytes < MIB {
        (KIB, "KiB")
    } else if bytes < GIB {
        (MIB, "MiB")
    } else if bytes < TIB {
        (GIB, "GiB")
    } else {
        (TIB, "TiB")
    };
    let unit = u128::from(unit);
    // A u64 times ten plus at most half a TiB fits in 68 bits.
    let tenths = u128::from(bytes).checked_mul(10)
        .and_then(|n| n.checked_add(unit / 2))
        .and_then(|n| n.checked_div(unit));
    let written = if let Some(tenths) = tenths {
        let whole = tenths / 10;
        let frac = tenths % 10;
        if unit == 1 || (frac == 0 && whole >= 100) {
            write!(out, "{whole} {suffix}")
        } else {
            write!(out, "{whole}.{frac} {suffix}")
        }
    } else {
        Err(core::fmt::Error)
    };
    let text = if written.is_ok() { out.as_str() } else { "?" };
    let result = match String::try_from_str(text) {
        Ok(formatted) => formatted,
        Err(_) => String::new(),
    };
    LinearGuard::new(result, move |s| s.drop_with(alloc))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sans_io_dust_accumulates_nested_dirs_and_dedups_hardlinks() {
        with alloc = blaze_own::testing::heap().alloc() {
            let mut m = DustMachine::new_in("/repo", DustLimits::INTERACTIVE);

            let DustNeed::ReadDir { path, depth } = m.next_need() else {
                panic!("expected root ReadDir");
            };
            assert_eq!(path, "/repo");
            assert_eq!(depth, 0);
            assert!(m.feed_entry(DirEntryMeta {
                name: "a.rs",
                kind: EntryKind::File,
                bytes: 1000,
                inode: Some((1, 10)),
                nlink: 2,
                mtime_ns: 1_000_000_000,
            }));
            // Hardlink to the same inode must only be counted once!
            assert!(m.feed_entry(DirEntryMeta {
                name: "a_link.rs",
                kind: EntryKind::File,
                bytes: 1000,
                inode: Some((1, 10)),
                nlink: 2,
                mtime_ns: 1_000_000_000,
            }));
            assert!(m.feed_entry(DirEntryMeta {
                name: "sub",
                kind: EntryKind::Dir,
                bytes: 0,
                inode: None,
                nlink: 1,
                mtime_ns: 500_000_000,
            }));
            m.finish_dir();
            assert!(!m.progress().done);
            assert_eq!(m.progress().bytes, 1000);

            let DustNeed::ReadDir { path, depth } = m.next_need() else {
                panic!("expected sub ReadDir");
            };
            assert_eq!(path, "/repo/sub");
            assert_eq!(depth, 1);
            assert!(m.feed_entry(DirEntryMeta {
                name: "b.bin",
                kind: EntryKind::File,
                bytes: 4096,
                inode: Some((1, 11)),
                nlink: 1,
                mtime_ns: 9_000_000_000,
            }));
            m.finish_dir();

            let DustNeed::Done(final_prog) = m.next_need() else {
                panic!("expected Done");
            };
            assert!(final_prog.done);
            assert!(!final_prog.capped);
            assert_eq!(final_prog.bytes, 5096);
            assert_eq!(final_prog.files, 2);
            assert_eq!(final_prog.dirs, 1);
            assert_eq!(final_prog.max_mtime_ns, 9_000_000_000);
        }
    }

    #[test]
    fn sans_io_dust_respects_entry_cap() {
        with alloc = blaze_own::testing::heap().alloc() {
            let limits = DustLimits {
                max_entries: 2,
                max_depth: 4,
                max_queued_dirs: 16,
            };
            let mut m = DustMachine::new_in("/huge", limits);
            assert!(matches!(m.next_need(), DustNeed::ReadDir { .. }));
            assert!(m.feed_entry(DirEntryMeta {
                name: "queued",
                kind: EntryKind::Dir,
                bytes: 0,
                inode: None,
                nlink: 1,
                mtime_ns: 100,
            }));
            assert!(m.feed_entry(DirEntryMeta {
                name: "f2",
                kind: EntryKind::File,
                bytes: 512,
                inode: None,
                nlink: 1,
                mtime_ns: 200,
            }));
            assert!(!m.feed_entry(DirEntryMeta {
                name: "f3",
                kind: EntryKind::File,
                bytes: 512,
                inode: None,
                nlink: 1,
                mtime_ns: 300,
            }));
            assert!(m.progress().capped);
            assert!(m.progress().done);
            assert_eq!(m.progress().bytes, 512);
            assert!(m.queue.is_empty());
            assert!(m.active_dir.is_none());
            m.finish_dir();
            assert!(matches!(m.next_need(), DustNeed::Done(_)));
        }
    }

    #[test]
    fn visits_include_duplicates_and_special_files() {
        with alloc = blaze_own::testing::heap().alloc() {
            let mut m = DustMachine::new_in(".", DustLimits {
                max_entries: 3,
                ..DustLimits::INTERACTIVE
            });
            let file = DirEntryMeta {
                name: "first",
                kind: EntryKind::File,
                inode: Some((1, 2)),
                nlink: 2,
                bytes: 10,
                mtime_ns: -5,
            };
            assert!(!m.feed_entry(file));
            assert!(matches!(m.next_need(), DustNeed::ReadDir { .. }));
            assert!(m.feed_entry(file));
            assert!(m.feed_entry(DirEntryMeta { name: "second", ..file }));
            assert!(m.feed_entry(DirEntryMeta { kind: EntryKind::Other, ..file }));
            assert!(!m.feed_entry(file));
            assert_eq!(m.progress().bytes, 10);
            assert_eq!(m.progress().max_mtime_ns, -5);
            assert!(m.progress().done && m.progress().capped);
        }
    }

    #[test]
    fn hardlinks_stay_exact_past_sixteen_thousand_inodes() {
        with alloc = blaze_own::testing::heap().alloc() {
            let mut m = DustMachine::new_in(".", DustLimits::INTERACTIVE);
            assert!(matches!(m.next_need(), DustNeed::ReadDir { .. }));
            for ino in (0..16_385).chain([0, 16_384]) {
                assert!(m.feed_entry(DirEntryMeta {
                    name: "link",
                    kind: EntryKind::File,
                    inode: Some((1, ino)),
                    nlink: 2,
                    bytes: 1,
                    mtime_ns: 0,
                }));
            }
            m.finish_dir();
            assert_eq!(m.progress().bytes, 16_385);
            assert_eq!(m.progress().files, 16_385);
            assert!(!m.progress().capped);
        }
    }

    #[test]
    fn directory_limits_and_platform_component_rules() {
        with alloc = blaze_own::testing::heap().alloc() {
            for (name, max_depth, max_queued_dirs, skipped) in [
                ("../outside", 1, 1, true),
                ("a", 0, 1, true),
                ("a", 1, 0, true),
                (".. ", 1, 1, cfg!(windows)),
                ("alias.", 1, 1, cfg!(windows)),
            ] {
                let mut m = DustMachine::new_in(".", DustLimits {
                    max_entries: 8,
                    max_depth,
                    max_queued_dirs,
                });
                assert!(matches!(m.next_need(), DustNeed::ReadDir { .. }));
                assert!(m.feed_entry(DirEntryMeta {
                    name,
                    kind: EntryKind::Dir,
                    inode: None,
                    nlink: 1,
                    bytes: 0,
                    mtime_ns: 0,
                }));
                m.finish_dir();
                assert_eq!(m.progress().done, skipped);
                assert_eq!(m.progress().capped, skipped);
            }
        }
    }

    #[test]
    fn log2_bar_fraction_and_iec_formatting() {
        with alloc = blaze_own::testing::heap().alloc() {
            let max_b = 44 * 1024 * 1024; // 44 MiB
            let f_8b = bar_fraction(8, max_b);
            let f_92k = bar_fraction(92 * 1024, max_b);
            let f_max = bar_fraction(max_b, max_b);
            assert!(f_8b > 0.08 && f_8b < 0.20, "8 B should be a visible stub: {f_8b}");
            assert!(f_92k > 0.55 && f_92k < 0.72, "92 KiB beside 44 MiB should be ~65%: {f_92k}");
            assert_eq!(f_max, 1.0);

            assert_eq!(format_iec_bytes_in(8).as_str(), "8 B");
            assert_eq!(format_iec_bytes_in(1024).as_str(), "1.0 KiB");
            assert_eq!(format_iec_bytes_in(44 * 1024 * 1024).as_str(), "44.0 MiB");
            assert_eq!(format_iec_bytes_in(u64::MAX).as_str(), "16777216 TiB");
            assert_eq!(size_tier(512), SizeTier::Bytes);
            assert_eq!(size_tier(92 * 1024), SizeTier::KiB);
            assert_eq!(size_tier(44 * 1024 * 1024), SizeTier::MiB);
            assert_eq!(size_tier(2 * 1024 * 1024 * 1024), SizeTier::GiB);

            // Log-scale recency heatmap is strictly decreasing with age.
            let h_now = recency_heat(0);
            let h_5m = recency_heat(300);
            let h_5h = recency_heat(5 * 3600);
            let h_3d = recency_heat(3 * 86_400);
            let h_13d = recency_heat(13 * 86_400);
            let h_1y = recency_heat(365 * 86_400);
            assert_eq!(h_now, 1.0);
            assert!(h_now > h_5m && h_5m > h_5h && h_5h > h_3d && h_3d > h_13d && h_13d > h_1y);
            assert_eq!(h_1y, 0.0);
        }
    }
}
