//! Pure `#![no_std]`, zero-unsafe, sans-IO system & process monitor state machine built on
//! `blaze-own` explicit allocators (`Alloc<'a>`, `cap::Vec`, `cap::String`).
//!
//! A thin host driver samples OS counters (CPU ticks, memory, GPU, process list) into a
//! [`RawSnapshot`] and feeds it into [`SysMonEngine::ingest`]. All delta math, history rings,
//! tree aggregation, filtering, sorting, and box-drawing tree prefixes live here with zero IO.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use core::cmp::Ordering;

use blaze_own::cap::{BTreeMap, BTreeSet, String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};

/// Per-core cumulative CPU tick counters from the OS.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CoreTicks {
    pub user: u64,
    pub system: u64,
    pub idle: u64,
    pub nice: u64,
}

// Shell widens Mach's u32 scheduler ticks to u64. On a decrease, only accept
// a wrap if forward progress is less than half the source counter's range.
// A small backwards step is a reset and contributes no ticks.
#[blaze::pure]
fn tick_delta(current: u64, previous: u64, range: u128) -> u128 {
    if current >= previous {
        return u128::from(current - previous);
    }
    let Some(delta) = range.checked_sub(u128::from(previous - current)) else { return 0 };
    if delta < range / 2 { delta } else { 0 }
}

/// Raw GPU utilization and memory counters for one sample.
#[derive(PartialEq)]
pub struct RawGpuSample {
    pub model: String,
    pub core_count: u32,
    pub device_util_pct: f32,
    pub renderer_util_pct: f32,
    pub tiler_util_pct: f32,
    pub vram_in_use_bytes: u64,
    pub vram_alloc_bytes: u64,
}

impl<'a> DropWith<Alloc<'a>> for RawGpuSample {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.model.drop_with(alloc);
    }
}

impl RawGpuSample {
    /// An empty zeroed GPU sample.
    pub fn empty() -> Self {
        Self {
            model: String::new(),
            core_count: 0,
            device_util_pct: 0.0,
            renderer_util_pct: 0.0,
            tiler_util_pct: 0.0,
            vram_in_use_bytes: 0,
            vram_alloc_bytes: 0,
        }
    }

    /// Clones this GPU sample into `alloc`.
    pub fn clone_in(&self) -> RawGpuSample using alloc: Alloc<'_> {
        RawGpuSample {
            model: String::from_str(self.model.as_str()),
            core_count: self.core_count,
            device_util_pct: self.device_util_pct,
            renderer_util_pct: self.renderer_util_pct,
            tiler_util_pct: self.tiler_util_pct,
            vram_in_use_bytes: self.vram_in_use_bytes,
            vram_alloc_bytes: self.vram_alloc_bytes,
        }
    }
}

/// Raw system memory and swap breakdown for one sample.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RawMemSample {
    pub total_bytes: u64,
    pub app_bytes: u64,
    pub wired_bytes: u64,
    pub compressed_bytes: u64,
    pub cached_bytes: u64,
    pub swap_used_bytes: u64,
    pub swap_total_bytes: u64,
}

impl RawMemSample {
    /// Active memory used (`app + wired + compressed`), saturating on overflow.
    #[inline]
    pub fn used_bytes(self) -> u64 {
        self.app_bytes
            .saturating_add(self.wired_bytes)
            .saturating_add(self.compressed_bytes)
    }

    /// Percentage of total physical memory currently in use (`0.0..=100.0`).
    #[inline]
    pub fn used_pct(self) -> f32 {
        counter_pct(u128::from(self.used_bytes()), u128::from(self.total_bytes), 100.0)
    }
}

// Keep the leading 64 bits and a sticky low bit so discarding the tail
// cannot turn a value above a rounding midpoint into an exact tie.
#[blaze::pure]
fn u128_to_f64(value: u128) -> f64 {
    let shift = 64u32.saturating_sub(value.leading_zeros());
    let top = value.unbounded_shr(shift);
    let sticky = u128::from(top.unbounded_shl(shift) != value);
    let high = u32::try_from(top >> 32).unwrap_or(u32::MAX);
    let low = u32::try_from((top | sticky) & u128::from(u32::MAX)).unwrap_or(u32::MAX);
    let scale = f64::from_bits(1023u64.saturating_add(u64::from(shift)) << 52);
    (f64::from(high) * 4_294_967_296.0 + f64::from(low)) * scale
}

// Round once after division. A process can consume more than one core.
#[blaze::pure]
fn counter_pct(active: u128, total: u128, ceiling: f32) -> f32 {
    if total == 0 || active == 0 {
        return 0.0;
    }
    let pct = (u128_to_f64(active) / u128_to_f64(total)) * 100.0;
    if pct >= f64::from(ceiling) {
        return ceiling;
    }
    // 100 / 2^128 exceeds f32::MIN_POSITIVE, so the result is normal.
    // Rebase the exponent and round away 29 fraction bits, ties to even.
    let bits = pct.to_bits().abs_diff((1023u64 - 127) << 52);
    let odd = (bits >> 29) & 1;
    let rounded = bits.saturating_add((1 << 28) - 1).saturating_add(odd) >> 29;
    f32::from_bits(u32::try_from(rounded).unwrap_or(f32::MAX.to_bits()))
}

/// Raw per-process counters collected by the host driver for one snapshot.
pub struct RawProcess {
    pub pid: u32,
    pub ppid: u32,
    pub uid: u32,
    pub name: String,
    pub cwd: String,
    pub exe_path: String,
    pub app_bundle_path: Option<String>,
    pub cpu_time_ns: u64,
    pub gpu_time_ns: u64,
    pub gpu_queues: u32,
    pub mem_bytes: u64,
    pub disk_read_bytes: u64,
    pub disk_write_bytes: u64,
    pub threads: u32,
    pub start_time_secs: u64,
}

impl<'a> DropWith<Alloc<'a>> for RawProcess {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        self.cwd.drop_with(alloc);
        self.exe_path.drop_with(alloc);
        self.app_bundle_path.drop_with(alloc);
    }
}

/// One complete raw system snapshot passed into [`SysMonEngine::ingest`].
pub struct RawSnapshot {
    pub timestamp_ns: u64,
    pub wall_time_secs: u64,
    pub cores: Vec<CoreTicks>,
    pub mem: RawMemSample,
    pub gpu: RawGpuSample,
    pub processes: Vec<RawProcess>,
    pub load_avg: [f32; 3],
    pub uptime_secs: u64,
}

impl<'a> DropWith<Alloc<'a>> for RawSnapshot {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.cores.drop_with(alloc);
        self.gpu.drop_with(alloc);
        self.processes.drop_with_alloc_elems(alloc);
    }
}

/// Active sort column for process rows.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SortColumn {
    #[default]
    Cpu,
    Gpu,
    Mem,
    Pid,
    Name,
}

impl SortColumn {
    /// Decodes a compact integer column index (`0 => Cpu, 1 => Gpu, 2 => Mem, 3 => Pid, _ => Name`).
    #[inline]
    pub fn from_u8(v: u8) -> Self {
        match v {
            0 => Self::Cpu,
            1 => Self::Gpu,
            2 => Self::Mem,
            3 => Self::Pid,
            _ => Self::Name,
        }
    }

    /// Encodes the column as a compact integer index.
    #[inline]
    pub fn as_u8(self) -> u8 {
        match self {
            Self::Cpu => 0,
            Self::Gpu => 1,
            Self::Mem => 2,
            Self::Pid => 3,
            Self::Name => 4,
        }
    }
}

/// Fixed-capacity ring buffer of percentage samples clamped to `0.0..=100.0`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HistoryRing<const N: usize> {
    buf: [f32; N],
    len: usize,
    head: usize,
}

// Sound: `new()` fills `0.0` and `push()` maps `NaN` to `0.0` and clamps to `0.0..=100.0`,
// so no `NaN` can ever be stored in `buf`.
impl<const N: usize> Eq for HistoryRing<N> {}

impl<const N: usize> Default for HistoryRing<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> HistoryRing<N> {
    /// Creates an empty history ring.
    pub const fn new() -> Self {
        Self {
            buf: [0.0; N],
            len: 0,
            head: 0,
        }
    }

    /// Appends a sample clamped to `0.0..=100.0`, overwriting the oldest entry when full.
    pub fn push(&mut self, v: f32) {
        if N == 0 {
            return;
        }
        let clamped = if v.is_nan() {
            0.0
        } else {
            let c = v.clamp(0.0, 100.0);
            if c == 0.0 { 0.0 } else { c }
        };
        let Some(slot) = self.buf.get_mut(self.head) else { return };
        *slot = clamped;
        self.head = if self.head < N - 1 { self.head + 1 } else { 0 };
        if self.len < N {
            self.len += 1;
        }
    }

    /// Number of valid samples currently stored (`0..=N`).
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no samples have been pushed.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the sample at `chronological_idx` (`0` = oldest, `len - 1` = newest), or `0.0` if out of bounds.
    #[inline]
    pub fn get(&self, chronological_idx: usize) -> f32 {
        if N == 0 || chronological_idx >= self.len {
            return 0.0;
        }
        let start = if self.len < N { 0 } else { self.head };
        start.checked_add(chronological_idx).and_then(|i| i.checked_rem(N))
            .and_then(|i| self.buf.get(i)).copied().unwrap_or(0.0)
    }

    /// Returns the most recently pushed sample, or `0.0` when empty.
    #[inline]
    pub fn latest(&self) -> f32 {
        self.len.checked_sub(1).map_or(0.0, |i| self.get(i))
    }
}

/// One rendered row in [`SysMonEngine::rows`], either in tree or flat mode.
pub struct ProcessRow {
    pub pid: u32,
    pub ppid: u32,
    pub depth: u16,
    pub has_children: bool,
    pub collapsed: bool,
    pub is_last_sibling: bool,
    pub ancestor_mask: u64,
    pub child_count: u32,
    /// At most 64 ancestor guides (the width of `ancestor_mask`) and the sibling elbow.
    pub tree_prefix: String,
    pub name: String,
    pub cwd: String,
    pub exe_path: String,
    pub app_bundle_path: Option<String>,
    pub cpu_pct: f32,
    pub subtree_cpu_pct: f32,
    pub gpu_pct: f32,
    pub subtree_gpu_pct: f32,
    pub gpu_queues: u32,
    pub mem_bytes: u64,
    pub subtree_mem_bytes: u64,
    pub disk_bps: u64,
    pub subtree_disk_bps: u64,
    pub threads: u32,
    pub subtree_threads: u32,
    pub start_time_secs: u64,
}

impl<'a> DropWith<Alloc<'a>> for ProcessRow {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.tree_prefix.drop_with(alloc);
        self.name.drop_with(alloc);
        self.cwd.drop_with(alloc);
        self.exe_path.drop_with(alloc);
        self.app_bundle_path.drop_with(alloc);
    }
}

#[blaze::pure]
fn app_stem(component: &str) -> Option<&str> {
    match component.rsplit_once('.') {
        Some((stem, ext)) if !stem.is_empty() && ext.eq_ignore_ascii_case("app") => Some(stem),
        Some(_) | None => None,
    }
}

/// Finds the outermost `.app` bundle directory containing `exe_path`, so nested helper apps
/// (such as `Google Chrome Helper (GPU).app`) inherit their parent app's icon.
pub fn extract_app_bundle_path(exe_path: &str) -> Option<&str> {
    let mut start = 0usize;
    for segment in exe_path.split_inclusive('/') {
        let component = segment.trim_end_matches('/');
        if app_stem(component).is_some() {
            return exe_path.get(..start.checked_add(component.len())?);
        }
        start = start.checked_add(segment.len())?;
    }
    None
}

/// Extracts the display name of a macOS `.app` bundle path
/// (e.g. `"/Applications/Ghostty.app"` -> `"Ghostty"`).
pub fn app_display_name(bundle_path: &str) -> &str {
    let trimmed = bundle_path.trim_end_matches('/');
    let last = match trimmed.rsplit_once('/') {
        Some((_, name)) => name,
        None => trimmed,
    };
    app_stem(last).unwrap_or(last)
}

#[inline]
fn trim_trailing_slashes(s: &str) -> &str {
    if s.is_empty() {
        return "";
    }
    let trimmed = s.trim_end_matches('/');
    if trimmed.is_empty() { "/" } else { trimmed }
}

/// Returns `true` if `path` is equal to `folder` or strictly inside `folder`.
///
/// Trailing `/` characters are trimmed on both paths (except root `"/"`).
/// Returns `false` if either `path` or `folder` is empty.
pub fn path_is_within(path: &str, folder: &str) -> bool {
    if path.is_empty() || folder.is_empty() {
        return false;
    }
    let path = trim_trailing_slashes(path);
    let folder = trim_trailing_slashes(folder);
    if folder == "/" {
        return path.starts_with('/');
    }
    path == folder || path.strip_prefix(folder).is_some_and(|rest| rest.starts_with('/'))
}

/// Returns `"."` if `path` equals `folder`, the relative subpath (e.g. `"crates/blaze-shell"`)
/// if `path` is strictly inside `folder`, or `path` unchanged if outside `folder`.
pub fn relative_subpath<'a>(path: &'a str, folder: &str) -> &'a str {
    if path.is_empty() || folder.is_empty() {
        return path;
    }
    let trimmed_path = trim_trailing_slashes(path);
    let trimmed_folder = trim_trailing_slashes(folder);
    if trimmed_path == trimmed_folder {
        return ".";
    }
    if trimmed_folder == "/" {
        if trimmed_path.starts_with('/') {
            let rest = trimmed_path.trim_start_matches('/');
            return if rest.is_empty() { "." } else { rest };
        }
        return path;
    }
    if let Some(rest) = trimmed_path
        .strip_prefix(trimmed_folder)
        .and_then(|suffix| suffix.strip_prefix('/'))
    {
        let rest = rest.trim_start_matches('/');
        return if rest.is_empty() { "." } else { rest };
    }
    path
}

/// CPU percentage threshold at or above which a process or folder is considered hot.
const HOT_CPU_PCT: f32 = 25.0;
/// GPU percentage threshold at or above which a process or folder is considered hot.
const HOT_GPU_PCT: f32 = 15.0;
/// Maximum ancestor depth walked when attributing folder descendants and shell panes.
const MAX_ANCESTOR_DEPTH: usize = 32;

/// Identifies a child PTY or running job PID owned by a `blaze-shell` pane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShellPanePid {
    pub pid: u32,
    pub pane_id: u64,
    pub block_id: u64,
    pub pane_number: u32,
    pub is_alt_screen: bool,
}

/// One live running process attributed to a queried folder.
#[derive(PartialEq)]
pub struct FolderProcEntry {
    pub pid: u32,
    pub ppid: u32,
    pub name: String,
    pub parent_name: String,
    pub cwd: String,
    pub rel_dir: String,
    pub exe_path: String,
    pub app_bundle_path: Option<String>,
    pub cpu_pct: f32,
    pub gpu_pct: f32,
    pub mem_bytes: u64,
    pub threads: u32,
    pub uptime_secs: u64,
    pub is_hot: bool,
    pub via_descendant: bool,
    pub shell_pane: Option<ShellPanePid>,
    pub origin_app_name: String,
    pub origin_app_bundle_path: Option<String>,
    pub origin_chain: String,
}

impl<'a> DropWith<Alloc<'a>> for FolderProcEntry {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        self.parent_name.drop_with(alloc);
        self.cwd.drop_with(alloc);
        self.rel_dir.drop_with(alloc);
        self.exe_path.drop_with(alloc);
        self.app_bundle_path.drop_with(alloc);
        self.origin_app_name.drop_with(alloc);
        self.origin_app_bundle_path.drop_with(alloc);
        self.origin_chain.drop_with(alloc);
    }
}

/// Summary of all live running processes scoped to a folder (including subfolders & descendants).
#[derive(PartialEq)]
pub struct FolderProcSummary {
    pub folder: String,
    pub entries: Vec<FolderProcEntry>,
    pub total_cpu_pct: f32,
    pub total_gpu_pct: f32,
    pub total_mem_bytes: u64,
    pub is_hot: bool,
    pub primary_name: String,
}

impl<'a> DropWith<Alloc<'a>> for FolderProcSummary {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.folder.drop_with(alloc);
        self.entries.drop_with_alloc_elems(alloc);
        self.primary_name.drop_with(alloc);
    }
}

#[derive(Clone, Copy, Debug)]
struct PrevProcCounters {
    first_index: usize,
    start_time_secs: u64,
    cpu_time_ns: u64,
    gpu_time_ns: u64,
    disk_read_bytes: u64,
    disk_write_bytes: u64,
}

struct ComputedProc {
    pid: u32,
    ppid: u32,
    name: String,
    cwd: String,
    exe_path: String,
    app_bundle_path: Option<String>,
    cpu_pct: f32,
    gpu_pct: f32,
    gpu_queues: u32,
    mem_bytes: u64,
    disk_bps: u64,
    threads: u32,
    start_time_secs: u64,
}

impl<'a> DropWith<Alloc<'a>> for ComputedProc {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        self.cwd.drop_with(alloc);
        self.exe_path.drop_with(alloc);
        self.app_bundle_path.drop_with(alloc);
    }
}

/// Pure sans-IO system & process monitor state machine.
pub struct SysMonEngine<'a> {
    // The shell stores the engine in ordinary containers with no ambient allocator.
    owner: LinearGuard<(MonitorState, Alloc<'a>), for<'b> fn((MonitorState, Alloc<'b>))>,
}

struct MonitorState {
    tree_mode: bool,
    sort: SortColumn,
    ascending: bool,
    paused: bool,
    filter: String,
    collapsed: BTreeSet<u32>,
    sample_count: u64,
    prev_timestamp_ns: Option<u64>,
    wall_time_secs: u64,
    prev_cores: Vec<CoreTicks>,
    prev_procs: BTreeMap<u32, PrevProcCounters>,
    core_utils: Vec<f32>,
    total_cpu_pct: f32,
    gpu: RawGpuSample,
    mem: RawMemSample,
    load_avg: [f32; 3],
    uptime_secs: u64,
    process_count: usize,
    thread_count: u32,
    cpu_history: HistoryRing<64>,
    gpu_history: HistoryRing<64>,
    gpu_renderer_history: HistoryRing<64>,
    gpu_tiler_history: HistoryRing<64>,
    mem_history: HistoryRing<64>,
    computed_procs: Vec<ComputedProc>,
    rows: Vec<ProcessRow>,
}

impl<'a> SysMonEngine<'a> {
    /// Creates a fresh engine backed by `alloc`.
    ///
    /// Defaults: `tree_mode: true`, `sort: SortColumn::Cpu`, `ascending: false`, `paused: false`.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        let state = MonitorState {
            tree_mode: true,
            sort: SortColumn::Cpu,
            ascending: false,
            paused: false,
            filter: String::new(),
            collapsed: BTreeSet::new(),
            sample_count: 0,
            prev_timestamp_ns: None,
            wall_time_secs: 0,
            prev_cores: Vec::new(),
            prev_procs: BTreeMap::new(),
            core_utils: Vec::new(),
            total_cpu_pct: 0.0,
            gpu: RawGpuSample::empty(),
            mem: RawMemSample::default(),
            load_avg: [0.0; 3],
            uptime_secs: 0,
            process_count: 0,
            thread_count: 0,
            cpu_history: HistoryRing::new(),
            gpu_history: HistoryRing::new(),
            gpu_renderer_history: HistoryRing::new(),
            gpu_tiler_history: HistoryRing::new(),
            mem_history: HistoryRing::new(),
            computed_procs: Vec::new(),
            rows: Vec::new(),
        };
        Self { owner: LinearGuard::new((state, alloc), release_monitor) }
    }

    /// Ingests a new raw system snapshot, updating deltas, history rings, and rendered rows.
    ///
    /// When `paused()` is `true`, snapshots are ignored except for the very first snapshot so the
    /// initial view is never blank.
    ///
    /// Ignore repeated or stale timestamps so they cannot replace the delta baseline.
    /// For duplicate PIDs the first observation supplies both counters and display data.
    /// Construct the snapshot with the same allocator used for this engine.
    pub fn ingest(&mut self, #[blaze::consumes] snap: RawSnapshot) {
        with alloc = self.owner.1 { self.owner.0.apply_snapshot(snap) }
    }

    /// Sets the active sort column. Clicking the same column toggles ascending/descending;
    /// switching to a new column defaults to ascending for `Pid`/`Name` and descending for
    /// `Cpu`/`Gpu`/`Mem`.
    pub fn set_sort(&mut self, col: SortColumn) {
        let (state, alloc) = &mut *self.owner;
        if state.sort == col {
            state.ascending = !state.ascending;
        } else {
            state.sort = col;
            state.ascending = matches!(col, SortColumn::Pid | SortColumn::Name);
        }
        state.rebuild_rows(*alloc);
    }

    /// Toggles between process tree mode and flat list mode, rebuilding rows immediately.
    pub fn toggle_tree_mode(&mut self) {
        let (state, alloc) = &mut *self.owner;
        state.tree_mode = !state.tree_mode;
        state.rebuild_rows(*alloc);
    }

    /// Toggles pause state for future snapshots.
    pub fn toggle_pause(&mut self) {
        self.owner.0.paused = !self.owner.0.paused;
    }

    /// Toggles collapse state for `pid` in tree mode, rebuilding rows immediately.
    pub fn toggle_collapse(&mut self, pid: u32) {
        let (state, alloc) = &mut *self.owner;
        with alloc = *alloc {
            if !state.collapsed.remove(&pid) {
                state.collapsed.insert(pid);
            }
        }
        state.rebuild_rows(*alloc);
    }

    /// Updates the case-insensitive filter query and rebuilds rows immediately.
    pub fn set_filter(&mut self, query: &str) {
        let (state, alloc) = &mut *self.owner;
        with alloc = *alloc {
            state.filter.clear();
            state.filter.push_str(query);
        }
        state.rebuild_rows(*alloc);
    }

    #[inline]
    pub fn filter(&self) -> &str {
        self.owner.0.filter.as_str()
    }

    #[inline]
    pub fn tree_mode(&self) -> bool {
        self.owner.0.tree_mode
    }

    #[inline]
    pub fn paused(&self) -> bool {
        self.owner.0.paused
    }

    #[inline]
    pub fn sort(&self) -> SortColumn {
        self.owner.0.sort
    }

    #[inline]
    pub fn ascending(&self) -> bool {
        self.owner.0.ascending
    }

    #[inline]
    pub fn rows(&self) -> &[ProcessRow] {
        self.owner.0.rows.as_slice()
    }

    #[inline]
    pub fn core_utils(&self) -> &[f32] {
        self.owner.0.core_utils.as_slice()
    }

    #[inline]
    pub fn total_cpu_pct(&self) -> f32 {
        self.owner.0.total_cpu_pct
    }

    #[inline]
    pub fn gpu(&self) -> &RawGpuSample {
        &self.owner.0.gpu
    }

    #[inline]
    pub fn mem(&self) -> RawMemSample {
        self.owner.0.mem
    }

    #[inline]
    pub fn cpu_history(&self) -> &HistoryRing<64> {
        &self.owner.0.cpu_history
    }

    #[inline]
    pub fn gpu_history(&self) -> &HistoryRing<64> {
        &self.owner.0.gpu_history
    }

    #[inline]
    pub fn gpu_renderer_history(&self) -> &HistoryRing<64> {
        &self.owner.0.gpu_renderer_history
    }

    #[inline]
    pub fn gpu_tiler_history(&self) -> &HistoryRing<64> {
        &self.owner.0.gpu_tiler_history
    }

    #[inline]
    pub fn mem_history(&self) -> &HistoryRing<64> {
        &self.owner.0.mem_history
    }

    #[inline]
    pub fn process_count(&self) -> usize {
        self.owner.0.process_count
    }

    #[inline]
    pub fn thread_count(&self) -> u32 {
        self.owner.0.thread_count
    }

    #[inline]
    pub fn load_avg(&self) -> [f32; 3] {
        self.owner.0.load_avg
    }

    #[inline]
    pub fn uptime_secs(&self) -> u64 {
        self.owner.0.uptime_secs
    }

    #[inline]
    pub fn wall_time_secs(&self) -> u64 {
        self.owner.0.wall_time_secs
    }

    #[inline]
    pub fn sample_count(&self) -> u64 {
        self.owner.0.sample_count
    }

    /// Computes all live running processes scoped to `folder` (including subfolders,
    /// descendants up to 32 levels deep, hot CPU/GPU indicators, and `blaze-shell` pane
    /// attribution), sorted hottest-first.
    pub fn folder_processes_in<'b>(
        &self,
        folder: &str,
        own_pid: u32,
        pane_roots: &[ShellPanePid],
    ) -> FolderProcSummary using alloc: Alloc<'b> {
        let mut entries: Vec<FolderProcEntry> = Vec::new();
        let state = &self.owner.0;
        if folder.is_empty() || state.computed_procs.is_empty() {
            return FolderProcSummary {
                folder: String::from_str(folder),
                entries,
                total_cpu_pct: 0.0,
                total_gpu_pct: 0.0,
                total_mem_bytes: 0,
                is_hot: false,
                primary_name: String::new(),
            };
        }

        let mut by_pid = BTreeMap::new();
        for proc in state.computed_procs.iter() {
            by_pid.insert(proc.pid, proc);
        }

        // Index pane root PID -> ShellPanePid and identify panes whose root cwd is in `folder`.
        let mut pane_by_pid = BTreeMap::new();
        let mut panes_in_folder = BTreeSet::new();
        for &root in pane_roots.iter().rev() {
            pane_by_pid.insert(root.pid, root);
            if let Some(root_proc) = by_pid.get(&root.pid) {
                if path_is_within(root_proc.cwd.as_str(), folder) {
                    panes_in_folder.insert(root.pane_id);
                }
            }
        }

        for proc in state.computed_procs.iter() {
            if proc.pid == own_pid {
                continue;
            }

            let direct_match = path_is_within(proc.cwd.as_str(), folder)
                || (proc.cwd.is_empty()
                    && pane_by_pid
                        .get(&proc.pid)
                        .is_some_and(|sp| panes_in_folder.contains(&sp.pane_id)));

            // A missing process can still be a known pane root. Keep that final PID
            // in the walk, and never cross the shell when attributing folder membership.
            let mut lineage = [proc; MAX_ANCESTOR_DEPTH];
            let mut count = 0;
            let mut cur = proc.ppid;
            let mut below_shell = true;
            let mut matched = direct_match;
            for depth in 0..MAX_ANCESTOR_DEPTH {
                if cur <= 1 || cur == proc.pid || lineage.iter().take(count).any(|p| p.pid == cur) {
                    break;
                }
                below_shell &= cur != own_pid;
                let ancestor = by_pid.get(&cur).copied();
                if below_shell && !matched {
                    matched = match ancestor {
                        Some(p) if !p.cwd.is_empty() => path_is_within(p.cwd.as_str(), folder),
                        Some(_) | None => pane_by_pid
                            .get(&cur)
                            .is_some_and(|sp| panes_in_folder.contains(&sp.pane_id)),
                    };
                }
                let (Some(p), Some(slot)) = (ancestor, lineage.get_mut(depth)) else { break };
                *slot = p;
                if count < MAX_ANCESTOR_DEPTH {
                    count += 1;
                }
                cur = p.ppid;
            }
            if !matched {
                continue;
            }
            let via_descendant = !direct_match;
            let ancestors = lineage.iter().copied().take(count);

            // Pane attribution includes the process itself.
            let mut shell_pane = None;
            if !pane_by_pid.is_empty() {
                let mut cur = proc.pid;
                for _ in 0..=MAX_ANCESTOR_DEPTH {
                    if cur <= 1 || cur == own_pid {
                        break;
                    }
                    if let Some(&sp) = pane_by_pid.get(&cur) {
                        shell_pane = Some(sp);
                        break;
                    }
                    let Some(p) = by_pid.get(&cur) else { break };
                    cur = p.ppid;
                }
            }

            let is_hot = proc.cpu_pct >= HOT_CPU_PCT || proc.gpu_pct >= HOT_GPU_PCT;
            let uptime_secs = if state.wall_time_secs > 0 && proc.start_time_secs > 0 {
                state.wall_time_secs.saturating_sub(proc.start_time_secs)
            } else {
                0
            };
            let parent_name = match by_pid.get(&proc.ppid) {
                Some(parent) if proc.ppid != 0 && proc.ppid != proc.pid => {
                    String::from_str(parent.name.as_str())
                }
                Some(_) | None => String::new(),
            };

            let mut origin_app_pos: Option<usize> = None;
            let mut origin_app_bundle_path: Option<&str> = None;
            let mut origin_app_name = String::new();

            if shell_pane.is_some() {
                origin_app_name.push_str("blaze-shell");
                origin_app_bundle_path = by_pid.get(&own_pid).and_then(|p| p.app_bundle_path.as_deref());
                origin_app_pos = ancestors.clone().position(|p| p.pid == own_pid);
            } else {
                let found_app = ancestors.clone().enumerate()
                    .filter(|(_, p)| p.pid != own_pid)
                    .find_map(|(pos, p)| p.app_bundle_path.as_deref().map(|bundle| (pos, bundle)));
                if let Some((mut app_pos, bundle)) = found_app {
                    // Walk up through contiguous ancestors belonging to the same `.app` bundle
                    // so helper binaries inside the bundle (e.g. `Antigravity.app -> language_server`)
                    // stay visible in `origin_chain` underneath the host app.
                    let start = app_pos.checked_add(1).unwrap_or(count);
                    for (index, next) in ancestors.clone().enumerate().skip(start) {
                        if next.pid == own_pid {
                            break;
                        }
                        if next.app_bundle_path.as_ref().map(|p| p.as_str()) == Some(bundle) {
                            app_pos = index;
                        } else {
                            break;
                        }
                    }
                    origin_app_pos = Some(app_pos);
                    origin_app_bundle_path = Some(bundle);
                    origin_app_name.push_str(app_display_name(bundle));
                } else if let Some(bundle) = proc.app_bundle_path.as_ref() {
                    origin_app_bundle_path = Some(bundle.as_str());
                    origin_app_name.push_str(app_display_name(bundle.as_str()));
                } else {
                    for anc in ancestors.clone() {
                        if anc.pid == own_pid {
                            continue;
                        }
                        let name = anc.name.as_str();
                        if !is_os_wrapper_for_origin(name) {
                            origin_app_name.push_str(name);
                            break;
                        }
                    }
                }
            }

            let mut hop_buf = [""; MAX_ANCESTOR_DEPTH];
            let mut hop_len = 0usize;
            let mut prev = "";
            let limit = origin_app_pos.and_then(|pos| pos.checked_add(1)).unwrap_or(count);
            for (pos, ancestor) in ancestors.take(limit).enumerate().rev() {
                let hop = if origin_app_pos == Some(pos) {
                    origin_app_name.as_str()
                } else {
                    let name = ancestor.name.as_str();
                    if is_noisy_chain_wrapper(name) {
                        continue;
                    }
                    name
                };
                if !hop.is_empty() && !prev.eq_ignore_ascii_case(hop) {
                    if let Some(slot) = hop_buf.get_mut(hop_len) {
                        *slot = hop;
                        if hop_len < MAX_ANCESTOR_DEPTH {
                            hop_len += 1;
                        }
                        prev = hop;
                    }
                }
            }

            const MAX_CHAIN_HOPS: usize = 4;
            let mut origin_chain = String::new();
            let keep_origin = origin_app_pos.is_some() && hop_len > MAX_CHAIN_HOPS;
            let tail = hop_len.saturating_sub(if keep_origin { MAX_CHAIN_HOPS - 1 } else { MAX_CHAIN_HOPS });
            let mut last = "";
            for (i, &hop) in hop_buf.iter().take(hop_len).enumerate() {
                if (i >= tail || (i == 0 && keep_origin)) && !last.eq_ignore_ascii_case(hop) {
                    if !origin_chain.is_empty() {
                        origin_chain.push_str(" › ");
                    }
                    origin_chain.push_str(hop);
                    last = hop;
                }
            }

            let mut entry = FolderProcEntry {
                pid: proc.pid,
                ppid: proc.ppid,
                name: String::from_str(proc.name.as_str()),
                parent_name,
                cwd: String::from_str(proc.cwd.as_str()),
                rel_dir: String::from_str(relative_subpath(proc.cwd.as_str(), folder)),
                exe_path: String::from_str(proc.exe_path.as_str()),
                app_bundle_path: None,
                cpu_pct: proc.cpu_pct,
                gpu_pct: proc.gpu_pct,
                mem_bytes: proc.mem_bytes,
                threads: proc.threads,
                uptime_secs,
                is_hot,
                via_descendant,
                shell_pane,
                origin_app_name,
                origin_app_bundle_path: None,
                origin_chain,
            };
            if let Some(path) = proc.app_bundle_path.as_deref() {
                replace_linear(&mut entry.app_bundle_path, Some(String::from_str(path))).drop_with(alloc);
            }
            if let Some(path) = origin_app_bundle_path {
                replace_linear(&mut entry.origin_app_bundle_path, Some(String::from_str(path))).drop_with(alloc);
            }
            entries.push(entry);
        }

        panes_in_folder.drop_with(alloc);
        pane_by_pid.drop_with(alloc);
        by_pid.drop_with(alloc);

        sort_entries(entries.as_mut_slice(), |a, b| {
            b.is_hot
                .cmp(&a.is_hot)
                .then_with(|| (b.cpu_pct + b.gpu_pct).total_cmp(&(a.cpu_pct + a.gpu_pct)))
                .then_with(|| b.mem_bytes.cmp(&a.mem_bytes))
                .then_with(|| a.pid.cmp(&b.pid))
        });

        let mut total_cpu_pct = 0.0f32;
        let mut total_gpu_pct = 0.0f32;
        let mut total_mem_bytes = 0u64;
        let mut any_entry_hot = false;
        for entry in entries.iter() {
            total_cpu_pct += entry.cpu_pct;
            total_gpu_pct += entry.gpu_pct;
            total_mem_bytes = total_mem_bytes.saturating_add(entry.mem_bytes);
            any_entry_hot |= entry.is_hot;
        }
        let is_hot = total_cpu_pct >= HOT_CPU_PCT || total_gpu_pct >= HOT_GPU_PCT || any_entry_hot;
        let primary_name = match entries.first() {
            Some(first) => String::from_str(first.name.as_str()),
            None => String::new(),
        };

        FolderProcSummary {
            folder: String::from_str(folder),
            entries,
            total_cpu_pct,
            total_gpu_pct,
            total_mem_bytes,
            is_hot,
            primary_name,
        }
    }
}

// Slice sorting permutes the owners and never discards one.
fn sort_entries<T>(#[blaze::consumes] rows: &mut [T], compare: impl FnMut(&T, &T) -> Ordering) {
    rows.sort_unstable_by(compare);
}

fn release_monitor(#[blaze::consumes] (state, alloc): (MonitorState, Alloc<'_>)) {
    state.prev_procs.drop_with(alloc);
    state.rows.drop_with_alloc_elems(alloc);
    state.computed_procs.drop_with_alloc_elems(alloc);
    state.gpu.drop_with(alloc);
    state.core_utils.drop_with(alloc);
    state.prev_cores.drop_with(alloc);
    state.collapsed.drop_with(alloc);
    state.filter.drop_with(alloc);
}

impl MonitorState {
    fn apply_snapshot(&mut self, #[blaze::consumes] snap: RawSnapshot) using alloc: Alloc<'_> {
        let mut snap = LinearGuard::new(snap, |s| s.drop_with(alloc));
        if (self.paused && self.sample_count > 0)
            || self.prev_timestamp_ns.is_some_and(|prev| snap.timestamp_ns <= prev)
        {
            return;
        }

        // Keep both owners guarded until all allocations for the new baseline
        // have succeeded. Reverse insertion makes the first PID win.
        let mut next_prev_procs = LinearGuard::new(BTreeMap::new(), |map| map.drop_with(alloc));
        for (first_index, proc) in snap.processes.as_mut_slice().iter_mut().enumerate().rev() {
            next_prev_procs.insert(proc.pid, PrevProcCounters {
                first_index,
                start_time_secs: proc.start_time_secs,
                cpu_time_ns: proc.cpu_time_ns,
                gpu_time_ns: proc.gpu_time_ns,
                disk_read_bytes: proc.disk_read_bytes,
                disk_write_bytes: proc.disk_write_bytes,
            });
            if proc.app_bundle_path.is_none() {
                if let Some(bundle) = extract_app_bundle_path(proc.exe_path.as_str()) {
                    let path = String::from_str(bundle);
                    replace_linear(&mut proc.app_bundle_path, Some(path)).drop_with(alloc);
                }
            }
        }
        let additional = next_prev_procs.len().saturating_sub(self.computed_procs.len());
        self.computed_procs.reserve(additional);
        let additional = snap.cores.len().saturating_sub(self.core_utils.len());
        self.core_utils.reserve(additional);
        let RawSnapshot {
            timestamp_ns, wall_time_secs, cores, mem, gpu, mut processes, load_avg, uptime_secs,
        } = LinearGuard::dismiss(snap);

        // 1. Per-core and aggregate CPU delta utilization.
        self.core_utils.clear();
        if self.prev_cores.len() == cores.len() && !cores.is_empty() {
            let mut sum_active: u128 = 0;
            let mut sum_total: u128 = 0;
            for (cur, prev) in cores.iter().zip(self.prev_cores.iter()) {
                // A high bit in either sample establishes the width for the entire core.
                let bits = cur.user | cur.system | cur.nice | cur.idle
                    | prev.user | prev.system | prev.nice | prev.idle;
                let range = if bits <= u64::from(u32::MAX) { 1u128 << 32 } else { 1u128 << 64 };
                let d_user = tick_delta(cur.user, prev.user, range);
                let d_sys = tick_delta(cur.system, prev.system, range);
                let d_nice = tick_delta(cur.nice, prev.nice, range);
                let d_idle = tick_delta(cur.idle, prev.idle, range);
                // Each counter is at most u64::MAX. Even four per CoreTicks across
                // an addressable slice fit u128 (32 bytes per element).
                let d_active = [d_user, d_sys, d_nice].into_iter().sum::<u128>();
                let d_total = [d_active, d_idle].into_iter().sum::<u128>();
                self.core_utils.push(counter_pct(d_active, d_total, 100.0));
                sum_active = sum_active.saturating_add(d_active);
                sum_total = sum_total.saturating_add(d_total);
            }
            self.total_cpu_pct = counter_pct(sum_active, sum_total, 100.0);
        } else {
            for _ in 0..cores.len() {
                self.core_utils.push(0.0);
            }
            self.total_cpu_pct = 0.0;
        }
        replace_linear(&mut self.prev_cores, cores).drop_with(alloc);

        // 2. Per-process CPU %, GPU %, and disk bytes/sec deltas.
        let dt_ns = self
            .prev_timestamp_ns
            .map(|prev| timestamp_ns.saturating_sub(prev))
            .unwrap_or(0);
        while let Some(proc) = self.computed_procs.pop() {
            proc.drop_with(alloc);
        }

        let mut total_threads: u32 = 0;
        let duplicates = next_prev_procs.len() != processes.len();
        while let Some(proc) = processes.pop() {
            if duplicates && next_prev_procs.get(&proc.pid)
                .is_some_and(|p| p.first_index != processes.len())
            {
                proc.drop_with(alloc);
                continue;
            }
            total_threads = total_threads.saturating_add(proc.threads);
            // Zero means unknown. Distinct known start times prove PID reuse.
            let (cpu_pct, gpu_pct, disk_bps) = match self.prev_procs.get(&proc.pid) {
                Some(prev)
                    if dt_ns > 0
                        && (prev.start_time_secs == 0
                            || proc.start_time_secs == 0
                            || prev.start_time_secs == proc.start_time_secs) =>
                {
                    let range = 1u128 << 64;
                    let d_cpu = tick_delta(proc.cpu_time_ns, prev.cpu_time_ns, range);
                    let d_gpu = tick_delta(proc.gpu_time_ns, prev.gpu_time_ns, range);
                    // A reset in one direction must not cancel progress in the other.
                    let reads = tick_delta(proc.disk_read_bytes, prev.disk_read_bytes, range);
                    let writes = tick_delta(proc.disk_write_bytes, prev.disk_write_bytes, range);
                    let d_disk = reads.checked_add(writes);
                    // dt_ns >= 1 bounds both percentages by u64::MAX * 100,
                    // well within finite f32 range even for multi-core usage.
                    let cpu = counter_pct(d_cpu, u128::from(dt_ns), f32::MAX);
                    let gpu = counter_pct(d_gpu, u128::from(dt_ns), f32::MAX);
                    let bps = d_disk.and_then(|n| n.checked_mul(1_000_000_000))
                        .and_then(|n| n.checked_div(u128::from(dt_ns)))
                        .and_then(|n| u64::try_from(n).ok()).unwrap_or(u64::MAX);
                    (cpu, gpu, bps)
                }
                Some(_) | None => (0.0, 0.0, 0),
            };
            self.computed_procs.push(ComputedProc {
                pid: proc.pid,
                ppid: proc.ppid,
                name: proc.name,
                cwd: proc.cwd,
                exe_path: proc.exe_path,
                app_bundle_path: proc.app_bundle_path,
                cpu_pct,
                gpu_pct,
                gpu_queues: proc.gpu_queues,
                mem_bytes: proc.mem_bytes,
                disk_bps,
                threads: proc.threads,
                start_time_secs: proc.start_time_secs,
            });
        }

        processes.drop_with(alloc);
        // Canonical traversal makes cycle breaks and floating-point rollups
        // independent of the host's process enumeration order.
        sort_entries(self.computed_procs.as_mut_slice(), |a, b| a.pid.cmp(&b.pid));
        replace_linear(&mut self.prev_procs, LinearGuard::dismiss(next_prev_procs)).drop_with(alloc);
        self.prev_timestamp_ns = Some(timestamp_ns);
        self.wall_time_secs = wall_time_secs;
        self.process_count = self.computed_procs.len();
        self.thread_count = total_threads;
        self.mem = mem;
        replace_linear(&mut self.gpu, gpu).drop_with(alloc);
        self.load_avg = load_avg.map(|load| {
            if load.is_finite() && load > 0.0 { load } else { 0.0 }
        });
        self.uptime_secs = uptime_secs;
        self.sample_count = self.sample_count.saturating_add(1);

        // 3. Push history rings.
        self.cpu_history.push(self.total_cpu_pct);
        self.gpu_history.push(self.gpu.device_util_pct);
        self.gpu_renderer_history.push(self.gpu.renderer_util_pct);
        self.gpu_tiler_history.push(self.gpu.tiler_util_pct);
        // Shell renders the current readings alongside the plots. Publish the
        // same sanitized values even when the driver supplied NaN or infinity.
        self.gpu.device_util_pct = self.gpu_history.latest();
        self.gpu.renderer_util_pct = self.gpu_renderer_history.latest();
        self.gpu.tiler_util_pct = self.gpu_tiler_history.latest();
        self.mem_history.push(self.mem.used_pct());

        // 4. Rebuild display rows.
        self.rebuild_rows(alloc);
    }

    fn rebuild_rows(&mut self, alloc: Alloc<'_>) {
        while let Some(row) = self.rows.pop() {
            row.drop_with(alloc);
        }
        let n = self.computed_procs.len();
        if n == 0 {
            return;
        }
        if self.tree_mode {
            with alloc = alloc { self.rebuild_tree_rows(); }
        } else {
            with alloc = alloc { self.rebuild_flat_rows(); }
        }
    }

    fn rebuild_flat_rows(&mut self) using alloc: Alloc<'_> {
        let query = self.filter.as_str();
        let mut matching: Vec<&ComputedProc> = Vec::new();
        for proc in self.computed_procs.iter() {
            if matches_filter(proc, query) {
                matching.push(proc);
            }
        }

        let sort = self.sort;
        let ascending = self.ascending;
        matching.as_mut_slice().sort_unstable_by(|&pa, &pb| {
            compare_rows(
                sort,
                ascending,
                SortKey {
                    cpu: pa.cpu_pct,
                    gpu: pa.gpu_pct,
                    mem: pa.mem_bytes,
                    pid: pa.pid,
                    name: pa.name.as_str(),
                },
                SortKey {
                    cpu: pb.cpu_pct,
                    gpu: pb.gpu_pct,
                    mem: pb.mem_bytes,
                    pid: pb.pid,
                    name: pb.name.as_str(),
                },
            )
        });

        let total = matching.len();
        for (pos, &proc) in matching.iter().enumerate() {
            self.rows.push(ProcessRow {
                pid: proc.pid,
                ppid: proc.ppid,
                depth: 0,
                has_children: false,
                collapsed: false,
                is_last_sibling: pos.checked_add(1) == Some(total),
                ancestor_mask: 0,
                child_count: 0,
                tree_prefix: String::new(),
                name: String::from_str(proc.name.as_str()),
                cwd: String::from_str(proc.cwd.as_str()),
                exe_path: String::from_str(proc.exe_path.as_str()),
                app_bundle_path: None,
                cpu_pct: proc.cpu_pct,
                subtree_cpu_pct: proc.cpu_pct,
                gpu_pct: proc.gpu_pct,
                subtree_gpu_pct: proc.gpu_pct,
                gpu_queues: proc.gpu_queues,
                mem_bytes: proc.mem_bytes,
                subtree_mem_bytes: proc.mem_bytes,
                disk_bps: proc.disk_bps,
                subtree_disk_bps: proc.disk_bps,
                threads: proc.threads,
                subtree_threads: proc.threads,
                start_time_secs: proc.start_time_secs,
            });
        }
        matching.drop_with(alloc);
    }

    fn rebuild_tree_rows(&mut self) using alloc: Alloc<'_> {
        let n = self.computed_procs.len();
        let query = self.filter.as_str();
        let filtering = !query.is_empty();

        // 1. Map each unique PID to its index.
        let mut pid_to_idx = BTreeMap::new();
        for (i, proc) in self.computed_procs.iter().enumerate() {
            pid_to_idx.insert(proc.pid, i);
        }

        // 2. Resolve parent index per node, treating ppid == 0 or self-parent as root.
        let initial = n.min(4096);
        let mut parent_idx: Vec<Option<usize>> = Vec::with_capacity(initial);
        for proc in self.computed_procs.iter() {
            let parent = if proc.ppid == 0 || proc.ppid == proc.pid {
                None
            } else {
                pid_to_idx.get(&proc.ppid).copied()
            };
            parent_idx.push(parent);
        }
        pid_to_idx.drop_with(alloc);

        // 3. Break any multi-node parent cycles defensively so the graph is a strict forest.
        // state: 0 = unvisited, 1 = on current path, 2 = verified acyclic.
        let mut state: Vec<u8> = Vec::with_capacity(initial);
        for _ in 0..n {
            state.push(0);
        }
        let mut path: Vec<usize> = Vec::new();
        for start in 0..n {
            if state.as_slice().get(start) != Some(&0) {
                continue;
            }
            path.clear();
            let mut cur = start;
            while let Some(mark) = state.get_mut_at(cur) {
                *mark = 1;
                path.push(cur);
                let Some(parent) = parent_idx.get_mut_at(cur) else { break };
                let Some(p) = *parent else { break };
                match state.as_slice().get(p) {
                    Some(0) => cur = p,
                    Some(1) => {
                        // Cycle detected: detach the current node as a root.
                        *parent = None;
                        break;
                    }
                    Some(_) | None => break,
                }
            }
            for &node in path.iter() {
                if let Some(mark) = state.get_mut_at(node) {
                    *mark = 2;
                }
            }
        }

        path.clear();
        state.drop_with(alloc);

        // 4. Build parent -> children adjacency lists and roots list.
        let mut children: Vec<Vec<usize>> = Vec::with_capacity(initial);
        for _ in 0..n {
            children.push(Vec::new());
        }
        let mut roots: Vec<usize> = Vec::new();
        for (i, parent) in parent_idx.as_mut_slice().iter_mut().enumerate() {
            if let Some(p) = *parent {
                if let Some(list) = children.get_mut_at(p) {
                    list.push(i);
                    continue;
                }
                // Keep traversal and bottom-up aggregation consistent for orphan nodes.
                *parent = None;
            }
            roots.push(i);
        }

        // 5. Compute top-down order iteratively so its reverse is a valid bottom-up post-order.
        let mut order: Vec<usize> = Vec::with_capacity(initial);
        // Reuse the cycle walk's scratch space. Each process in the
        // cycle-free forest enters the stack exactly once.
        for &r in roots.iter() {
            path.push(r);
        }
        while let Some(node) = path.pop() {
            order.push(node);
            if let Some(list) = children.as_slice().get(node) {
                for &child in list.iter() {
                    path.push(child);
                }
            }
        }
        path.drop_with(alloc);

        // 6. Bottom-up rollup of subtree CPU, GPU, memory, disk, threads, descendant counts, and filter visibility.
        #[derive(Clone, Copy)]
        struct Subtree<'p> {
            proc: &'p ComputedProc,
            cpu: f32,
            gpu: f32,
            mem: u64,
            disk: u64,
            threads: u32,
            descendants: u32,
            visible: bool,
        }
        let mut totals: Vec<Subtree<'_>> = Vec::with_capacity(initial);
        for proc in self.computed_procs.iter() {
            totals.push(Subtree {
                proc,
                cpu: proc.cpu_pct,
                gpu: proc.gpu_pct,
                mem: proc.mem_bytes,
                disk: proc.disk_bps,
                threads: proc.threads,
                descendants: 0,
                visible: !filtering || matches_filter(proc, query),
            });
        }

        for &idx in order.iter().rev() {
            if let (Some(&Some(p)), Some(&child)) =
                (parent_idx.as_slice().get(idx), totals.as_slice().get(idx))
            {
                if let Some(parent) = totals.get_mut_at(p) {
                    parent.cpu += child.cpu;
                    parent.gpu += child.gpu;
                    parent.mem = parent.mem.saturating_add(child.mem);
                    parent.disk = parent.disk.saturating_add(child.disk);
                    parent.threads = parent.threads.saturating_add(child.threads);
                    parent.descendants = parent.descendants.saturating_add(1)
                        .saturating_add(child.descendants);
                    parent.visible |= child.visible;
                }
            }
        }

        order.drop_with(alloc);
        parent_idx.drop_with(alloc);

        // 7. Filter roots and child lists to visible nodes, and sort each sibling list by subtree values.
        let sort = self.sort;
        let ascending = self.ascending;
        let nodes = totals.as_slice();
        let key = |idx: usize| nodes.get(idx).map(|node| SortKey {
            cpu: node.cpu,
            gpu: node.gpu,
            mem: node.mem,
            pid: node.proc.pid,
            name: node.proc.name.as_str(),
        });
        let cmp_nodes = |&a: &usize, &b: &usize| -> Ordering {
            match (key(a), key(b)) {
                (Some(left), Some(right)) => compare_rows(sort, ascending, left, right)
                    .then_with(|| a.cmp(&b)),
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (None, None) => a.cmp(&b),
            }
        };

        let sort_siblings = |list: &mut Vec<usize>| {
            if filtering {
                // The order before sorting is irrelevant. Each swap removes one invisible PID.
                for pos in (0..list.len()).rev() {
                    if list.as_slice().get(pos).and_then(|&i| nodes.get(i)).is_some_and(|node| !node.visible) {
                        list.remove_swap(pos);
                    }
                }
            }
            list.as_mut_slice().sort_unstable_by(cmp_nodes);
        };
        sort_siblings(&mut roots);
        let mut lists = children.as_mut_slice();
        while let [list, rest @ ..] = lists {
            sort_siblings(list);
            lists = rest;
        }

        // 8. Iterative DFS emission with clean box-drawing prefixes.
        struct DfsFrame {
            node: usize,
            depth: u16,
            is_last: bool,
            ancestor_mask: u64,
        }

        let mut stack: Vec<DfsFrame> = Vec::with_capacity(initial);
        let root_count = roots.len();
        for (pos, &r) in roots.iter().enumerate().rev() {
            stack.push(DfsFrame {
                node: r,
                depth: 0,
                is_last: pos.checked_add(1) == Some(root_count),
                ancestor_mask: 0,
            });
        }

        while let Some(frame) = stack.pop() {
            let (Some(node), Some(list)) = (nodes.get(frame.node), children.as_slice().get(frame.node)) else {
                break;
            };
            let proc = node.proc;
            let node_children = list.as_slice();
            let ancestor_mask = frame.ancestor_mask;
            let mut tree_prefix = String::new();
            if frame.depth > 0 {
                // Match the 64 guide levels representable in the display mask, even for
                // arbitrarily deep chains. Keep depth up to the row's u16 limit.
                for level in 0..(frame.depth - 1).min(64) {
                    if ancestor_mask & (1u64.unbounded_shl(u32::from(level))) != 0 {
                        tree_prefix.push_str("│  ");
                    } else {
                        tree_prefix.push_str("   ");
                    }
                }
                if frame.is_last {
                    tree_prefix.push_str("└─ ");
                } else {
                    tree_prefix.push_str("├─ ");
                }
            }

            let has_children = !node_children.is_empty();
            // Auto-expand filtered branches so matching descendants stay visible.
            let collapsed = has_children && !filtering && self.collapsed.contains(&proc.pid);

            self.rows.push(ProcessRow {
                pid: proc.pid,
                ppid: proc.ppid,
                depth: frame.depth,
                has_children,
                collapsed,
                is_last_sibling: frame.is_last,
                ancestor_mask,
                child_count: node.descendants,
                tree_prefix,
                name: String::from_str(proc.name.as_str()),
                cwd: String::from_str(proc.cwd.as_str()),
                exe_path: String::from_str(proc.exe_path.as_str()),
                app_bundle_path: None,
                cpu_pct: proc.cpu_pct,
                subtree_cpu_pct: node.cpu,
                gpu_pct: proc.gpu_pct,
                subtree_gpu_pct: node.gpu,
                gpu_queues: proc.gpu_queues,
                mem_bytes: proc.mem_bytes,
                subtree_mem_bytes: node.mem,
                disk_bps: proc.disk_bps,
                subtree_disk_bps: node.disk,
                threads: proc.threads,
                subtree_threads: node.threads,
                start_time_secs: proc.start_time_secs,
            });

            if has_children && !collapsed {
                let child_mask = if !frame.is_last && frame.depth > 0 {
                    ancestor_mask | 1u64.unbounded_shl(u32::from(frame.depth - 1))
                } else {
                    ancestor_mask
                };
                let count = node_children.len();
                for (pos, &child) in node_children.iter().enumerate().rev() {
                    stack.push(DfsFrame {
                        node: child,
                        depth: frame.depth.saturating_add(1),
                        is_last: pos.checked_add(1) == Some(count),
                        ancestor_mask: child_mask,
                    });
                }
            }
        }
        stack.drop_with(alloc);
        roots.drop_with(alloc);
        children.drop_with_alloc_elems(alloc);
        totals.drop_with(alloc);
    }
}

#[derive(Clone, Copy)]
struct SortKey<'a> {
    cpu: f32,
    gpu: f32,
    mem: u64,
    pid: u32,
    name: &'a str,
}

fn compare_rows(sort: SortColumn, ascending: bool, a: SortKey<'_>, b: SortKey<'_>) -> Ordering {
    let primary = match sort {
        SortColumn::Cpu => a.cpu.total_cmp(&b.cpu).then_with(|| a.mem.cmp(&b.mem)),
        SortColumn::Gpu => a.gpu.total_cmp(&b.gpu).then_with(|| a.mem.cmp(&b.mem)),
        SortColumn::Mem => a.mem.cmp(&b.mem),
        SortColumn::Pid => a.pid.cmp(&b.pid),
        SortColumn::Name => cmp_ignore_ascii_case(a.name, b.name).then_with(|| a.name.cmp(b.name)),
    };
    let ordered = if ascending { primary } else { primary.reverse() };
    ordered.then_with(|| a.pid.cmp(&b.pid))
}

fn cmp_ignore_ascii_case(a: &str, b: &str) -> Ordering {
    let mut ai = a.bytes().map(|c| c.to_ascii_lowercase());
    let mut bi = b.bytes().map(|c| c.to_ascii_lowercase());
    loop {
        match (ai.next(), bi.next()) {
            (Some(x), Some(y)) => {
                let ord = x.cmp(&y);
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            (None, None) => return Ordering::Equal,
            (None, Some(_)) => return Ordering::Less,
            (Some(_), None) => return Ordering::Greater,
        }
    }
}

fn contains_ignore_ascii_case(haystack: &str, needle: &str) -> bool {
    if needle.is_empty() {
        return true;
    }
    let h = haystack.as_bytes();
    let n = needle.as_bytes();
    if n.len() > h.len() {
        return false;
    }
    h.windows(n.len()).any(|w| w.eq_ignore_ascii_case(n))
}

fn format_u32_decimal(mut v: u32, buf: &mut [u8; 10]) -> &str {
    let mut digits = buf.len();
    for (index, slot) in buf.iter_mut().enumerate().rev() {
        let Ok(digit) = u8::try_from(v % 10) else { return "" };
        let Some(&byte) = b"0123456789".get(usize::from(digit)) else { return "" };
        *slot = byte;
        digits = index;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    match buf.get(digits..).map(core::str::from_utf8) {
        Some(Ok(s)) => s,
        Some(Err(_)) | None => "",
    }
}

fn matches_filter(proc: &ComputedProc, query: &str) -> bool {
    if query.is_empty() {
        return true;
    }
    if contains_ignore_ascii_case(proc.name.as_str(), query) {
        return true;
    }
    if contains_ignore_ascii_case(proc.exe_path.as_str(), query) {
        return true;
    }
    let mut pid_buf = [0u8; 10];
    let pid_str = format_u32_decimal(proc.pid, &mut pid_buf);
    contains_ignore_ascii_case(pid_str, query)
}

fn is_os_wrapper_for_origin(name: &str) -> bool {
    name.is_empty()
        || name.eq_ignore_ascii_case("login")
        || name.eq_ignore_ascii_case("launchd")
        || name.eq_ignore_ascii_case("kernel_task")
        || name.eq_ignore_ascii_case("init")
        || name.eq_ignore_ascii_case("systemd")
}

fn is_noisy_chain_wrapper(name: &str) -> bool {
    is_os_wrapper_for_origin(name)
        || name.eq_ignore_ascii_case("sudo")
        || name.eq_ignore_ascii_case("su")
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::{Erased, Inline};

    fn make_proc(
        pid: u32,
        ppid: u32,
        name: &str,
        exe_path: &str,
        cpu_time_ns: u64,
        gpu_time_ns: u64,
        mem_bytes: u64,
        disk_read_bytes: u64,
        disk_write_bytes: u64,
        threads: u32,
    ) -> RawProcess using alloc: Alloc<'_> {
        RawProcess {
            pid,
            ppid,
            uid: 501,
            name: String::from_str(name),
            cwd: String::new(),
            exe_path: String::from_str(exe_path),
            app_bundle_path: None,
            cpu_time_ns,
            gpu_time_ns,
            gpu_queues: if gpu_time_ns > 0 { 2 } else { 0 },
            mem_bytes,
            disk_read_bytes,
            disk_write_bytes,
            threads,
            start_time_secs: 0,
        }
    }

    fn make_gpu(
        model: &str,
        dev: f32,
        ren: f32,
        tiler: f32,
    ) -> RawGpuSample using alloc: Alloc<'_> {
        RawGpuSample {
            model: String::from_str(model),
            core_count: 16,
            device_util_pct: dev,
            renderer_util_pct: ren,
            tiler_util_pct: tiler,
            vram_in_use_bytes: 512 * 1024 * 1024,
            vram_alloc_bytes: 1024 * 1024 * 1024,
        }
    }

    fn make_mem(total: u64, app: u64, wired: u64, compressed: u64) -> RawMemSample {
        RawMemSample {
            total_bytes: total,
            app_bytes: app,
            wired_bytes: wired,
            compressed_bytes: compressed,
            cached_bytes: 128,
            swap_used_bytes: 0,
            swap_total_bytes: 0,
        }
    }

    #[test]
    fn cpu_gpu_disk_delta_math_and_pause_semantics() {
        let arena = Inline::<131_072>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();

        let mut engine = SysMonEngine::new_in(alloc);
        assert!(engine.tree_mode());
        assert_eq!(engine.sort(), SortColumn::Cpu);
        assert!(!engine.ascending());
        assert!(!engine.paused());
        assert_eq!(engine.sample_count(), 0);

        // Pausing before the very first snapshot must still accept sample #1 so the UI is not blank.
        engine.toggle_pause();
        assert!(engine.paused());

        with alloc = alloc {
            let mut cores1 = Vec::new();
            cores1.push(CoreTicks { user: 100, system: 50, idle: 850, nice: 0 });
            cores1.push(CoreTicks { user: 200, system: 100, idle: 700, nice: 0 });
            let mut procs1 = Vec::new();
            procs1.push(make_proc(
                10,
                0,
                "worker",
                "/usr/local/bin/worker",
                1_000_000_000,
                500_000_000,
                4096,
                10_000,
                5_000,
                4,
            ));
            engine.ingest(RawSnapshot {
                timestamp_ns: 1_000_000_000,
                wall_time_secs: 1_700_000_000,
                cores: cores1,
                mem: make_mem(1000, 300, 150, 50),
                gpu: make_gpu("Apple M4 Max", 25.0, 20.0, 15.0),
                processes: procs1,
                load_avg: [1.5, 1.2, 0.9],
                uptime_secs: 3600,
            });
        }
        assert_eq!(engine.sample_count(), 1);
        assert_eq!(engine.wall_time_secs(), 1_700_000_000);
        assert_eq!(engine.core_utils(), &[0.0, 0.0]);
        assert_eq!(engine.total_cpu_pct(), 0.0);
        assert_eq!(engine.mem().used_bytes(), 500);
        assert!((engine.mem().used_pct() - 50.0).abs() < 1e-4);
        assert_eq!(engine.gpu().model.as_str(), "Apple M4 Max");
        let copy = with alloc = alloc { engine.gpu().clone_in() };
        assert!(copy == *engine.gpu());
        copy.drop_with(alloc);
        assert_eq!(engine.process_count(), 1);
        assert_eq!(engine.thread_count(), 4);
        assert_eq!(engine.load_avg(), [1.5, 1.2, 0.9]);
        assert_eq!(engine.uptime_secs(), 3600);

        // While paused and sample_count > 0, subsequent snapshots are ignored.
        engine.ingest(RawSnapshot {
            timestamp_ns: 2_000_000_000,
            wall_time_secs: 1_700_009_999,
            cores: Vec::new(),
            mem: make_mem(1000, 900, 0, 0),
            gpu: RawGpuSample::empty(),
            processes: Vec::new(),
            load_avg: [9.0, 9.0, 9.0],
            uptime_secs: 9999,
        });
        assert_eq!(engine.sample_count(), 1);
        assert_eq!(engine.uptime_secs(), 3600);
        assert_eq!(engine.wall_time_secs(), 1_700_000_000);

        // Unpause and feed sample #2 after dt = 500ms (0.5s).
        engine.toggle_pause();
        with alloc = alloc {
            let mut cores2 = Vec::new();
            // Core 0: d_user=50, d_sys=25, d_nice=5, d_idle=20 => 80 / 100 = 80%
            cores2.push(CoreTicks { user: 150, system: 75, idle: 870, nice: 5 });
            // Core 1: d_user=10, d_sys=10, d_nice=0, d_idle=80 => 20 / 100 = 20%
            cores2.push(CoreTicks { user: 210, system: 110, idle: 780, nice: 0 });
            // Aggregate: (80 + 20) / (100 + 100) = 50%

            let mut procs2 = Vec::new();
            // dt = 500_000_000 ns (0.5s):
            // d_cpu = 750_000_000 ns => 150.0% (multi-core process!)
            // d_gpu = 125_000_000 ns => 25.0%
            // d_disk = (15_000 + 10_000) - (10_000 + 5_000) = 10_000 bytes over 0.5s => 20_000 B/s
            let mut worker2 = make_proc(
                10,
                0,
                "worker",
                "/usr/local/bin/worker",
                1_750_000_000,
                625_000_000,
                8192,
                15_000,
                10_000,
                6,
            );
            worker2.start_time_secs = 1_699_999_900;
            procs2.push(worker2);
            engine.ingest(RawSnapshot {
                timestamp_ns: 1_500_000_000,
                wall_time_secs: 1_700_000_001,
                cores: cores2,
                mem: make_mem(1000, 400, 200, 100),
                gpu: make_gpu("Apple M4 Max", 42.0, 35.0, 18.0),
                processes: procs2,
                load_avg: [2.0, 1.5, 1.0],
                uptime_secs: 3601,
            });
        }

        assert_eq!(engine.sample_count(), 2);
        assert_eq!(engine.wall_time_secs(), 1_700_000_001);
        assert!((engine.core_utils()[0] - 80.0).abs() < 1e-4);
        assert!((engine.core_utils()[1] - 20.0).abs() < 1e-4);
        assert!((engine.total_cpu_pct() - 50.0).abs() < 1e-4);
        assert_eq!(engine.rows().len(), 1);
        let r = &engine.rows()[0];
        assert!((r.cpu_pct - 150.0).abs() < 1e-3);
        assert!((r.gpu_pct - 25.0).abs() < 1e-3);
        assert_eq!(r.disk_bps, 20_000);
        assert_eq!(r.threads, 6);
        assert_eq!(r.gpu_queues, 2);
        assert_eq!(r.start_time_secs, 1_699_999_900);

        // History rings should hold 2 points.
        assert_eq!(engine.cpu_history().len(), 2);
        assert!((engine.cpu_history().latest() - 50.0).abs() < 1e-4);
        assert!((engine.gpu_history().latest() - 42.0).abs() < 1e-4);
        assert!((engine.gpu_renderer_history().latest() - 35.0).abs() < 1e-4);
        assert!((engine.gpu_tiler_history().latest() - 18.0).abs() < 1e-4);
        assert!((engine.mem_history().latest() - 70.0).abs() < 1e-4);
    }

    #[test]
    fn scheduler_ticks_preserve_wrap_and_wide_totals() {
        let arena = Inline::<131_072>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();
        let mut engine = SysMonEngine::new_in(alloc);
        let snapshot = |timestamp_ns, user, idle| with alloc = alloc {
            RawSnapshot {
                timestamp_ns,
                wall_time_secs: 0,
                cores: Vec::from_slice(&[CoreTicks { user, system: 0, idle, nice: 0 }]),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: Vec::new(),
                load_avg: [0.0; 3],
                uptime_secs: 0,
            }
        };
        engine.ingest(snapshot(1, u64::from(u32::MAX) - 1, 0));
        engine.ingest(snapshot(2, 2, 12)); // Four active ticks across the Mach wrap.
        assert_eq!(engine.core_utils(), &[25.0]);
        assert_eq!(engine.total_cpu_pct(), 25.0);
        engine.ingest(snapshot(3, 1, 13)); // Small regression.
        assert_eq!(engine.total_cpu_pct(), 0.0);
        engine.ingest(snapshot(4, u64::MAX, u64::MAX));
        assert_eq!(engine.total_cpu_pct(), 50.0);
        engine.ingest(snapshot(5, 2, 0));
        assert_eq!(engine.total_cpu_pct(), 75.0);

        // Wide idle ticks rule out a Mach wrap when the user counter resets.
        engine.ingest(snapshot(6, 3_000_000_000, 5_000_000_000));
        engine.ingest(snapshot(7, 0, 5_000_000_001));
        assert_eq!(engine.core_utils(), &[0.0]);
        assert_eq!(engine.total_cpu_pct(), 0.0);
    }

    #[test]
    fn shell_readings_are_finite_and_match_history() {
        let arena = Inline::<131_072>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();
        let mut engine = SysMonEngine::new_in(alloc);
        with alloc = alloc {
            engine.ingest(RawSnapshot {
                timestamp_ns: 1,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: make_gpu("GPU", f32::NAN, f32::INFINITY, -1.0),
                processes: Vec::new(),
                load_avg: [f32::NAN, f32::INFINITY, 123.0],
                uptime_secs: 0,
            });
        }
        assert_eq!(engine.load_avg(), [0.0, 0.0, 123.0]);
        let gpu = engine.gpu();
        assert_eq!(gpu.device_util_pct, 0.0);
        assert_eq!(gpu.renderer_util_pct, 100.0);
        assert_eq!(gpu.tiler_util_pct, 0.0);
        assert_eq!(gpu.device_util_pct, engine.gpu_history().latest());
        assert_eq!(gpu.renderer_util_pct, engine.gpu_renderer_history().latest());
        assert_eq!(gpu.tiler_util_pct, engine.gpu_tiler_history().latest());
    }

    #[test]
    fn history_ring_clamping_and_wraparound() {
        let mut ring = HistoryRing::<4>::new();
        assert!(ring.is_empty());
        assert_eq!(ring.len(), 0);
        assert_eq!(ring.latest(), 0.0);
        assert_eq!(ring.get(0), 0.0);

        ring.push(-15.0); // clamps to 0.0
        ring.push(25.0);
        ring.push(150.0); // clamps to 100.0
        assert_eq!(ring.len(), 3);
        assert_eq!(ring.get(0), 0.0);
        assert_eq!(ring.get(1), 25.0);
        assert_eq!(ring.get(2), 100.0);
        assert_eq!(ring.get(3), 0.0); // out of bounds
        assert_eq!(ring.latest(), 100.0);

        ring.push(f32::NAN); // sanitized to 0.0
        assert_eq!(ring.len(), 4);
        assert_eq!(ring.get(0), 0.0);
        assert_eq!(ring.get(3), 0.0);

        // Wrap around past capacity 4.
        ring.push(40.0);
        ring.push(60.0);
        assert_eq!(ring.len(), 4);
        assert_eq!(ring.get(0), 100.0);
        assert_eq!(ring.get(1), 0.0);
        assert_eq!(ring.get(2), 40.0);
        assert_eq!(ring.get(3), 60.0);
        assert_eq!(ring.latest(), 60.0);

        // Eq holds because NaN can never enter the ring.
        assert_eq!(ring, ring);

        // Zero-capacity ring is safe.
        let mut zero = HistoryRing::<0>::new();
        zero.push(50.0);
        assert!(zero.is_empty());
        assert_eq!(zero.latest(), 0.0);
    }

    #[test]
    fn extract_app_bundle_path_handles_nested_helpers_and_edge_cases() {
        assert_eq!(
            extract_app_bundle_path(
                "/Applications/Google Chrome.app/Contents/Frameworks/Google Chrome Framework.framework/Versions/130/Helpers/Google Chrome Helper (GPU).app/Contents/MacOS/Google Chrome Helper (GPU)"
            ),
            Some("/Applications/Google Chrome.app")
        );
        assert_eq!(
            extract_app_bundle_path("/Applications/Safari.app/Contents/MacOS/Safari"),
            Some("/Applications/Safari.app")
        );
        assert_eq!(
            extract_app_bundle_path("/Applications/MyTool.app"),
            Some("/Applications/MyTool.app")
        );
        assert_eq!(
            extract_app_bundle_path("/Applications/MyTool.app/"),
            Some("/Applications/MyTool.app")
        );
        assert_eq!(extract_app_bundle_path("/usr/bin/zsh"), None);
        assert_eq!(extract_app_bundle_path("/usr/local/foo.app.bak/bin/run"), None);
        assert_eq!(extract_app_bundle_path("/Applications/.app/Contents/MacOS/x"), None);
        assert_eq!(extract_app_bundle_path(""), None);
    }

    #[test]
    fn tree_rollup_prefixes_collapse_and_filter_auto_expand() {
        let arena = Inline::<262_144>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();

        let mut engine = SysMonEngine::new_in(alloc);

        // Build a two-snapshot sequence so CPU/GPU deltas are non-zero:
        // Root 1 ("launchd") -> 10 ("Chrome", own 10% CPU, 100 mem)
        //                         -> 11 ("Chrome GPU", own 40% CPU, 50% GPU, 200 mem)
        //                            -> 13 ("Shader", own 5% CPU, 50 mem)
        //                         -> 12 ("Chrome Tab", own 20% CPU, 150 mem)
        //                    -> 20 ("Terminal", own 3% CPU, 80 mem)
        //                         -> 21 ("zsh", own 1% CPU, 20 mem)
        let make_tree_snap = |ts: u64, mult: u64| with alloc = alloc {
            let mut procs = Vec::new();
            procs.push(make_proc(1, 0, "launchd", "/sbin/launchd", 10_000_000 * mult, 0, 10, 0, 0, 2));
            procs.push(make_proc(
                10,
                1,
                "Google Chrome",
                "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
                100_000_000 * mult,
                0,
                100,
                0,
                0,
                10,
            ));
            procs.push(make_proc(
                11,
                10,
                "Google Chrome Helper (GPU)",
                "/Applications/Google Chrome.app/Contents/Frameworks/Google Chrome Framework.framework/Versions/130/Helpers/Google Chrome Helper (GPU).app/Contents/MacOS/Google Chrome Helper (GPU)",
                400_000_000 * mult,
                500_000_000 * mult,
                200,
                0,
                0,
                8,
            ));
            procs.push(make_proc(13, 11, "ShaderWorker", "/tmp/shader", 50_000_000 * mult, 0, 50, 0, 0, 1));
            procs.push(make_proc(12, 10, "Chrome Tab", "/Applications/Google Chrome.app/Contents/MacOS/Helper", 200_000_000 * mult, 0, 150, 0, 0, 4));
            procs.push(make_proc(20, 1, "Terminal", "/System/Applications/Utilities/Terminal.app/Contents/MacOS/Terminal", 30_000_000 * mult, 0, 80, 0, 0, 3));
            procs.push(make_proc(21, 20, "zsh", "/bin/zsh", 10_000_000 * mult, 0, 20, 0, 0, 1));
            RawSnapshot {
                timestamp_ns: ts,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: make_mem(10_000, 500, 100, 0),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.5, 0.4, 0.3],
                uptime_secs: 100,
            }
        };

        engine.ingest(make_tree_snap(1_000_000_000, 1));
        engine.ingest(make_tree_snap(2_000_000_000, 2));

        // Expected tree order (Cpu descending by subtree):
        // 1  launchd          ""
        // 10 Google Chrome    "├─ "          (subtree CPU = 10+40+5+20 = 75%, subtree mem = 500, child_count = 3)
        // 11 Chrome GPU       "│  ├─ "       (subtree CPU = 40+5 = 45%, subtree GPU = 50%, child_count = 1)
        // 13 ShaderWorker     "│  │  └─ "
        // 12 Chrome Tab       "│  └─ "
        // 20 Terminal         "└─ "          (subtree CPU = 3+1 = 4%, child_count = 1)
        // 21 zsh              "   └─ "
        let rows = engine.rows();
        assert_eq!(rows.len(), 7);
        assert_eq!(rows[0].pid, 1);
        assert_eq!(rows[0].tree_prefix.as_str(), "");
        assert_eq!(rows[0].child_count, 6);
        assert!((rows[0].subtree_cpu_pct - 80.0).abs() < 1e-3);

        assert_eq!(rows[1].pid, 10);
        assert_eq!(rows[1].depth, 1);
        assert_eq!(rows[1].tree_prefix.as_str(), "├─ ");
        assert!((rows[1].subtree_cpu_pct - 75.0).abs() < 1e-3);
        assert!((rows[1].subtree_gpu_pct - 50.0).abs() < 1e-3);
        assert_eq!(rows[1].subtree_mem_bytes, 500);
        assert_eq!(rows[1].child_count, 3);
        assert!(rows[1].has_children);
        assert!(!rows[1].collapsed);

        assert_eq!(rows[2].pid, 11);
        assert_eq!(rows[2].depth, 2);
        assert_eq!(rows[2].tree_prefix.as_str(), "│  ├─ ");
        // Helper inherits outermost Google Chrome.app bundle!
        assert_eq!(
            rows[2].app_bundle_path.as_ref().map(|s| s.as_str()),
            Some("/Applications/Google Chrome.app")
        );

        assert_eq!(rows[3].pid, 13);
        assert_eq!(rows[3].depth, 3);
        assert_eq!(rows[3].tree_prefix.as_str(), "│  │  └─ ");

        assert_eq!(rows[4].pid, 12);
        assert_eq!(rows[4].depth, 2);
        assert_eq!(rows[4].tree_prefix.as_str(), "│  └─ ");

        assert_eq!(rows[5].pid, 20);
        assert_eq!(rows[5].depth, 1);
        assert_eq!(rows[5].tree_prefix.as_str(), "└─ ");

        assert_eq!(rows[6].pid, 21);
        assert_eq!(rows[6].depth, 2);
        assert_eq!(rows[6].tree_prefix.as_str(), "   └─ ");

        // Collapse PID 10 ("Google Chrome"): its 3 descendants disappear immediately.
        engine.toggle_collapse(10);
        let rows = engine.rows();
        assert_eq!(rows.len(), 4);
        assert_eq!(rows[1].pid, 10);
        assert!(rows[1].collapsed);
        assert!(rows[1].has_children);
        assert_eq!(rows[1].child_count, 3);
        assert_eq!(rows[2].pid, 20);
        assert_eq!(rows[3].pid, 21);

        // Filter by "shader" (case-insensitive): keeps ancestors 1 -> 10 -> 11 -> 13 and AUTO-EXPANDS 10!
        engine.set_filter("SHADER");
        assert_eq!(engine.filter(), "SHADER");
        let rows = engine.rows();
        assert_eq!(rows.len(), 4);
        assert_eq!(rows[0].pid, 1);
        assert_eq!(rows[1].pid, 10);
        assert!(!rows[1].collapsed);
        assert_eq!(rows[2].pid, 11);
        assert_eq!(rows[3].pid, 13);

        // Filter by decimal PID ("21"): keeps launchd -> Terminal -> zsh.
        engine.set_filter("21");
        let rows = engine.rows();
        assert_eq!(rows.len(), 3);
        assert_eq!(rows[0].pid, 1);
        assert_eq!(rows[1].pid, 20);
        assert_eq!(rows[2].pid, 21);

        // Filter by exe_path ("/bin/zsh"): matches zsh and keeps ancestors.
        engine.set_filter("/BIN/ZSH");
        assert_eq!(engine.rows().len(), 3);
        assert_eq!(engine.rows()[2].pid, 21);

        // Clearing filter restores PID 10's collapsed state.
        engine.set_filter("");
        assert_eq!(engine.rows().len(), 4);
        assert!(engine.rows()[1].collapsed);
    }

    #[test]
    fn tree_vs_flat_sorting_and_sort_toggle() {
        let arena = Inline::<262_144>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();

        let mut engine = SysMonEngine::new_in(alloc);

        // Root A (pid 10): own CPU 5%, child A1 (pid 11) own CPU 50% => subtree CPU 55%.
        // Root B (pid 20): own CPU 30%, no children => subtree CPU 30%.
        let make_snap = |ts: u64, mult: u64| with alloc = alloc {
            let mut procs = Vec::new();
            procs.push(make_proc(10, 0, "alpha", "/a", 50_000_000 * mult, 0, 100, 0, 0, 1));
            procs.push(make_proc(11, 10, "worker", "/w", 500_000_000 * mult, 0, 500, 0, 0, 1));
            procs.push(make_proc(20, 0, "Beta", "/b", 300_000_000 * mult, 0, 300, 0, 0, 1));
            RawSnapshot {
                timestamp_ns: ts,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.0; 3],
                uptime_secs: 1,
            }
        };

        engine.ingest(make_snap(1_000_000_000, 1));
        engine.ingest(make_snap(2_000_000_000, 2));

        // Tree mode sorts roots by subtree CPU descending: A (55%) before B (30%).
        assert_eq!(engine.rows()[0].pid, 10);
        assert_eq!(engine.rows()[1].pid, 11);
        assert_eq!(engine.rows()[2].pid, 20);

        // Switch to flat mode: sorts by individual CPU descending: A1 (50%), B (30%), A (5%).
        engine.toggle_tree_mode();
        assert!(!engine.tree_mode());
        assert_eq!(engine.rows()[0].pid, 11);
        assert_eq!(engine.rows()[1].pid, 20);
        assert_eq!(engine.rows()[2].pid, 10);
        assert_eq!(engine.rows()[0].tree_prefix.as_str(), "");

        // Clicking Cpu again toggles ascending: A (5%), B (30%), A1 (50%).
        engine.set_sort(SortColumn::Cpu);
        assert!(engine.ascending());
        assert_eq!(engine.rows()[0].pid, 10);
        assert_eq!(engine.rows()[1].pid, 20);
        assert_eq!(engine.rows()[2].pid, 11);

        // Switching to Mem defaults descending: 11 (500), 20 (300), 10 (100).
        engine.set_sort(SortColumn::Mem);
        assert!(!engine.ascending());
        assert_eq!(engine.rows()[0].pid, 11);
        assert_eq!(engine.rows()[1].pid, 20);
        assert_eq!(engine.rows()[2].pid, 10);

        // Switching to Pid defaults ascending: 10, 11, 20.
        engine.set_sort(SortColumn::Pid);
        assert!(engine.ascending());
        assert_eq!(engine.rows()[0].pid, 10);
        assert_eq!(engine.rows()[1].pid, 11);
        assert_eq!(engine.rows()[2].pid, 20);

        // Switching to Name defaults ascending (case-insensitive): alpha, Beta, worker.
        engine.set_sort(SortColumn::Name);
        assert!(engine.ascending());
        assert_eq!(engine.rows()[0].pid, 10);
        assert_eq!(engine.rows()[1].pid, 20);
        assert_eq!(engine.rows()[2].pid, 11);

        // Verify SortColumn u8 conversions.
        for (i, col) in (0u8..).zip([
            SortColumn::Cpu,
            SortColumn::Gpu,
            SortColumn::Mem,
            SortColumn::Pid,
            SortColumn::Name,
        ]) {
            assert_eq!(col.as_u8(), i);
            assert_eq!(SortColumn::from_u8(i), col);
        }
        assert_eq!(SortColumn::from_u8(99), SortColumn::Name);
    }

    #[test]
    fn cyclic_ppid_graphs_are_broken_without_hanging_or_dropping_nodes() {
        let arena = Inline::<131_072>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();

        let mut engine = SysMonEngine::new_in(alloc);
        with alloc = alloc {
            let mut procs = Vec::new();
            // Self-cycle (pid == ppid) and 2-node cycle (2 -> 3 -> 2).
            procs.push(make_proc(1, 1, "self-loop", "/self", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(2, 3, "cycle-a", "/a", 0, 0, 20, 0, 0, 1));
            procs.push(make_proc(3, 2, "cycle-b", "/b", 0, 0, 30, 0, 0, 1));

            engine.ingest(RawSnapshot {
                timestamp_ns: 1_000_000_000,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.0; 3],
                uptime_secs: 0,
            });
        }

        assert_eq!(engine.rows().len(), 3);
    }

    fn make_proc_with_cwd(
        pid: u32,
        ppid: u32,
        name: &str,
        cwd: &str,
        exe_path: &str,
        cpu_time_ns: u64,
        gpu_time_ns: u64,
        mem_bytes: u64,
        threads: u32,
    ) -> RawProcess using alloc: Alloc<'_> {
        let mut p = make_proc(
            pid,
            ppid,
            name,
            exe_path,
            cpu_time_ns,
            gpu_time_ns,
            mem_bytes,
            0,
            0,
            threads,
        );
        p.cwd.push_str(cwd);
        p
    }

    #[test]
    fn path_is_within_and_relative_subpath_edge_cases() {
        // Exact match and trailing slashes.
        assert!(path_is_within("/Volumes/Projects/blaze", "/Volumes/Projects/blaze"));
        assert!(path_is_within("/Volumes/Projects/blaze/", "/Volumes/Projects/blaze"));
        assert!(path_is_within("/Volumes/Projects/blaze", "/Volumes/Projects/blaze/"));
        assert!(path_is_within("/Volumes/Projects/blaze///", "/Volumes/Projects/blaze//"));

        // Subfolders match.
        assert!(path_is_within("/Volumes/Projects/blaze/crates", "/Volumes/Projects/blaze"));
        assert!(path_is_within(
            "/Volumes/Projects/blaze/crates/blaze-shell/",
            "/Volumes/Projects/blaze/"
        ));

        // Prefix-collision siblings MUST NOT match!
        assert!(!path_is_within("/Volumes/Projects/blaze-2", "/Volumes/Projects/blaze"));
        assert!(!path_is_within(
            "/Volumes/Projects/blaze-2/crates",
            "/Volumes/Projects/blaze"
        ));
        assert!(!path_is_within(
            "/Volumes/Projects/blaze_extra",
            "/Volumes/Projects/blaze"
        ));

        // Empty inputs.
        assert!(!path_is_within("", "/Volumes/Projects/blaze"));
        assert!(!path_is_within("/Volumes/Projects/blaze", ""));
        assert!(!path_is_within("", ""));

        // Root folder "/".
        assert!(path_is_within("/", "/"));
        assert!(path_is_within("/Volumes/Projects/blaze", "/"));
        assert!(path_is_within("/tmp", "///"));
        assert!(!path_is_within("relative/path", "/"));

        // relative_subpath cases.
        assert_eq!(
            relative_subpath("/Volumes/Projects/blaze", "/Volumes/Projects/blaze"),
            "."
        );
        assert_eq!(
            relative_subpath("/Volumes/Projects/blaze/", "/Volumes/Projects/blaze"),
            "."
        );
        assert_eq!(
            relative_subpath(
                "/Volumes/Projects/blaze/crates/blaze-shell",
                "/Volumes/Projects/blaze"
            ),
            "crates/blaze-shell"
        );
        assert_eq!(
            relative_subpath(
                "/Volumes/Projects/blaze/crates/blaze-shell/",
                "/Volumes/Projects/blaze/"
            ),
            "crates/blaze-shell"
        );
        assert_eq!(relative_subpath("/tmp", "/Volumes/Projects/blaze"), "/tmp");
        assert_eq!(
            relative_subpath("/Volumes/Projects/blaze-2", "/Volumes/Projects/blaze"),
            "/Volumes/Projects/blaze-2"
        );
        assert_eq!(relative_subpath("/", "/"), ".");
        assert_eq!(relative_subpath("/tmp/work", "/"), "tmp/work");
        assert_eq!(relative_subpath("", "/Volumes/Projects/blaze"), "");
    }

    #[test]
    fn folder_processes_direct_subfolder_and_deep_descendant_inheritance() {
        let arena = Inline::<262_144>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();

        let mut engine = SysMonEngine::new_in(alloc);
        let folder = "/Volumes/Projects/blaze";

        // Hierarchy:
        // 1 (launchd, cwd="/")
        //  ├─ 100 (zsh, cwd="/Volumes/Projects/blaze") -> direct match, rel_dir="."
        //  │   └─ 101 (cargo, cwd="/Volumes/Projects/blaze/crates/blaze-shell") -> direct match, rel_dir="crates/blaze-shell"
        //  │       └─ 102 (rustc-wrapper, cwd="/var/folders/tmp") -> grandchild via_descendant=true, rel_dir="/var/folders/tmp"
        //  │           └─ 103 (rustc, cwd="/tmp") -> great-grandchild via_descendant=true, rel_dir="/tmp"
        //  ├─ 200 (other-shell, cwd="/Volumes/Projects/blaze-2") -> MUST NOT match!
        //  │   └─ 201 (other-child, cwd="/tmp") -> MUST NOT match!
        let make_snap = |ts: u64, mult: u64| with alloc = alloc {
            let mut procs = Vec::new();
            let mut p_launchd = make_proc_with_cwd(1, 0, "launchd", "/", "/sbin/launchd", 0, 0, 100, 1);
            p_launchd.start_time_secs = 1_700_000_000;
            procs.push(p_launchd);
            let mut p_zsh = make_proc_with_cwd(
                100,
                1,
                "zsh",
                "/Volumes/Projects/blaze",
                "/bin/zsh",
                10_000_000 * mult,
                0,
                200,
                1,
            );
            p_zsh.start_time_secs = 1_700_000_100;
            procs.push(p_zsh);
            let mut p_cargo = make_proc_with_cwd(
                101,
                100,
                "cargo",
                "/Volumes/Projects/blaze/crates/blaze-shell",
                "/usr/bin/cargo",
                50_000_000 * mult,
                0,
                400,
                4,
            );
            p_cargo.start_time_secs = 1_700_000_350;
            procs.push(p_cargo);
            let mut p_wrapper = make_proc_with_cwd(
                102,
                101,
                "rustc-wrapper",
                "/var/folders/tmp",
                "/usr/bin/rustc-wrapper",
                20_000_000 * mult,
                0,
                300,
                2,
            );
            p_wrapper.start_time_secs = 1_700_000_400;
            procs.push(p_wrapper);
            let mut p_rustc = make_proc_with_cwd(
                103,
                102,
                "rustc",
                "/tmp",
                "/usr/bin/rustc",
                100_000_000 * mult,
                0,
                1000,
                8,
            );
            p_rustc.start_time_secs = 1_700_000_480;
            procs.push(p_rustc);
            procs.push(make_proc_with_cwd(
                200,
                1,
                "other-zsh",
                "/Volumes/Projects/blaze-2",
                "/bin/zsh",
                300_000_000 * mult,
                0,
                5000,
                1,
            ));
            procs.push(make_proc_with_cwd(
                201,
                200,
                "other-worker",
                "/tmp",
                "/usr/bin/worker",
                300_000_000 * mult,
                0,
                5000,
                1,
            ));
            RawSnapshot {
                timestamp_ns: ts,
                wall_time_secs: 1_700_000_500,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.0; 3],
                uptime_secs: 10,
            }
        };

        engine.ingest(make_snap(1_000_000_000, 1));
        engine.ingest(make_snap(2_000_000_000, 2));

        // ProcessRow carries cwd and start_time_secs in both tree and flat modes.
        let zsh_row = engine.rows().iter().find(|r| r.pid == 100).unwrap();
        assert_eq!(zsh_row.cwd.as_str(), "/Volumes/Projects/blaze");
        assert_eq!(zsh_row.start_time_secs, 1_700_000_100);
        engine.toggle_tree_mode();
        let cargo_row = engine.rows().iter().find(|r| r.pid == 101).unwrap();
        assert_eq!(cargo_row.cwd.as_str(), "/Volumes/Projects/blaze/crates/blaze-shell");
        assert_eq!(cargo_row.start_time_secs, 1_700_000_350);

        let summary = with alloc = alloc { engine.folder_processes_in(folder, 9999, &[]) };
        assert_eq!(summary.folder.as_str(), folder);
        assert_eq!(summary.entries.len(), 4);

        // Ordered hottest-first: 103 (10%), 101 (5%), 102 (2%), 100 (1%).
        assert_eq!(summary.entries[0].pid, 103);
        assert!(summary.entries[0].via_descendant);
        assert_eq!(summary.entries[0].rel_dir.as_str(), "/tmp");
        assert_eq!(summary.entries[0].cwd.as_str(), "/tmp");
        assert_eq!(summary.entries[0].uptime_secs, 20);
        assert_eq!(summary.entries[0].parent_name.as_str(), "rustc-wrapper");

        assert_eq!(summary.entries[1].pid, 101);
        assert!(!summary.entries[1].via_descendant);
        assert_eq!(summary.entries[1].rel_dir.as_str(), "crates/blaze-shell");
        assert_eq!(summary.entries[1].uptime_secs, 150);
        assert_eq!(summary.entries[1].parent_name.as_str(), "zsh");

        assert_eq!(summary.entries[2].pid, 102);
        assert!(summary.entries[2].via_descendant);
        assert_eq!(summary.entries[2].rel_dir.as_str(), "/var/folders/tmp");
        assert_eq!(summary.entries[2].uptime_secs, 100);
        assert_eq!(summary.entries[2].parent_name.as_str(), "cargo");

        assert_eq!(summary.entries[3].pid, 100);
        assert!(!summary.entries[3].via_descendant);
        assert_eq!(summary.entries[3].rel_dir.as_str(), ".");
        assert_eq!(summary.entries[3].uptime_secs, 400);
        assert_eq!(summary.entries[3].parent_name.as_str(), "launchd");

        assert_eq!(summary.primary_name.as_str(), "rustc");
        assert_eq!(summary.total_mem_bytes, 200 + 400 + 300 + 1000);
        assert!((summary.total_cpu_pct - 18.0).abs() < 1e-3);
        assert!(!summary.is_hot);
        summary.drop_with(alloc);
    }

    #[test]
    fn folder_processes_shell_pane_attribution_and_alt_screen_propagation() {
        let arena = Inline::<262_144>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();

        let mut engine = SysMonEngine::new_in(alloc);
        let folder = "/Volumes/Projects/blaze";
        let own_pid = 50;

        let pane1 = ShellPanePid {
            pid: 501,
            pane_id: 1001,
            block_id: 2001,
            pane_number: 1,
            is_alt_screen: true,
        };
        let pane2 = ShellPanePid {
            pid: 502,
            pane_id: 1002,
            block_id: 2002,
            pane_number: 2,
            is_alt_screen: false,
        };
        // Pane 3 belongs to a DIFFERENT folder and must not bleed into `folder`.
        let pane3 = ShellPanePid {
            pid: 503,
            pane_id: 1003,
            block_id: 2003,
            pane_number: 3,
            is_alt_screen: true,
        };

        let make_snap = |ts: u64, mult: u64| with alloc = alloc {
            let mut procs = Vec::new();
            // Host blaze-shell process itself (must be excluded by own_pid and stop ancestor walk).
            procs.push(make_proc_with_cwd(
                own_pid,
                1,
                "blaze-shell",
                folder,
                "/Applications/BlazeShell.app/Contents/MacOS/blaze-shell",
                100_000_000 * mult,
                0,
                9000,
                12,
            ));
            // Pane 1 (alt screen, e.g. claude) in folder -> child -> grandchild.
            procs.push(make_proc_with_cwd(
                501,
                own_pid,
                "zsh",
                folder,
                "/bin/zsh",
                10_000_000 * mult,
                0,
                100,
                1,
            ));
            procs.push(make_proc_with_cwd(
                511,
                501,
                "claude",
                folder,
                "/usr/local/bin/claude",
                60_000_000 * mult,
                0,
                800,
                4,
            ));
            procs.push(make_proc_with_cwd(
                521,
                511,
                "node-worker",
                "/tmp",
                "/usr/local/bin/node",
                40_000_000 * mult,
                0,
                500,
                2,
            ));
            // Pane 2 (normal screen) -> cargo -> rustc-wrapper -> rustc (great-grandchild).
            procs.push(make_proc_with_cwd(
                502,
                own_pid,
                "zsh",
                "/Volumes/Projects/blaze/crates",
                "/bin/zsh",
                10_000_000 * mult,
                0,
                100,
                1,
            ));
            procs.push(make_proc_with_cwd(
                512,
                502,
                "cargo",
                "/Volumes/Projects/blaze/crates",
                "/usr/bin/cargo",
                30_000_000 * mult,
                0,
                400,
                4,
            ));
            procs.push(make_proc_with_cwd(
                522,
                512,
                "rustc-wrapper",
                "/tmp",
                "/usr/bin/rustc-wrapper",
                20_000_000 * mult,
                0,
                300,
                2,
            ));
            procs.push(make_proc_with_cwd(
                532,
                522,
                "rustc",
                "/tmp",
                "/usr/bin/rustc",
                300_000_000 * mult,
                0,
                2000,
                8,
            ));
            // Pane 3 in a different folder, child of own_pid (must NOT inherit own_pid's cwd!).
            procs.push(make_proc_with_cwd(
                503,
                own_pid,
                "zsh",
                "/Volumes/Projects/other",
                "/bin/zsh",
                500_000_000 * mult,
                0,
                1000,
                1,
            ));
            procs.push(make_proc_with_cwd(
                513,
                503,
                "vim",
                "/tmp",
                "/usr/bin/vim",
                500_000_000 * mult,
                0,
                1000,
                1,
            ));
            RawSnapshot {
                timestamp_ns: ts,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.0; 3],
                uptime_secs: 10,
            }
        };

        engine.ingest(make_snap(1_000_000_000, 1));
        engine.ingest(make_snap(2_000_000_000, 2));

        let summary = with alloc = alloc { engine.folder_processes_in(folder, own_pid, &[pane1, pane2, pane3]) };

        // own_pid (50) and Pane 3 (503, 513) must be excluded.
        assert!(summary.entries.iter().all(|e| e.pid != own_pid));
        assert!(summary.entries.iter().all(|e| e.pid != 503 && e.pid != 513));
        assert_eq!(summary.entries.len(), 7);

        // Hottest entry is great-grandchild `rustc` (30% CPU, is_hot=true, Pane 2).
        assert_eq!(summary.entries[0].pid, 532);
        assert!(summary.entries[0].is_hot);
        assert!(summary.entries[0].via_descendant);
        assert_eq!(summary.entries[0].shell_pane, Some(pane2));
        assert_eq!(summary.primary_name.as_str(), "rustc");

        // Pane 1's grandchild `node-worker` inherits Pane 1 with `is_alt_screen = true`.
        let node_worker = summary.entries.iter().find(|e| e.pid == 521).unwrap();
        assert!(node_worker.via_descendant);
        assert_eq!(node_worker.shell_pane, Some(pane1));
        assert!(node_worker.shell_pane.unwrap().is_alt_screen);

        // Pane 1 root itself also carries `Some(pane1)`.
        let pane1_root = summary.entries.iter().find(|e| e.pid == 501).unwrap();
        assert!(!pane1_root.via_descendant);
        assert_eq!(pane1_root.shell_pane, Some(pane1));
        summary.drop_with(alloc);
    }

    #[test]
    fn folder_processes_hot_thresholds_cumulative_hot_and_ordering() {
        let arena = Inline::<262_144>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();

        let folder = "/Volumes/Projects/blaze";

        // Case 1: Cumulative hot folder (no single process >= 25% CPU or >= 15% GPU,
        //         but 3 processes at 10% CPU each => total_cpu_pct = 30% >= 25%!).
        let mut engine = SysMonEngine::new_in(alloc);
        let make_cum_snap = |ts: u64, mult: u64| with alloc = alloc {
            let mut procs = Vec::new();
            procs.push(make_proc_with_cwd(10, 1, "w1", folder, "/bin/w1", 100_000_000 * mult, 0, 100, 1));
            procs.push(make_proc_with_cwd(11, 1, "w2", folder, "/bin/w2", 100_000_000 * mult, 0, 500, 1));
            procs.push(make_proc_with_cwd(12, 1, "w3", folder, "/bin/w3", 100_000_000 * mult, 0, 500, 1));
            RawSnapshot {
                timestamp_ns: ts,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.0; 3],
                uptime_secs: 1,
            }
        };
        engine.ingest(make_cum_snap(1_000_000_000, 1));
        engine.ingest(make_cum_snap(2_000_000_000, 2));

        let cum = with alloc = alloc { engine.folder_processes_in(folder, 999, &[]) };
        assert_eq!(cum.entries.len(), 3);
        assert!(cum.entries.iter().all(|e| !e.is_hot));
        assert!((cum.total_cpu_pct - 30.0).abs() < 1e-3);
        assert!(cum.is_hot);
        // Same CPU+GPU (10%): tie-break by mem desc (500 before 100), then pid asc (11 before 12).
        assert_eq!(cum.entries[0].pid, 11);
        assert_eq!(cum.entries[1].pid, 12);
        assert_eq!(cum.entries[2].pid, 10);

        // Case 2: GPU-hot process (0% CPU, 15% GPU => is_hot = true) MUST rank ahead of
        //         non-hot process with higher CPU+GPU sum (20% CPU + 0% GPU = 20% > 15%)!
        let mut engine2 = SysMonEngine::new_in(alloc);
        let make_hot_order_snap = |ts: u64, mult: u64| with alloc = alloc {
            let mut procs = Vec::new();
            // Warm CPU process: 20% CPU, 0% GPU -> NOT hot.
            procs.push(make_proc_with_cwd(20, 1, "warm-cpu", folder, "/bin/a", 200_000_000 * mult, 0, 9000, 1));
            // Hot GPU process: 0% CPU, 15% GPU -> HOT (gpu >= 15.0).
            procs.push(make_proc_with_cwd(21, 1, "gpu-shader", folder, "/bin/b", 0, 150_000_000 * mult, 100, 1));
            // Hot CPU process: 25% CPU, 0% GPU -> HOT (cpu >= 25.0).
            procs.push(make_proc_with_cwd(22, 1, "hot-cpu", folder, "/bin/c", 250_000_000 * mult, 0, 100, 1));
            RawSnapshot {
                timestamp_ns: ts,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.0; 3],
                uptime_secs: 1,
            }
        };
        engine2.ingest(make_hot_order_snap(1_000_000_000, 1));
        engine2.ingest(make_hot_order_snap(2_000_000_000, 2));

        let ordered = with alloc = alloc { engine2.folder_processes_in(folder, 999, &[]) };
        assert!(ordered.is_hot);
        assert_eq!(ordered.entries.len(), 3);
        // Hot entries first: hot-cpu (25%) > gpu-shader (15%), then non-hot warm-cpu (20%).
        assert_eq!(ordered.entries[0].pid, 22);
        assert!(ordered.entries[0].is_hot);
        assert_eq!(ordered.entries[1].pid, 21);
        assert!(ordered.entries[1].is_hot);
        assert_eq!(ordered.entries[2].pid, 20);
        assert!(!ordered.entries[2].is_hot);
        assert_eq!(ordered.primary_name.as_str(), "hot-cpu");

        // Empty folder returns empty summary safely.
        let empty = with alloc = alloc { engine2.folder_processes_in("", 999, &[]) };
        assert!(empty.entries.is_empty());
        assert!(!empty.is_hot);
        assert_eq!(empty.primary_name.as_str(), "");
        empty.drop_with(alloc);
        ordered.drop_with(alloc);
        cum.drop_with(alloc);
    }

    #[test]
    fn folder_processes_uptime_and_parent_name_edge_cases() {
        let arena = Inline::<262_144>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();

        let folder = "/Volumes/Projects/blaze";
        let mut engine = SysMonEngine::new_in(alloc);

        // Case 1: wall_time_secs > 0 with normal, zero, future start times, and missing parent.
        with alloc = alloc {
            let mut procs = Vec::new();
            let mut normal = make_proc_with_cwd(10, 9999, "orphan", folder, "/bin/orphan", 0, 0, 100, 1);
            normal.start_time_secs = 1_000;
            procs.push(normal);

            let mut zero_start = make_proc_with_cwd(11, 10, "zero-start", folder, "/bin/z", 0, 0, 100, 1);
            zero_start.start_time_secs = 0;
            procs.push(zero_start);

            let mut future_start = make_proc_with_cwd(12, 10, "future-start", folder, "/bin/f", 0, 0, 100, 1);
            future_start.start_time_secs = 5_000;
            procs.push(future_start);

            engine.ingest(RawSnapshot {
                timestamp_ns: 1_000_000_000,
                wall_time_secs: 1_250,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.0; 3],
                uptime_secs: 1,
            });
        }

        let summary = with alloc = alloc { engine.folder_processes_in(folder, 999, &[]) };
        assert_eq!(summary.entries.len(), 3);

        let e10 = summary.entries.iter().find(|e| e.pid == 10).unwrap();
        assert_eq!(e10.uptime_secs, 250);
        assert_eq!(e10.parent_name.as_str(), "");

        let e11 = summary.entries.iter().find(|e| e.pid == 11).unwrap();
        assert_eq!(e11.uptime_secs, 0);
        assert_eq!(e11.parent_name.as_str(), "orphan");

        let e12 = summary.entries.iter().find(|e| e.pid == 12).unwrap();
        assert_eq!(e12.uptime_secs, 0);
        assert_eq!(e12.parent_name.as_str(), "orphan");

        // Case 2: wall_time_secs == 0 yields uptime_secs == 0 even when start_time_secs > 0.
        with alloc = alloc {
            let mut procs2 = Vec::new();
            let mut p = make_proc_with_cwd(20, 0, "solo", folder, "/bin/solo", 0, 0, 100, 1);
            p.start_time_secs = 1_000;
            procs2.push(p);

            engine.ingest(RawSnapshot {
                timestamp_ns: 2_000_000_000,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs2,
                load_avg: [0.0; 3],
                uptime_secs: 2,
            });
        }

        let summary2 = with alloc = alloc { engine.folder_processes_in(folder, 999, &[]) };
        assert_eq!(summary2.entries.len(), 1);
        assert_eq!(summary2.entries[0].uptime_secs, 0);
        assert_eq!(summary2.entries[0].parent_name.as_str(), "");
        summary2.drop_with(alloc);
        summary.drop_with(alloc);
    }

    #[test]
    fn tree_subtree_rollups_sum_cpu_gpu_mem_disk_and_threads() {
        let arena = Inline::<262_144>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();
        let mut engine = SysMonEngine::new_in(alloc);

        let snap = |ts_ns: u64, tick: u64| with alloc = alloc {
            let mut procs = Vec::new();
            let mut p1 = make_proc_with_cwd(100, 1, "app", "/", "/Applications/App.app/Contents/MacOS/App", 100_000_000 * tick, 0, 1_000, 4);
            p1.disk_read_bytes = 500 * tick;
            let mut p2 = make_proc_with_cwd(101, 100, "helper", "/", "/Applications/App.app/Contents/MacOS/Helper", 200_000_000 * tick, 50_000_000 * tick, 2_500, 6);
            p2.disk_write_bytes = 1_500 * tick;
            let mut p3 = make_proc_with_cwd(102, 101, "worker", "/", "/Applications/App.app/Contents/MacOS/Worker", 50_000_000 * tick, 100_000_000 * tick, 500, 3);
            p3.disk_read_bytes = 250 * tick;
            procs.push(p1);
            procs.push(p2);
            procs.push(p3);
            RawSnapshot {
                timestamp_ns: ts_ns,
                wall_time_secs: 1000 + tick,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.0; 3],
                uptime_secs: 10 + tick,
            }
        };

        engine.ingest(snap(1_000_000_000, 1));
        engine.ingest(snap(2_000_000_000, 2));

        let root = engine.rows().iter().find(|r| r.pid == 100).unwrap();
        assert!((root.subtree_cpu_pct - 35.0).abs() < 0.1, "got {}", root.subtree_cpu_pct);
        assert!((root.subtree_gpu_pct - 15.0).abs() < 0.1, "got {}", root.subtree_gpu_pct);
        assert_eq!(root.subtree_mem_bytes, 4_000);
        assert_eq!(root.subtree_disk_bps, 2_250);
        assert_eq!(root.subtree_threads, 13);

        let helper = engine.rows().iter().find(|r| r.pid == 101).unwrap();
        assert_eq!(helper.subtree_mem_bytes, 3_000);
        assert_eq!(helper.subtree_threads, 9);
        assert_eq!(helper.subtree_disk_bps, 1_750);
    }

    #[test]
    fn stale_snapshots_preserve_wrapping_process_counters() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        let snapshot = |timestamp_ns, value, writes| with alloc = alloc {
            let mut processes = Vec::new();
            processes.push(make_proc(u32::MAX, 8, "orphan", "", value, value, 1, value, writes, 1));
            RawSnapshot {
                timestamp_ns,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes,
                load_avg: [0.0; 3],
                uptime_secs: 0,
            }
        };
        {
            let mut engine = SysMonEngine::new_in(alloc);
            engine.ingest(snapshot(10, u64::MAX, 20));
            engine.ingest(snapshot(10, 200, 0));
            engine.ingest(snapshot(9, 500, 0));
            engine.ingest(snapshot(14, 1, 10));
            assert_eq!(engine.sample_count(), 2);
            assert_eq!(engine.cpu_history().len(), 2);
            assert!(matches!(engine.rows(), [r] if r.pid == u32::MAX && r.depth == 0
                && r.cpu_pct == 50.0 && r.gpu_pct == 50.0 && r.disk_bps == 500_000_000));
            engine.ingest(snapshot(15, u64::MAX, u64::MAX));
            assert!(matches!(engine.rows(), [r] if r.disk_bps == u64::MAX && r.cpu_pct.is_finite()));
        }
        counting.assert_empty();
    }

    #[test]
    fn pid_cycles_and_duplicate_totals_are_order_independent_for_unique_rows() {
        let arena = Inline::<131_072>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();
        let mut engine = SysMonEngine::new_in(alloc);
        for (timestamp_ns, ids) in [(1, [2, 3]), (2, [3, 2])] {
            with alloc = alloc {
                let mut processes = Vec::new();
                for pid in ids {
                    let parent = if pid == 2 { 3 } else { 2 };
                    processes.push(make_proc(pid, parent, "worker", "", 0, 0, 5, 0, 0, 1));
                }
                processes.push(make_proc(2, 2, "duplicate", "", 0, 0, u64::MAX, 0, 0, u32::MAX));
                engine.ingest(RawSnapshot {
                    timestamp_ns,
                    wall_time_secs: 0,
                    cores: Vec::new(),
                    mem: RawMemSample::default(),
                    gpu: RawGpuSample::empty(),
                    processes,
                    load_avg: [0.0; 3],
                    uptime_secs: 0,
                });
            }
            assert_eq!(engine.process_count(), 2);
            assert_eq!(engine.thread_count(), 2);
            assert!(matches!(engine.rows(), [root, child] if root.pid == 3
                && root.subtree_mem_bytes == 10 && child.pid == 2 && child.depth == 1));
        }
    }

    #[test]
    fn first_pid_supplies_the_baseline_until_an_empty_snapshot() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        let snapshot = |timestamp_ns, reads: &[u64]| with alloc = alloc {
            let mut processes = Vec::new();
            for &bytes in reads {
                processes.push(make_proc(7, 0, "worker", "", 0, 0, 0, bytes, 0, 1));
            }
            RawSnapshot {
                timestamp_ns,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes,
                load_avg: [0.0; 3],
                uptime_secs: 0,
            }
        };
        {
            let mut engine = SysMonEngine::new_in(alloc);
            engine.ingest(snapshot(0, &[10, 90]));
            engine.ingest(snapshot(1_000_000_000, &[100]));
            assert!(matches!(engine.rows(), [row] if row.disk_bps == 90));
            engine.ingest(snapshot(2_000_000_000, &[]));
            assert!(engine.rows().is_empty());
            engine.ingest(snapshot(3_000_000_000, &[130]));
            assert!(matches!(engine.rows(), [row] if row.disk_bps == 0));
        }
        counting.assert_empty();
    }

    #[test]
    fn nested_snapshot_owners_release_on_pause_replacement_and_rebuild() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = Erased::new(&counting);
        let alloc = erased.handle();
        let snapshot = |timestamp_ns| with alloc = alloc {
            let mut processes = Vec::new();
            processes.push(make_proc_with_cwd(
                1, 0, "app", "/work", "/Applications/Test.app/Contents/MacOS/app", 1, 0, 1, 1,
            ));
            RawSnapshot {
                timestamp_ns,
                wall_time_secs: 0,
                cores: Vec::from_slice(&[CoreTicks::default()]),
                mem: RawMemSample::default(),
                gpu: make_gpu("GPU", 0.0, 0.0, 0.0),
                processes,
                load_avg: [0.0; 3],
                uptime_secs: 0,
            }
        };
        {
            let mut engine = SysMonEngine::new_in(alloc);
            engine.ingest(snapshot(1));
            engine.toggle_pause();
            let live = counting.live_bytes();
            engine.ingest(snapshot(2));
            assert_eq!(counting.live_bytes(), live);
            engine.toggle_pause();
            engine.ingest(snapshot(3));
            engine.set_filter("app");
            engine.toggle_tree_mode();
            let summary = with alloc = alloc { engine.folder_processes_in("/work", 99, &[]) };
            assert_eq!(summary.entries.len(), 1);
            summary.drop_with(alloc);
        }
        counting.assert_empty();
    }

    #[test]
    fn deep_chains_bound_guide_storage_without_losing_depth() {
        let arena = Inline::<262_144>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();
        let mut engine = SysMonEngine::new_in(alloc);
        with alloc = alloc {
            let mut processes = Vec::with_capacity(68);
            for pid in 1..=68 {
                processes.push(make_proc(pid, pid - 1, "", "", 0, 0, 0, 0, 0, 0));
            }
            engine.ingest(RawSnapshot {
                timestamp_ns: 1,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes,
                load_avg: [0.0; 3],
                uptime_secs: 0,
            });
        }
        let leaf = engine.rows().last().unwrap();
        assert_eq!(leaf.depth, 67);
        assert_eq!(leaf.tree_prefix.chars().count(), 65 * 3);
        assert!(leaf.tree_prefix.ends_with("└─ "));
    }

    #[test]
    fn ancestor_mask_tracks_continuing_and_last_sibling_branches() {
        let arena = Inline::<262_144>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();
        let mut engine = SysMonEngine::new_in(alloc);
        engine.set_sort(SortColumn::Pid); // deterministic ascending PID order

        // Tree:
        // 1 (depth 0, last root)                             -> mask 0b00
        // ├─ 10 (depth 1, continuing)                        -> mask 0b00
        // │  ├─ 11 (depth 2, continuing; lvl0=1)             -> mask 0b01
        // │  │  ├─ 13 (depth 3, continuing; lvl0=1, lvl1=1)  -> mask 0b11
        // │  │  └─ 14 (depth 3, last;       lvl0=1, lvl1=1)  -> mask 0b11
        // │  └─ 12 (depth 2, last;       lvl0=1)             -> mask 0b01
        // │     └─ 15 (depth 3, last;    lvl0=1, lvl1=0)     -> mask 0b01
        // └─ 20 (depth 1, last)                              -> mask 0b00
        //    ├─ 21 (depth 2, continuing; lvl0=0)             -> mask 0b00
        //    │  └─ 23 (depth 3, last;    lvl0=0, lvl1=1)     -> mask 0b10
        //    └─ 22 (depth 2, last;       lvl0=0)             -> mask 0b00
        //       └─ 24 (depth 3, last;    lvl0=0, lvl1=0)     -> mask 0b00
        with alloc = alloc {
            let mut procs = Vec::new();
            procs.push(make_proc(1, 0, "root", "/sbin/launchd", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(10, 1, "a", "/bin/a", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(11, 10, "a1", "/bin/a1", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(13, 11, "a1a", "/bin/a1a", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(14, 11, "a1b", "/bin/a1b", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(12, 10, "a2", "/bin/a2", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(15, 12, "a2a", "/bin/a2a", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(20, 1, "b", "/bin/b", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(21, 20, "b1", "/bin/b1", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(23, 21, "b1a", "/bin/b1a", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(22, 20, "b2", "/bin/b2", 0, 0, 10, 0, 0, 1));
            procs.push(make_proc(24, 22, "b2a", "/bin/b2a", 0, 0, 10, 0, 0, 1));

            engine.ingest(RawSnapshot {
                timestamp_ns: 1_000_000_000,
                wall_time_secs: 0,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.0; 3],
                uptime_secs: 1,
            });
        }

        let expected: &[(u32, u16, bool, u64, &str)] = &[
            (1, 0, true, 0b00, ""),
            (10, 1, false, 0b00, "├─ "),
            (11, 2, false, 0b01, "│  ├─ "),
            (13, 3, false, 0b11, "│  │  ├─ "),
            (14, 3, true, 0b11, "│  │  └─ "),
            (12, 2, true, 0b01, "│  └─ "),
            (15, 3, true, 0b01, "│     └─ "),
            (20, 1, true, 0b00, "└─ "),
            (21, 2, false, 0b00, "   ├─ "),
            (23, 3, true, 0b10, "   │  └─ "),
            (22, 2, true, 0b00, "   └─ "),
            (24, 3, true, 0b00, "      └─ "),
        ];
        assert_eq!(engine.rows().len(), expected.len());
        for (row, &(pid, depth, is_last, mask, prefix)) in engine.rows().iter().zip(expected.iter()) {
            assert_eq!(row.pid, pid);
            assert_eq!(row.depth, depth, "pid {pid}");
            assert_eq!(row.is_last_sibling, is_last, "pid {pid}");
            assert_eq!(row.ancestor_mask, mask, "pid {pid}");
            assert_eq!(row.tree_prefix.as_str(), prefix, "pid {pid}");
        }

        // Flat mode always zeroes `ancestor_mask`.
        engine.toggle_tree_mode();
        assert!(engine.rows().iter().all(|r| r.ancestor_mask == 0));
    }

    #[test]
    fn folder_processes_origin_walks_through_login_to_host_app() {
        // 1. Unit checks for `app_display_name`.
        assert_eq!(app_display_name("/Applications/Ghostty.app"), "Ghostty");
        assert_eq!(app_display_name("/Applications/Ghostty.app/"), "Ghostty");
        assert_eq!(app_display_name("/Applications/Visual Studio Code.APP///"), "Visual Studio Code");
        assert_eq!(app_display_name("/System/Applications/Utilities/Terminal.app"), "Terminal");
        assert_eq!(app_display_name("Ghostty.app"), "Ghostty");
        assert_eq!(app_display_name("/usr/bin/zsh"), "zsh");
        assert_eq!(app_display_name(""), "");
        assert_eq!(app_display_name("/"), "");

        let arena = Inline::<262_144>::new();
        let erased = Erased::new(&arena);
        let alloc = erased.handle();
        let mut engine = SysMonEngine::new_in(alloc);
        let folder = "/Volumes/Projects/blaze";
        let own_pid = 900;

        let pane1 = ShellPanePid {
            pid: 901,
            pane_id: 1,
            block_id: 10,
            pane_number: 1,
            is_alt_screen: false,
        };

        with alloc = alloc {
            let mut procs = Vec::new();
            // launchd
            procs.push(make_proc_with_cwd(1, 0, "launchd", "/", "/sbin/launchd", 0, 0, 10, 1));

            // Case A: Finder.app -> Ghostty.app (ghostty) -> login -> nu (cwd = folder)
            // Must pick nearest `.app` (Ghostty, not Finder) and skip `login`.
            procs.push(make_proc_with_cwd(
                5,
                1,
                "Finder",
                "/",
                "/System/Library/CoreServices/Finder.app/Contents/MacOS/Finder",
                0,
                0,
                100,
                1,
            ));
            procs.push(make_proc_with_cwd(
                10,
                5,
                "ghostty",
                "/",
                "/Applications/Ghostty.app/Contents/MacOS/ghostty",
                0,
                0,
                200,
                4,
            ));
            procs.push(make_proc_with_cwd(11, 10, "login", "/", "/usr/bin/login", 0, 0, 50, 1));
            procs.push(make_proc_with_cwd(12, 11, "nu", folder, "/opt/homebrew/bin/nu", 0, 0, 300, 2));

            // Case B: Antigravity.app -> language_server -> zsh -> cargo (cwd = folder)
            procs.push(make_proc_with_cwd(
                20,
                1,
                "Antigravity",
                "/",
                "/Applications/Antigravity.app/Contents/MacOS/Antigravity",
                0,
                0,
                500,
                8,
            ));
            procs.push(make_proc_with_cwd(
                21,
                20,
                "language_server",
                "/",
                "/Applications/Antigravity.app/Contents/Resources/app/bin/language_server",
                0,
                0,
                400,
                6,
            ));
            procs.push(make_proc_with_cwd(22, 21, "zsh", folder, "/bin/zsh", 0, 0, 100, 1));
            procs.push(make_proc_with_cwd(23, 22, "cargo", folder, "/usr/bin/cargo", 0, 0, 800, 4));

            // Case C: tmux -> zsh -> rg (no `.app` ancestor)
            procs.push(make_proc_with_cwd(30, 1, "tmux", "/", "/opt/homebrew/bin/tmux", 0, 0, 80, 1));
            procs.push(make_proc_with_cwd(31, 30, "zsh", "/tmp", "/bin/zsh", 0, 0, 60, 1));
            procs.push(make_proc_with_cwd(32, 31, "rg", folder, "/opt/homebrew/bin/rg", 0, 0, 90, 2));

            // Case D: blaze-shell (own_pid, shell_pane = Some(pane1)) -> zsh -> claude
            procs.push(make_proc_with_cwd(
                own_pid,
                10,
                "blaze-shell",
                folder,
                "/Applications/BlazeShell.app/Contents/MacOS/blaze-shell",
                0,
                0,
                600,
                4,
            ));
            procs.push(make_proc_with_cwd(901, own_pid, "zsh", folder, "/bin/zsh", 0, 0, 70, 1));
            procs.push(make_proc_with_cwd(902, 901, "claude", folder, "/usr/local/bin/claude", 0, 0, 700, 4));

            engine.ingest(RawSnapshot {
                timestamp_ns: 1_000_000_000,
                wall_time_secs: 1_700_000_000,
                cores: Vec::new(),
                mem: RawMemSample::default(),
                gpu: RawGpuSample::empty(),
                processes: procs,
                load_avg: [0.0; 3],
                uptime_secs: 100,
            });
        }

        let summary = with alloc = alloc { engine.folder_processes_in(folder, own_pid, &[pane1]) };

        let nu = summary.entries.iter().find(|e| e.pid == 12).unwrap();
        assert_eq!(nu.origin_app_name.as_str(), "Ghostty");
        assert_eq!(
            nu.origin_app_bundle_path.as_ref().map(|s| s.as_str()),
            Some("/Applications/Ghostty.app")
        );
        assert_eq!(nu.origin_chain.as_str(), "Ghostty");

        let cargo = summary.entries.iter().find(|e| e.pid == 23).unwrap();
        assert_eq!(cargo.origin_app_name.as_str(), "Antigravity");
        assert_eq!(
            cargo.origin_app_bundle_path.as_ref().map(|s| s.as_str()),
            Some("/Applications/Antigravity.app")
        );
        assert_eq!(cargo.origin_chain.as_str(), "Antigravity › language_server › zsh");

        let rg = summary.entries.iter().find(|e| e.pid == 32).unwrap();
        assert_eq!(rg.origin_app_name.as_str(), "zsh");
        assert!(rg.origin_app_bundle_path.is_none());
        assert_eq!(rg.origin_chain.as_str(), "tmux › zsh");

        let claude = summary.entries.iter().find(|e| e.pid == 902).unwrap();
        assert_eq!(claude.shell_pane, Some(pane1));
        assert_eq!(claude.origin_app_name.as_str(), "blaze-shell");
        assert_eq!(
            claude.origin_app_bundle_path.as_ref().map(|s| s.as_str()),
            Some("/Applications/BlazeShell.app")
        );
        assert_eq!(claude.origin_chain.as_str(), "blaze-shell › zsh");
        summary.drop_with(alloc);
    }
}
