//! Pure safe `#![no_std]` client state machine over `blaze-ecs` (`World`, `Parent` hierarchy,
//! `using alloc: Alloc<'a>`).
//!
//! Emits minimal JSON DOM patch arrays so `site/static/blaze_shim.js` stays under ~110 lines
//! with zero business logic, zero TS, and zero frameworks.

#![forbid(unsafe_code)]

use core::fmt::{self, Write as _};

use blaze_ecs::guarded::{Guarded, GuardedIn, guard, guard_in};
use blaze_ecs::{EcsError, Entity, World};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, FixedString, String as OwnString};

const INSTALL_UNIX: &str = "curl -fsSL https://ix.dev/blaze | sh";
const INSTALL_WIN: &str = "irm https://ix.dev/blaze/install.ps1 | iex";
const SCALE_MS: u64 = 22_810;

/// Event opcodes sent across the WASM C-ABI boundary from `site/static/blaze_shim.js`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EventKind {
    SelectOs = 1,
    CopyInstall = 2,
    PickProject = 3,
    ToggleRun = 4,
    ToggleSidebar = 5,
    ToggleDrawer = 6,
    PathCursorMove = 7,
    ShowTooltip = 8,
    HideTooltip = 9,
}

impl EventKind {
    pub const fn from_code(code: u32) -> Option<Self> {
        match code {
            1 => Some(Self::SelectOs),
            2 => Some(Self::CopyInstall),
            3 => Some(Self::PickProject),
            4 => Some(Self::ToggleRun),
            5 => Some(Self::ToggleSidebar),
            6 => Some(Self::ToggleDrawer),
            7 => Some(Self::PathCursorMove),
            8 => Some(Self::ShowTooltip),
            9 => Some(Self::HideTooltip),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OsKind {
    Unix,
    Windows,
}

/// ECS component stored on each scoreboard project entity inside `blaze_ecs::World`.
#[derive(Clone, Copy, Debug)]
struct ProjectRow {
    label: &'static str,
    cargo_ms: u32,
    blaze_ms: u32,
}

/// ECS singleton component holding interactive client UI state.
#[derive(Clone, Copy, Debug)]
struct UiState {
    os: OsKind,
    sidebar_shut: bool,
    drawer_open: bool,
    path_cursor: u8,
    selected_idx: usize,
    running: bool,
    run_start_ms: u32,
    need_start_stamp: bool,
}

struct SearchDoc<'a> {
    url: OwnString<Alloc<'a>>,
    title: OwnString<Alloc<'a>>,
    heading: OwnString<Alloc<'a>>,
    body: OwnString<Alloc<'a>>,
}

#[derive(Debug)]
pub enum SearchError {
    InvalidIndex,
    Capacity(AllocFailure),
}

#[derive(Debug)]
pub enum PatchError {
    Ecs(EcsError),
    Capacity(AllocFailure),
    Format(fmt::Error),
}

impl From<EcsError> for PatchError {
    fn from(error: EcsError) -> Self {
        Self::Ecs(error)
    }
}

impl From<AllocFailure> for PatchError {
    fn from(error: AllocFailure) -> Self {
        Self::Capacity(error)
    }
}

impl From<fmt::Error> for PatchError {
    fn from(error: fmt::Error) -> Self {
        Self::Format(error)
    }
}

/// Live client-side state backed by `blaze_ecs::World`.
pub struct SiteClient<'a> {
    world: GuardedIn<'a, World<'a>>,
    ui_ent: Entity,
    rows: [Entity; 6],
    // The guard retains the client allocator shared with the ECS world.
    search_docs: Guarded<'a, Vec<SearchDoc<'a>>>,
}

impl<'a> SiteClient<'a> {
    pub fn new(alloc: Alloc<'a>) -> Result<Self, EcsError> {
        with alloc = alloc {
            // Every fallible setup step must release the world before the arena goes away.
            let mut world = guard_in(World::new()?, alloc);
            let w = &mut world.0;
            let _ = w.register_copy::<ProjectRow>()?;
            let _ = w.register_copy::<UiState>()?;

            let board = w.spawn_named("scoreboard")?;
            let ui_ent = w.spawn_named("ui_state")?;
            w.set(
                ui_ent,
                UiState {
                    os: OsKind::Unix,
                    sidebar_shut: false,
                    drawer_open: false,
                    path_cursor: 0,
                    selected_idx: 5, // ripgrep
                    running: false,
                    run_start_ms: 0,
                    need_start_stamp: false,
                },
            )?;

            let specs = [
                ProjectRow { label: "bevy", cargo_ms: 22_810, blaze_ms: 884 },
                ProjectRow { label: "bun", cargo_ms: 10_630, blaze_ms: 486 },
                ProjectRow { label: "helix", cargo_ms: 6_840, blaze_ms: 82 },
                ProjectRow { label: "nushell", cargo_ms: 7_200, blaze_ms: 323 },
                ProjectRow { label: "just", cargo_ms: 1_510, blaze_ms: 43 },
                ProjectRow { label: "ripgrep", cargo_ms: 1_180, blaze_ms: 62 },
            ];
            let mut rows = [Entity::NULL; 6];
            for (slot, row) in rows.iter_mut().zip(specs) {
                let e = w.spawn()?;
                w.set_parent(e, board)?;
                w.set(e, row)?;
                *slot = e;
            }

            Ok(Self {
                world,
                ui_ent,
                rows,
                search_docs: guard(Vec::new(), alloc),
            })
        }
    }

    /// Ingest `search.json` array (`[{"u":"...","t":"...","h":"...","x":"..."}, ...]`).
    /// Publish only a complete index. On malformed input, retain the previous one.
    pub fn load_search_json(&mut self, json: &str) -> Result<(), SearchError> {
        let mut rest = json.trim_matches(json_space).strip_prefix('[').ok_or(SearchError::InvalidIndex)?;
        let alloc = self.search_docs.1;
        let mut docs = guard(Vec::new(), alloc);
        if rest.trim_start_matches(json_space) != "]" {
            loop {
                let doc = read_search_doc(&mut rest, alloc)?;
                if !doc.url.is_empty() && !doc.title.is_empty() {
                    with alloc = alloc {
                        docs.0.try_push(doc).map_err(|err| SearchError::Capacity(err.why))?;
                    }
                }
                rest = rest.trim_start_matches(json_space);
                if rest == "]" {
                    break;
                }
                rest = rest.strip_prefix(',').ok_or(SearchError::InvalidIndex)?;
            }
        }
        self.search_docs = docs;
        Ok(())
    }

    /// Rank docs/RFC search results for `query` and emit ready-to-mount `<li>` HTML into `out`.
    pub fn query_search_html(&self, query: &str, out: &mut OwnString<Alloc<'a>>) -> Result<(), AllocFailure> {
        let q = query.trim();
        if q.is_empty() {
            return Ok(());
        }
        // Clone the iterator per document. A vector of slices can exceed the
        // arena's largest size class even for a valid host input buffer.
        let terms = q.split_whitespace();

        // Native callers can pass queries larger than the WASM arena's buffer limit.
        let alloc = self.search_docs.1;
        let mut scored = guard(Vec::new(), alloc);
        for (idx, doc) in self.search_docs.0.as_slice().iter().enumerate() {
            let mut score = 0u64;
            let mut matched_all = true;
            for term in terms.clone() {
                let in_t = contains_ascii_icase(doc.title.as_str(), term);
                let in_h = contains_ascii_icase(doc.heading.as_str(), term);
                let in_b = contains_ascii_icase(doc.body.as_str(), term);
                if !in_t && !in_h && !in_b {
                    matched_all = false;
                    break;
                }
                if in_t {
                    score = score.saturating_add(8);
                }
                if in_h {
                    score = score.saturating_add(4);
                }
                if in_b {
                    score = score.saturating_add(1);
                }
            }
            if matched_all {
                with alloc = alloc {
                    scored.0.try_push((score, idx)).map_err(|err| err.why)?;
                }
            }
        }

        let scored = scored.0.as_mut_slice();
        scored.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        if scored.is_empty() {
            return out.try_push_str("<li class=\"none\">No matching pages.</li>");
        }
        for &(_, doc_idx) in scored.iter().take(12) {
            let Some(doc) = self.search_docs.0.as_slice().get(doc_idx) else { break };
            out.try_push_str("<li><a href=\"")?;
            push_html_esc(out, crate::href::safe_href(doc.url.as_str()))?;
            out.try_push_str("\"><span class=\"t\">")?;
            push_html_esc(out, doc.title.as_str())?;
            if !doc.heading.is_empty() {
                out.try_push_str(" &middot; ")?;
                push_html_esc(out, doc.heading.as_str())?;
            }
            out.try_push_str("</span><span class=\"p\">")?;
            let body = doc.body.as_str();
            let end = body.len().min(120);
            let preview = (end.saturating_sub(3)..=end).rev().find_map(|i| body.get(..i));
            push_html_esc(out, preview.unwrap_or(body))?;
            out.try_push_str("</span></a></li>")?;
        }
        Ok(())
    }

    /// Process a UI event from the DOM shim and emit a JSON array of DOM patches into `out`.
    pub fn dispatch(&mut self, kind: EventKind, arg: &str, out: &mut OwnString<Alloc<'a>>) -> Result<(), PatchError> {
        let Some(&cur_ui) = self.world.0.get::<UiState>(self.ui_ent)? else {
            out.try_push_str("[]")?;
            return Ok(());
        };
        let mut next_ui = cur_ui;
        out.try_push('[')?;

        match kind {
            EventKind::SelectOs => {
                let (os, cmd, prompt) = if arg == "windows" {
                    (OsKind::Windows, INSTALL_WIN, "> ")
                } else {
                    (OsKind::Unix, INSTALL_UNIX, "$ ")
                };
                next_ui.os = os;
                push_patch(out, "os", if os == OsKind::Windows { "windows" } else { "unix" }, cmd, prompt)?;
            }
            EventKind::CopyInstall => {
                let text = if !arg.is_empty() {
                    arg
                } else if cur_ui.os == OsKind::Windows {
                    INSTALL_WIN
                } else {
                    INSTALL_UNIX
                };
                push_patch(out, "copy", text, "", "")?;
            }
            EventKind::PickProject => {
                for (i, &ent) in self.rows.iter().enumerate() {
                    if let Some(row) = self.world.0.get::<ProjectRow>(ent)? {
                        if row.label == arg {
                            next_ui.selected_idx = i;
                            next_ui.running = true;
                            next_ui.need_start_stamp = true;
                            push_patch(out, "pick", row.label, "running", "")?;
                            break;
                        }
                    }
                }
            }
            EventKind::ToggleRun => {
                next_ui.running = !cur_ui.running;
                next_ui.need_start_stamp = next_ui.running;
                let Some(&ent) = self.rows.get(next_ui.selected_idx) else {
                    out.try_push(']')?;
                    return Ok(());
                };
                if let Some(r) = self.world.0.get::<ProjectRow>(ent)? {
                    push_patch(
                        out,
                        "pick",
                        r.label,
                        if next_ui.running { "running" } else { "idle" },
                        "",
                    )?;
                }
            }
            EventKind::ToggleSidebar => {
                next_ui.sidebar_shut = !cur_ui.sidebar_shut;
                push_patch(
                    out,
                    "sidebar",
                    if next_ui.sidebar_shut { "shut" } else { "open" },
                    "",
                    "",
                )?;
            }
            EventKind::ToggleDrawer => {
                next_ui.drawer_open = if arg == "close" {
                    false
                } else if arg == "open" {
                    true
                } else {
                    !cur_ui.drawer_open
                };
                push_patch(
                    out,
                    "drawer",
                    if next_ui.drawer_open { "open" } else { "closed" },
                    "",
                    "",
                )?;
            }
            EventKind::PathCursorMove => {
                // Either direction switches between the two paths.
                next_ui.path_cursor = (cur_ui.path_cursor ^ 1) & 1;
                let idx_str = if next_ui.path_cursor == 0 { "0" } else { "1" };
                push_patch(out, "path_cursor", idx_str, "", "")?;
            }
            EventKind::ShowTooltip => {
                let text = if arg == "note-1" {
                    "Not instant. Really f****ng fast."
                } else {
                    arg
                };
                push_patch(out, "tip", "show", text, "")?;
            }
            EventKind::HideTooltip => {
                push_patch(out, "tip", "hide", "", "")?;
            }
        }

        out.try_push(']')?;
        let alloc = self.search_docs.1;
        with alloc = alloc {
            self.world.0.set(self.ui_ent, next_ui)?;
        }
        Ok(())
    }

    /// Advance scoreboard animation at `now_ms`. Returns `Ok(true)` while animation should continue.
    pub fn tick(&mut self, now_ms: u32, out: &mut OwnString<Alloc<'a>>) -> Result<bool, PatchError> {
        let Some(&cur_ui) = self.world.0.get::<UiState>(self.ui_ent)? else {
            out.try_push_str("[]")?;
            return Ok(false);
        };
        if !cur_ui.running {
            out.try_push_str("[]")?;
            return Ok(false);
        }
        let mut ui = cur_ui;
        if ui.need_start_stamp {
            ui.run_start_ms = now_ms;
            ui.need_start_stamp = false;
        }
        let elapsed = now_ms.saturating_sub(ui.run_start_ms);
        let Some(&ent) = self.rows.get(ui.selected_idx) else {
            out.try_push_str("[]")?;
            return Ok(false);
        };
        let Some(&row) = self.world.0.get::<ProjectRow>(ent)? else {
            out.try_push_str("[]")?;
            return Ok(false);
        };
        let cargo_cur = elapsed.min(row.cargo_ms);
        let blaze_cur = elapsed.min(row.blaze_ms);
        // Both elapsed times are u32, so scaling by 10,000 fits u64.
        let cargo_bp = ((u64::from(cargo_cur).strict_mul(10_000)) / SCALE_MS).max(50);
        let blaze_bp = ((u64::from(blaze_cur).strict_mul(10_000)) / SCALE_MS).max(50);
        let done = elapsed >= row.cargo_ms;
        if done {
            ui.running = false;
        }
        let Some(current) = self.world.0.get_mut::<UiState>(self.ui_ent)? else {
            out.try_push_str("[]")?;
            return Ok(false);
        };
        // Stage the bounded patch so neither formatting nor output growth advances
        // the replay on failure. Labels are drawn from the six static projects.
        let mut patch = FixedString::<256>::new();
        write!(
            patch,
            "[{{\"op\":\"bars\",\"target\":\"{}\",\"cargoPct\":\"{}.{:02}%\",\"blazePct\":\"{}.{:02}%\",\"cargoText\":\"",
            row.label,
            cargo_bp / 100,
            cargo_bp % 100,
            blaze_bp / 100,
            blaze_bp % 100,
        )?;
        fmt_ms_u32(&mut patch, cargo_cur)?;
        patch.write_str("\",\"blazeText\":\"")?;
        fmt_ms_u32(&mut patch, blaze_cur)?;
        patch.write_str(if done { "\",\"done\":true}]" } else { "\",\"done\":false}]" })?;
        out.try_push_str(patch.as_str())?;
        *current = ui;
        Ok(!done)
    }
}

fn push_patch<'a>(
    out: &mut OwnString<Alloc<'a>>,
    op: &str,
    a: &str,
    b: &str,
    c: &str,
) -> Result<(), PatchError> {
    out.try_push_str("{\"op\":\"")?;
    push_json_esc(out, op)?;
    out.try_push_str("\",\"a\":\"")?;
    push_json_esc(out, a)?;
    out.try_push_str("\",\"b\":\"")?;
    push_json_esc(out, b)?;
    out.try_push_str("\",\"c\":\"")?;
    push_json_esc(out, c)?;
    out.try_push_str("\"}")?;
    Ok(())
}

fn push_json_esc<'a>(out: &mut OwnString<Alloc<'a>>, s: &str) -> Result<(), PatchError> {
    for ch in s.chars() {
        match ch {
            '"' => out.try_push_str("\\\"")?,
            '\\' => out.try_push_str("\\\\")?,
            '\n' => out.try_push_str("\\n")?,
            '\r' => out.try_push_str("\\r")?,
            '\t' => out.try_push_str("\\t")?,
            c if u32::from(c) < 0x20 => {
                let mut escape = FixedString::<6>::new();
                write!(escape, "\\u{:04x}", u32::from(c))?;
                out.try_push_str(escape.as_str())?;
            }
            c => out.try_push(c)?,
        }
    }
    Ok(())
}

fn push_html_esc<'a>(out: &mut OwnString<Alloc<'a>>, s: &str) -> Result<(), AllocFailure> {
    for ch in s.chars() {
        match ch {
            '\0' => out.try_push('\u{fffd}')?,
            '&' => out.try_push_str("&amp;")?,
            '<' => out.try_push_str("&lt;")?,
            '>' => out.try_push_str("&gt;")?,
            '"' => out.try_push_str("&quot;")?,
            '\'' => out.try_push_str("&#39;")?,
            c => out.try_push(c)?,
        }
    }
    Ok(())
}

fn contains_ascii_icase(haystack: &str, needle: &str) -> bool {
    let hb = haystack.as_bytes();
    let nb = needle.as_bytes();
    if nb.is_empty() || nb.len() > hb.len() {
        return nb.is_empty();
    }
    for win in hb.windows(nb.len()) {
        if win.iter().zip(nb.iter()).all(|(&a, &b)| a.to_ascii_lowercase() == b.to_ascii_lowercase()) {
            return true;
        }
    }
    false
}

fn json_space(ch: char) -> bool {
    matches!(ch, ' ' | '\t' | '\n' | '\r')
}

// The generated search index contains flat objects with string values.
fn read_search_doc<'a>(rest: &mut &str, alloc: Alloc<'a>) -> Result<SearchDoc<'a>, SearchError> {
    *rest = rest.trim_start_matches(json_space).strip_prefix('{').ok_or(SearchError::InvalidIndex)?;
    let mut doc = SearchDoc {
        url: OwnString::new_in(alloc),
        title: OwnString::new_in(alloc),
        heading: OwnString::new_in(alloc),
        body: OwnString::new_in(alloc),
    };
    // Let the caller skip an empty record like any other record missing a title or URL.
    if let Some(tail) = rest.trim_start_matches(json_space).strip_prefix('}') {
        *rest = tail;
        return Ok(doc);
    }
    loop {
        let key = read_json_string(rest, alloc)?;
        *rest = rest.trim_start_matches(json_space).strip_prefix(':').ok_or(SearchError::InvalidIndex)?;
        let value = read_json_string(rest, alloc)?;
        match key.as_str() {
            "u" => doc.url = value,
            "t" => doc.title = value,
            "h" => doc.heading = value,
            "x" => doc.body = value,
            _ => {}
        }
        if let Some(tail) = rest.trim_start_matches(json_space).strip_prefix('}') {
            *rest = tail;
            return Ok(doc);
        }
        *rest = rest.trim_start_matches(json_space).strip_prefix(',').ok_or(SearchError::InvalidIndex)?;
    }
}

fn hex_quad(chars: &mut core::str::Chars<'_>) -> Option<u32> {
    let mut value = 0;
    for _ in 0..4 {
        value = (value << 4) | chars.next()?.to_digit(16)?;
    }
    Some(value)
}

fn read_json_string<'a>(rest: &mut &str, alloc: Alloc<'a>) -> Result<OwnString<Alloc<'a>>, SearchError> {
    use SearchError::InvalidIndex;
    let mut chars = rest.trim_start_matches(json_space).strip_prefix('"').ok_or(InvalidIndex)?.chars();
    let mut out = OwnString::new_in(alloc);
    loop {
        let ch = match chars.next().ok_or(InvalidIndex)? {
            '"' => {
                *rest = chars.as_str();
                return Ok(out);
            }
            '\\' => match chars.next().ok_or(InvalidIndex)? {
                'n' => '\n',
                't' => '\t',
                'r' => '\r',
                'b' => '\u{8}',
                'f' => '\u{c}',
                c @ ('"' | '\\' | '/') => c,
                'u' => {
                    let mut code = hex_quad(&mut chars).ok_or(InvalidIndex)?;
                    if (0xd800..=0xdbff).contains(&code) {
                        if chars.next() != Some('\\') || chars.next() != Some('u') {
                            return Err(InvalidIndex);
                        }
                        let low = hex_quad(&mut chars).ok_or(InvalidIndex)?;
                        if !(0xdc00..=0xdfff).contains(&low) {
                            return Err(InvalidIndex);
                        }
                        // Two validated 10-bit payloads form a scalar in 0x10000..=0x10ffff.
                        let payload = ((code & 0x3ff) << 10) | (low & 0x3ff);
                        code = 0x10000u32.strict_add(payload);
                    }
                    char::from_u32(code).ok_or(InvalidIndex)?
                }
                _ => return Err(InvalidIndex),
            },
            c if c < ' ' => return Err(InvalidIndex),
            c => c,
        };
        out.try_push(ch).map_err(SearchError::Capacity)?;
    }
}

fn fmt_ms_u32(out: &mut impl fmt::Write, rounded: u32) -> fmt::Result {
    if rounded >= 10_000 {
        let tenths = (rounded / 100).strict_add(u32::from(rounded % 100 >= 50));
        write!(out, "{}.{} s", tenths / 10, tenths % 10)
    } else if rounded >= 1_000 {
        let hundredths = rounded.strict_add(5) / 10;
        write!(out, "{}.{:02} s", hundredths / 100, hundredths % 100)
    } else {
        write!(out, "{rounded} ms")
    }
}

#[test]
fn search_html_escapes_both_quotes() {
    let inline = blaze_own::Inline::<512>::new();
    let heap = blaze_own::Erased::new(&inline);
    let mut out = OwnString::new_in(heap.handle());
    assert!(push_html_esc(&mut out, "α'\"β").is_ok());
    assert_eq!(out.as_str(), "α&#39;&quot;β");
}
