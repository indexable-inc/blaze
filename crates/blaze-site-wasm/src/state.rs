//! Pure safe `#![no_std]` client state machine over `blaze-ecs` (`World`, `Parent` hierarchy,
//! `using alloc: Alloc<'a>`).
//!
//! Emits minimal JSON DOM patch arrays so `site/static/blaze_shim.js` stays under ~110 lines
//! with zero business logic, zero TS, and zero frameworks.

#![forbid(unsafe_code)]

use core::fmt::Write as _;

use blaze_ecs::{EcsError, Entity, World};
use blaze_own::{Alloc, String as OwnString, Vec as OwnVec};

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

/// Live client-side state backed by `blaze_ecs::World`.
pub struct SiteClient<'a> {
    alloc: Alloc<'a>,
    world: World<'a>,
    ui_ent: Entity,
    rows: [Entity; 6],
    search_docs: OwnVec<SearchDoc<'a>, Alloc<'a>>,
}

impl<'a> SiteClient<'a> {
    pub fn new(alloc: Alloc<'a>) -> Result<Self, EcsError> {
        with alloc = alloc {
            let mut w = World::new()?;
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
            for (idx, row) in specs.into_iter().enumerate() {
                let e = w.spawn()?;
                w.set_parent(e, board)?;
                w.set(e, row)?;
                rows[idx] = e;
            }

            Ok(Self {
                alloc,
                world: w,
                ui_ent,
                rows,
                search_docs: OwnVec::new_in(alloc),
            })
        }
    }

    pub fn free(self) {
        let alloc = self.alloc;
        with alloc = alloc {
            self.world.free();
        }
    }

    /// Ingest `search.json` array (`[{"u":"...","t":"...","h":"...","x":"..."}, ...]`).
    pub fn load_search_json(&mut self, json: &str) {
        self.search_docs.clear();
        let Some(mut rest) = json.trim().strip_prefix('[') else { return };
        if rest.trim_start() == "]" {
            return;
        }
        loop {
            let Some(doc) = read_search_doc(&mut rest, self.alloc) else {
                self.search_docs.clear();
                return;
            };
            if !doc.url.is_empty() && !doc.title.is_empty() {
                self.search_docs.push(doc);
            }
            if rest.trim_start() == "]" {
                return;
            }
            let Some(tail) = rest.trim_start().strip_prefix(',') else {
                self.search_docs.clear();
                return;
            };
            rest = tail;
        }
    }

    /// Rank docs/RFC search results for `query` and emit ready-to-mount `<li>` HTML into `out`.
    pub fn query_search_html(&self, query: &str, out: &mut OwnString<Alloc<'a>>) {
        let q = query.trim();
        if q.is_empty() {
            return;
        }
        let mut terms: OwnVec<&str, Alloc<'a>> = OwnVec::new_in(self.alloc);
        for tok in q.split_whitespace() {
            if !tok.is_empty() {
                terms.push(tok);
            }
        }
        if terms.is_empty() {
            return;
        }

        let mut scored: OwnVec<(u32, usize), Alloc<'a>> = OwnVec::new_in(self.alloc);
        for (idx, doc) in self.search_docs.as_slice().iter().enumerate() {
            let mut score = 0u32;
            let mut matched_all = true;
            for &term in terms.as_slice() {
                let in_t = contains_ascii_icase(doc.title.as_str(), term);
                let in_h = contains_ascii_icase(doc.heading.as_str(), term);
                let in_b = contains_ascii_icase(doc.body.as_str(), term);
                if !in_t && !in_h && !in_b {
                    matched_all = false;
                    break;
                }
                if in_t {
                    score += 8;
                }
                if in_h {
                    score += 4;
                }
                if in_b {
                    score += 1;
                }
            }
            if matched_all {
                scored.push((score, idx));
            }
        }

        scored.as_mut_slice().sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        if scored.is_empty() {
            out.push_str("<li class=\"none\">No matching pages.</li>");
            return;
        }
        for &(_, doc_idx) in scored.as_slice().iter().take(12) {
            let doc = &self.search_docs.as_slice()[doc_idx];
            out.push_str("<li><a href=\"");
            push_html_esc(out, crate::href::safe_href(doc.url.as_str()));
            out.push_str("\"><span class=\"t\">");
            push_html_esc(out, doc.title.as_str());
            if !doc.heading.is_empty() {
                out.push_str(" &middot; ");
                push_html_esc(out, doc.heading.as_str());
            }
            out.push_str("</span><span class=\"p\">");
            let preview_len = doc.body.len().min(120);
            let mut end = preview_len;
            while end > 0 && !doc.body.as_str().is_char_boundary(end) {
                end -= 1;
            }
            push_html_esc(out, &doc.body.as_str()[..end]);
            out.push_str("</span></a></li>");
        }
    }

    /// Process a UI event from the DOM shim and emit a JSON array of DOM patches into `out`.
    pub fn dispatch(&mut self, kind: EventKind, arg: &str, out: &mut OwnString<Alloc<'a>>) {
        let Ok(Some(&cur_ui)) = self.world.get::<UiState>(self.ui_ent) else {
            out.push_str("[]");
            return;
        };
        let mut next_ui = cur_ui;
        out.push('[');
        let mut first = true;

        match kind {
            EventKind::SelectOs => {
                let (os, cmd, prompt) = if arg == "windows" {
                    (OsKind::Windows, INSTALL_WIN, "> ")
                } else {
                    (OsKind::Unix, INSTALL_UNIX, "$ ")
                };
                next_ui.os = os;
                push_patch(out, &mut first, "os", if os == OsKind::Windows { "windows" } else { "unix" }, cmd, prompt);
            }
            EventKind::CopyInstall => {
                let text = if !arg.is_empty() {
                    arg
                } else if cur_ui.os == OsKind::Windows {
                    INSTALL_WIN
                } else {
                    INSTALL_UNIX
                };
                push_patch(out, &mut first, "copy", text, "", "");
            }
            EventKind::PickProject => {
                for (i, &ent) in self.rows.iter().enumerate() {
                    if let Ok(Some(row)) = self.world.get::<ProjectRow>(ent) {
                        if row.label == arg {
                            next_ui.selected_idx = i;
                            next_ui.running = true;
                            next_ui.need_start_stamp = true;
                            push_patch(out, &mut first, "pick", row.label, "running", "");
                            break;
                        }
                    }
                }
            }
            EventKind::ToggleRun => {
                next_ui.running = !cur_ui.running;
                next_ui.need_start_stamp = next_ui.running;
                let row = self
                    .world
                    .get::<ProjectRow>(self.rows[next_ui.selected_idx])
                    .ok()
                    .flatten()
                    .copied();
                if let Some(r) = row {
                    push_patch(
                        out,
                        &mut first,
                        "pick",
                        r.label,
                        if next_ui.running { "running" } else { "idle" },
                        "",
                    );
                }
            }
            EventKind::ToggleSidebar => {
                next_ui.sidebar_shut = !cur_ui.sidebar_shut;
                push_patch(
                    out,
                    &mut first,
                    "sidebar",
                    if next_ui.sidebar_shut { "shut" } else { "open" },
                    "",
                    "",
                );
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
                    &mut first,
                    "drawer",
                    if next_ui.drawer_open { "open" } else { "closed" },
                    "",
                    "",
                );
            }
            EventKind::PathCursorMove => {
                let delta: i32 = if arg == "up" { -1 } else { 1 };
                let next = (i32::from(cur_ui.path_cursor) + delta).rem_euclid(2);
                next_ui.path_cursor = u8::try_from(next).unwrap_or(0);
                let idx_str = if next_ui.path_cursor == 0 { "0" } else { "1" };
                push_patch(out, &mut first, "path_cursor", idx_str, "", "");
            }
            EventKind::ShowTooltip => {
                let text = if arg == "note-1" {
                    "Not instant. Really f****ng fast."
                } else {
                    arg
                };
                push_patch(out, &mut first, "tip", "show", text, "");
            }
            EventKind::HideTooltip => {
                push_patch(out, &mut first, "tip", "hide", "", "");
            }
        }

        out.push(']');
        let alloc = self.alloc;
        with alloc = alloc {
            let _ = self.world.set(self.ui_ent, next_ui);
        }
    }

    /// Advance scoreboard animation at `now_ms`. Returns `true` while animation should continue.
    pub fn tick(&mut self, now_ms: u32, out: &mut OwnString<Alloc<'a>>) -> bool {
        let Ok(Some(&cur_ui)) = self.world.get::<UiState>(self.ui_ent) else {
            out.push_str("[]");
            return false;
        };
        if !cur_ui.running {
            out.push_str("[]");
            return false;
        }
        let mut ui = cur_ui;
        if ui.need_start_stamp {
            ui.run_start_ms = now_ms;
            ui.need_start_stamp = false;
        }
        let elapsed = now_ms.saturating_sub(ui.run_start_ms);
        let Some(row) = self
            .world
            .get::<ProjectRow>(self.rows[ui.selected_idx])
            .ok()
            .flatten()
            .copied()
        else {
            out.push_str("[]");
            return false;
        };
        let cargo_cur = elapsed.min(row.cargo_ms);
        let blaze_cur = elapsed.min(row.blaze_ms);
        let cargo_bp = ((u64::from(cargo_cur) * 10_000) / SCALE_MS).max(50);
        let blaze_bp = ((u64::from(blaze_cur) * 10_000) / SCALE_MS).max(50);
        let done = elapsed >= row.cargo_ms;
        if done {
            ui.running = false;
        }
        let alloc = self.alloc;
        with alloc = alloc {
            let _ = self.world.set(self.ui_ent, ui);
        }

        let mut cargo_txt = OwnString::with_capacity_in(16, self.alloc);
        let mut blaze_txt = OwnString::with_capacity_in(16, self.alloc);
        fmt_ms_u32(&mut cargo_txt, cargo_cur);
        fmt_ms_u32(&mut blaze_txt, blaze_cur);

        let _ = write!(
            out,
            "[{{\"op\":\"bars\",\"target\":\"{}\",\"cargoPct\":\"{}.{:02}%\",\"blazePct\":\"{}.{:02}%\",\"cargoText\":\"{}\",\"blazeText\":\"{}\",\"done\":{}}}]",
            row.label,
            cargo_bp / 100,
            cargo_bp % 100,
            blaze_bp / 100,
            blaze_bp % 100,
            cargo_txt.as_str(),
            blaze_txt.as_str(),
            if done { "true" } else { "false" }
        );
        !done
    }
}

fn push_patch<'a>(
    out: &mut OwnString<Alloc<'a>>,
    first: &mut bool,
    op: &str,
    a: &str,
    b: &str,
    c: &str,
) {
    if !*first {
        out.push(',');
    }
    *first = false;
    out.push_str("{\"op\":\"");
    push_json_esc(out, op);
    out.push_str("\",\"a\":\"");
    push_json_esc(out, a);
    out.push_str("\",\"b\":\"");
    push_json_esc(out, b);
    out.push_str("\",\"c\":\"");
    push_json_esc(out, c);
    out.push_str("\"}");
}

fn push_json_esc<'a>(out: &mut OwnString<Alloc<'a>>, s: &str) {
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if u32::from(c) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
}

fn push_html_esc<'a>(out: &mut OwnString<Alloc<'a>>, s: &str) {
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            c => out.push(c),
        }
    }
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

// The generated search index contains flat objects with string values.
fn read_search_doc<'a>(rest: &mut &str, alloc: Alloc<'a>) -> Option<SearchDoc<'a>> {
    *rest = rest.trim_start().strip_prefix('{')?;
    let mut doc = SearchDoc {
        url: OwnString::new_in(alloc),
        title: OwnString::new_in(alloc),
        heading: OwnString::new_in(alloc),
        body: OwnString::new_in(alloc),
    };
    // Let the caller skip an empty record like any other record missing a title or URL.
    if let Some(tail) = rest.trim_start().strip_prefix('}') {
        *rest = tail;
        return Some(doc);
    }
    loop {
        let key = read_json_string(rest, alloc)?;
        *rest = rest.trim_start().strip_prefix(':')?;
        let value = read_json_string(rest, alloc)?;
        match key.as_str() {
            "u" => doc.url = value,
            "t" => doc.title = value,
            "h" => doc.heading = value,
            "x" => doc.body = value,
            _ => {}
        }
        if let Some(tail) = rest.trim_start().strip_prefix('}') {
            *rest = tail;
            return Some(doc);
        }
        *rest = rest.trim_start().strip_prefix(',')?;
    }
}

fn hex_quad(chars: &mut core::str::Chars<'_>) -> Option<u32> {
    let mut value = 0;
    for _ in 0..4 {
        value = value * 16 + chars.next()?.to_digit(16)?;
    }
    Some(value)
}

fn read_json_string<'a>(rest: &mut &str, alloc: Alloc<'a>) -> Option<OwnString<Alloc<'a>>> {
    let mut chars = rest.trim_start().strip_prefix('"')?.chars();
    let mut out = OwnString::new_in(alloc);
    loop {
        match chars.next()? {
            '"' => {
                *rest = chars.as_str();
                return Some(out);
            }
            '\\' => out.push(match chars.next()? {
                'n' => '\n',
                't' => '\t',
                'r' => '\r',
                'b' => '\u{8}',
                'f' => '\u{c}',
                c @ ('"' | '\\' | '/') => c,
                'u' => {
                    let mut code = hex_quad(&mut chars)?;
                    if (0xd800..=0xdbff).contains(&code) {
                        if chars.next()? != '\\' || chars.next()? != 'u' {
                            return None;
                        }
                        let low = hex_quad(&mut chars)?;
                        if !(0xdc00..=0xdfff).contains(&low) {
                            return None;
                        }
                        code = 0x10000 + (code - 0xd800) * 1024 + (low - 0xdc00);
                    }
                    char::from_u32(code)?
                }
                _ => return None,
            }),
            c if c < ' ' => return None,
            c => out.push(c),
        }
    }
}

fn fmt_ms_u32<'a>(out: &mut OwnString<Alloc<'a>>, rounded: u32) {
    if rounded >= 10_000 {
        let tenths = rounded / 100 + u32::from(rounded % 100 >= 50);
        let _ = write!(out, "{}.{} s", tenths / 10, tenths % 10);
    } else if rounded >= 1_000 {
        let hundredths = (rounded + 5) / 10;
        let _ = write!(out, "{}.{:02} s", hundredths / 100, hundredths % 100);
    } else {
        let _ = write!(out, "{rounded} ms");
    }
}
