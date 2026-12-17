//! Inline components under the pointer and what they point at (scene/widgets/peek.flecs, harness-native-ui-prims'
//! inline.flecs):
//!
//! - Hover: the chip under the pointer (a `<Link>`, `<Path>`, `<PR>`, `<Issue>`) gets `InlineHot` on its words' node,
//!   so the painter draws its plate brighter and underlines its label (pressed: brighter still), and the pointer turns
//!   to the pointing hand ([`App::chip_pointer`]).
//! - Hover card: after the pointer rests on a chip `inline_peek_dwell` seconds, an `hn.ChatPeek` (a ui.Menu, the shared
//!   popover) opens against an anchor laid over the chip, until the pointer leaves the chip and the card both. A pull
//!   request or issue shows its title, state, checks, author, lines changed and description's start (the batched
//!   `github_status` answer); a web link its OpenGraph card (`page_peek`, the daemon fetches and keeps it) with a
//!   [`PageView`] seam on the card for an embedded browser's live view; a file its first lines, a folder its entries the
//!   Finder's way (folders first, each with its kind's icon). Every card is a header row (the thing's icon, or a page's
//!   favicon, and where it is: `owner/repo #n`, the site, the path), the title flush left, then what there is; a line
//!   with nothing to show is left out, never laid out empty.
//! - Live state: every `<PR>` and `<Issue>` in a shown chat is asked after in one `github_status` request when the chat
//!   is focused (past the daemon's cache), when its words name new ones, and every [`REASK`] seconds while it shows; the
//!   answers become `InlineLive` entities under `ui.inline.live` with `(InlineState, <state child>)` and
//!   `(InlineMark, <mark>)`, which pick the chip's icon, ink and CI mark. A failed fetch leaves the chip in its unknown
//!   state with the error, naming the repository and number, as its card's words and in the log.
//! - Checks: an open pull request card whose rollup says running or failed asks after its checks one by one
//!   (`github_checks`, [`App::ask_checks`]: as it opens, then every [`REASK`] seconds while one is unfinished). Its checks
//!   line then says what is left (`2 of 9 running · 4m`, `1 failed`: chat/checks.rs), its mark breathing while anything
//!   is unfinished (the frames that keep coming tick the times); with the pointer on that line, a list opens under it: a
//!   row each check not passed (failed, running, queued), its step in progress and its time, and one row the rest fold
//!   into. A row's press opens its log in the harness browser (`web:open:`, app/browser.rs).
//! - Links: every `<Link>` in a shown chat (a link to a pull request or issue is that component already, harness-native-
//!   ui-inline's `from_url`) has its page's card asked for once (`page_peek`, its favicon with it), at most
//!   [`PAGES_MAX`] a chat, so its chip shows the favicon at rest (`InlineLive.picture`), the globe without one.
//! - Places: every `<Path>` and `<FileRef>` of a shown chat that names one place wherever it is said (absolute, or from
//!   `~`) is looked at once as its words change (the `fs` feed), so its chip's icon is a folder's when it is a folder
//!   whatever its name says, and a place that is not there says why as its tooltip ([`App::sync_places`]).
use super::*;
use harness_native_render::inline::{self as vocab, ChipIcon};
use harness_native_render::markdown::{CHIP_INSET_EM, Inline};
use harness_native_render::paint::spans_of;
use harness_native_ui_inline::{Tag, files};
use harness_native_ui_look_api::Fill;
use harness_native_ui_node_api::Laid;
use harness_native_ui_text_api::{Highlight, Icon, InlineHot, InlineLive, InlineMark, InlineState, PageView, Picture};
use super::checks;
use super::wire::{GhCheckState, GhChecks, GhCi, GhItem, GhKind, GhRef, GhState, PageMeta};
use blaze_own::{ABTreeMap, ABTreeSet, Alloc, DropWith, LinearGuard, cap::{String as Said, Vec as CapVec}};
use blaze_text::{Put, PutDisplay, Writes};

/// Render into the card's capability string while the writer has the app's grant.
pub(super) struct CardWriter<'a, 'grant> {
    text: &'a mut Said,
    alloc: Alloc<'grant>,
}

impl Put for CardWriter<'_, '_> {
    fn put_str(&mut self, text: &str) {
        with alloc = self.alloc { self.text.push_str(text) }
    }
}

pub(super) fn text_in<'grant>(
    alloc: Alloc<'grant>,
    write: impl for<'a, 'b> FnOnce(&'a mut CardWriter<'b, 'grant>) -> &'a mut CardWriter<'b, 'grant>,
) -> Said {
    let mut text = LinearGuard::new(Said::new(), move |s: Said| s.drop_with(alloc));
    write(&mut CardWriter { text: &mut text, alloc });
    LinearGuard::dismiss(text)
}

fn said(text: &str, alloc: Alloc<'_>) -> Said {
    with alloc = alloc { Said::from_str(text) }
}

/// How often a shown chat asks again after its pull requests' state (seconds; the daemon keeps answers a minute).
const REASK: f32 = 60.0;
/// The most of a file a path's card reads.
const FILE_PEEK_BYTES: u64 = 16 << 10;
/// The most links of one chat whose pages (favicons) are asked for.
const PAGES_MAX: usize = 64;

/// A chip under the pointer: the words' node, which of its components, the tag, and its rectangle (window points).
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Chip {
    node: u64,
    index: usize,
    tag: Tag,
    rect: [f32; 4],
}

/// One chat's hover and asking state (in its ChatState).
pub(super) struct Peek {
    /// The chip under the pointer and since when (the pane clock's seconds); the chip whose card is open.
    hot: Option<(Chip, f32)>,
    open: Option<Chip>,
    /// The transcript revision whose refs were last gathered, those refs, when they were last asked, and whether the
    /// pane had the keyboard then.
    rev: Option<(u64, usize)>,
    /// A std `Vec`: `Link::github` (link.rs) takes one; it becomes the app's allocator's once that does.
    refs: Vec<GhRef>,
    asked: Option<f32>,
    focused: bool,
    /// The pull request whose checks one by one the open card last asked after, and when (cleared as the card goes, so
    /// each opening asks again past the daemon's few seconds' cache).
    checks_asked: Option<(GhRef, f32)>,
    /// What a path's card shows of its place, by target, read once.
    files: ABTreeMap<'static, Said, Peeked>,
    alloc: Alloc<'static>,
}

impl Peek {
    pub(super) fn new(alloc: Alloc<'static>) -> Self {
        Self {
            hot: None,
            open: None,
            rev: None,
            refs: Vec::new(),
            asked: None,
            focused: false,
            checks_asked: None,
            files: ABTreeMap::new_in(alloc),
            alloc,
        }
    }
}

/// The app's side of live components: each GitHub ref's and each link's page's key in the scene's vocabulary, and the
/// link's answers' revision last written to the world.
pub(crate) struct Live {
    keys: ABTreeMap<'static, GhRef, Said>,
    pages: ABTreeMap<'static, Said, Said>,
    rev: u64,
    alloc: Alloc<'static>,
}

impl Live {
    pub(crate) fn new(alloc: Alloc<'static>) -> Self {
        Self { keys: ABTreeMap::new_in(alloc), pages: ABTreeMap::new_in(alloc), rev: 0, alloc }
    }
}

impl Drop for Peek {
    fn drop(&mut self) {
        for (path, file) in core::mem::replace(&mut self.files, ABTreeMap::new_in(self.alloc)) {
            path.drop_with(self.alloc);
            file.drop_with(self.alloc);
        }
    }
}

impl Drop for Live {
    fn drop(&mut self) {
        for (_, key) in core::mem::replace(&mut self.keys, ABTreeMap::new_in(self.alloc)) {
            key.drop_with(self.alloc);
        }
        for (url, key) in core::mem::replace(&mut self.pages, ABTreeMap::new_in(self.alloc)) {
            (url, key).drop_with(self.alloc);
        }
    }
}

/// A tag's web page and its live key, for a component the scene keeps by the `page` feed (a link).
fn page_ref(w: WorldRef<'_>, tag: &Tag) -> Option<(String, String)> {
    let (feed, key) = vocab::keyed(w, tag)?;
    if feed != "page" {
        return None;
    }
    let url = vocab::target(w, tag, "/", "/").ok().filter(|u| u.starts_with("https://") || u.starts_with("http://"))?;
    Some((url, key))
}

/// A tag's GitHub ref and its live key, for a component the scene keeps by a `github.*` feed.
fn gh_ref(w: WorldRef<'_>, tag: &Tag, al: super::wire::Al) -> Option<(GhRef, String)> {
    let (feed, key) = vocab::keyed(w, tag)?;
    let kind = match feed.as_str() {
        "github.pr" => GhKind::Pr,
        "github.issue" => GhKind::Issue,
        _ => return None,
    };
    let repo = super::wire::Str::from_str_in(&tag.prop("repo").ok()?, al);
    let n = tag.prop("n").ok()?.parse::<u64>().ok()?;
    Some((GhRef { kind, repo, n }, key))
}

/// A state's child name under its component (`ui.inline.PR.merged`).
fn state_name(s: GhState) -> &'static str {
    match s {
        GhState::Open => "open",
        GhState::Draft => "draft",
        GhState::Merged => "merged",
        GhState::Closed => "closed",
        GhState::NotPlanned => "not_planned",
    }
}

fn ci_name(c: GhCi) -> &'static str {
    match c {
        GhCi::Success => "success",
        GhCi::Failure => "failure",
        GhCi::Pending => "pending",
    }
}

/// A GitHub item's component in the scene's vocabulary (`ui.inline.PR`).
fn component_of(kind: GhKind) -> &'static str {
    match kind {
        GhKind::Pr => "PR",
        GhKind::Issue => "Issue",
    }
}

/// `<vocabulary>::<group>::<name>`: a state or mark entity's path (`ui.inline::PR::merged`, `ui.inline::marks::failure`).
fn vocab_path<'a>(group: &str, name: &str, alloc: Alloc<'a>) -> impl core::ops::Deref<Target = Said> + 'a {
    let path = text_in(alloc, |out| out.str(vocab::MODULE).str("::").str(group).str("::").str(name));
    LinearGuard::new(path, move |s: Said| s.drop_with(alloc))
}

/// The live entities under `ui.inline.live`, by their key, this pass.
fn live_entities<'w>(root: EntityView<'w>, alloc: Alloc<'static>) -> impl core::ops::Deref<Target = ABTreeMap<'static, Said, EntityView<'w>>> {
    let mut have = LinearGuard::new(ABTreeMap::new_in(alloc), move |map: ABTreeMap<'static, Said, EntityView<'w>>| {
        for (key, _) in map {
            key.drop_with(alloc);
        }
    });
    root.each_child(|c| {
        if let Some(l) = c.try_cloned::<&InlineLive>() {
            *have.get_or_insert_with(l.key.as_str(), |k| (said(k, alloc), c)) = c;
        }
    });
    have
}

impl App {
    /// The pointer over a chip of the focused chat: the pointing hand (the pointer module's order puts it after drags).
    pub(crate) fn chip_pointer(&self) -> Option<(Pointer, &'static str)> {
        let (_, _, sid) = self.focused_chat()?;
        self.chat.borrow().get(&sid)?.peek.hot.as_ref().map(|_| (Pointer::Hand, "inline chip"))
    }

    /// A chat pane's frame for its chips (from `fill_chat_pane`): ask after its pull requests and issues, write what the
    /// link knows into the world, find the chip under the pointer and keep its card.
    pub(super) fn fill_chat_peek(&self, pv: View<'_>, st: &mut ChatState, t: &Transcript, rows: &[(String, Row)], focused: bool, cwd: &str) {
        let w = self.world.world_ref();
        self.ask_github(w, st, t, rows, focused);
        self.sync_live(w);
        // The card first: the pointer on it is on no chip under it.
        let slot = pv.part("peek");
        let on_card = slot.and_then(|s| s.part("card")).is_some_and(|card| under_pointer(w, card));
        let chip = if focused && !on_card { self.chip_under(pv, rows) } else { None };
        // The hot chip: its node's InlineHot, kept since it was first under the pointer.
        let was = st.peek.hot.as_ref().map(|(c, _)| (c.node, c.index));
        let now = chip.as_ref().map(|c| (c.node, c.index));
        if was != now {
            if let Some((node, _)) = was {
                let e = w.entity_from_id(node);
                if e.is_alive() && e.has(InlineHot::id()) {
                    e.remove(InlineHot::id());
                }
            }
            st.peek.hot = chip.clone().map(|c| (c, self.time));
        } else if let (Some((c, _)), Some(new)) = (st.peek.hot.as_mut(), chip.clone()) {
            c.rect = new.rect;
        }
        if let Some((c, _)) = &st.peek.hot {
            let hot = InlineHot { tag: u32::try_from(c.index).unwrap_or(u32::MAX), pressed: self.pointer.down };
            let e = w.entity_from_id(c.node);
            if e.try_cloned::<&InlineHot>() != Some(hot) {
                e.set(hot);
            }
        }
        // The card: open after the dwell, kept while the pointer is on the chip or the card.
        let dwell = crate::look::width(w, "inline_peek_dwell");
        match &st.peek.hot {
            Some((c, since)) if self.time - since >= dwell && !self.pointer.down => st.peek.open = Some(c.clone()),
            // Resting, not yet long enough: frames keep coming until it is; a card open on another chip goes.
            Some((c, _)) if !self.pointer.down => {
                if st.peek.open.as_ref().is_some_and(|o| (o.node, o.index) != (c.node, c.index)) {
                    st.peek.open = None;
                }
                moving(&w);
            }
            Some(_) => st.peek.open = None,
            None if on_card => {}
            None => st.peek.open = None,
        }
        if let (Some(open), Some((c, _))) = (&mut st.peek.open, &st.peek.hot) {
            if c.node == open.node && c.index == open.index {
                open.rect = c.rect;
            }
        }
        if st.peek.open.is_none() {
            st.peek.checks_asked = None;
        }
        let Some(slot) = slot else { return };
        let open = st.peek.open.clone();
        let shown = open.as_ref().map(|_| [("anchor", "hn.ChatPeekAnchor", ()), ("card", "hn.ChatPeek", ())]);
        view::for_each_of(slot, shown.into_iter().flatten(), |_, (), _| {});
        let (Some(c), Some(anchor), Some(card)) = (open, slot.part("anchor"), slot.part("card")) else { return };
        let [x, y, w, h] = c.rect;
        let laid = Laid { x, y, w, h };
        if anchor.entity().try_cloned::<&Laid>() != Some(laid) {
            anchor.set(laid);
        }
        card.anchored(anchor.id());
        self.fill_card(card, st, &c.tag, cwd, false);
    }

    /// Gather the chat's GitHub refs, links and places when its words change, and ask after the refs: fresh as the chat
    /// takes the keyboard, when there are new ones, and every [`REASK`] seconds while it shows. Its places are looked at
    /// as they are gathered ([`App::sync_places`]).
    fn ask_github(&self, w: WorldRef<'_>, st: &mut ChatState, t: &Transcript, rows: &[(String, Row)], focused: bool) {
        let p = &mut st.peek;
        let mut new = false;
        // Its words move with the transcript and with what is folded (the rows shown).
        if p.rev != Some((t.rev, rows.len())) {
            p.rev = Some((t.rev, rows.len()));
            let alloc = p.alloc;
            let mut refs: Vec<GhRef> = Vec::new(); // std: Link::github's argument (see Peek::refs)
            let mut seen_refs = ABTreeSet::new_in(alloc);
            let mut seen_places = ABTreeSet::new_in(alloc);
            let mut seen_urls: ABTreeSet<'static, String> = ABTreeSet::new_in(alloc);
            let mut urls = LinearGuard::new(CapVec::new(), move |v: CapVec<Said>| v.drop_with_alloc_elems(alloc));
            let mut places = LinearGuard::new(CapVec::new(), move |v: CapVec<(String, String, EntityView<'_>)>| v.drop_with(alloc));
            let mut live = self.peek_live.borrow_mut();
            let live_alloc = live.alloc;
            for (_, r) in rows {
                // A card's component is asked after as a chip's is.
                let card = match r {
                    Row::RefCard(src) => Some(Words::at("", src.clone(), true)),
                    Row::User(..) | Row::Pictures(..) | Row::Prose(_) | Row::Heading(..) | Row::ListItem { .. }
                    | Row::Quote(_) | Row::Code { .. } | Row::Math(_) | Row::Tool { .. } | Row::Steps(_) | Row::Out(_)
                    | Row::Grid { .. } | Row::Table(_) | Row::Ui { .. } | Row::Thinking { .. } | Row::Note(_) | Row::Error(_) => None,
                };
                for Words { src, md, .. } in texts(r, self.inline_cx()).into_iter().chain(card) {
                    if !md {
                        continue;
                    }
                    for tag in self.inline_cx().inline(&src).tags {
                        if let Some((gh, key)) = gh_ref(w, &tag.tag, self.wire_alloc()) {
                            if seen_refs.insert(gh.clone()) {
                                refs.push(gh.clone());
                            }
                            live.keys.insert(gh, said(&key, live_alloc)).drop_with(live_alloc);
                        } else if let Some((url, key)) = page_ref(w, &tag.tag)
                            .filter(|(url, _)| urls.len() < PAGES_MAX && !seen_urls.contains(url.as_str()))
                        {
                            if let Some(old) = live.pages.get_mut(url.as_str()) {
                                blaze_own::replace_linear(old, said(&key, live_alloc)).drop_with(live_alloc);
                            } else {
                                live.pages.insert(said(&url, live_alloc), said(&key, live_alloc)).drop_with(live_alloc);
                            }
                            with alloc = alloc { urls.push(said(&url, alloc)) }
                            seen_urls.insert(url);
                        } else if let Some(place) = vocab::place(w, &tag.tag)
                            .filter(|place| seen_places.insert(place.0.clone()))
                        {
                            with alloc = alloc { places.push(place) }
                        }
                    }
                }
            }
            for r in &p.refs {
                seen_refs.remove(r);
            }
            new = !seen_refs.is_empty();
            p.refs = refs;
            // Each page once (the link keeps what it was told): its chip's favicon, its card ready for a hover.
            let asks = with alloc = alloc { CapVec::with_capacity(urls.len().min(PAGES_MAX)) };
            let mut asks = LinearGuard::new(asks, move |v: CapVec<&str>| v.drop_with(alloc));
            with alloc = alloc { asks.extend_from_iter(urls.iter().map(Said::as_str)) }
            self.link.pages(&asks);
            drop(live);
            self.sync_places(w, &places);
        }
        let fresh = focused && !p.focused;
        p.focused = focused;
        let due = p.asked.map_or(true, |at| self.time - at >= REASK);
        if !p.refs.is_empty() && (fresh || new || due) {
            p.asked = Some(self.time);
            self.link.github(&p.refs, fresh);
        }
    }

    /// Write the link's GitHub answers into `ui.inline.live` when they moved: one `InlineLive` a ref, its state and mark
    /// pairs to the scene's entities (none while unknown).
    fn sync_live(&self, w: WorldRef<'_>) {
        let peeks = self.link.peeks();
        let mut live = self.peek_live.borrow_mut();
        if peeks.rev == live.rev {
            return;
        }
        let alloc = live.alloc;
        let Some(root) = w.try_lookup(vocab::LIVE) else {
            eprintln!("harness-native: the scene has no {} (inline.flecs)", vocab::LIVE);
            return;
        };
        live.rev = peeks.rev;
        let have = live_entities(root, alloc);
        for (r, it) in &peeks.gh {
            let Some(key) = live.keys.get(r) else { continue };
            let e = match have.get(key.as_str()) {
                Some(e) => *e,
                None => w.entity().child_of(root.id().0),
            };
            let tip = if it.error.is_empty() { it.title.as_str() } else { it.error.as_str() };
            let l = InlineLive { key: key.as_str().into(), tip: tip.into(), picture: "".into() };
            if e.try_cloned::<&InlineLive>() != Some(l.clone()) {
                e.set(l);
            }
            let component = component_of(r.kind);
            let state = it.state.and_then(|s| w.try_lookup(&vocab_path(component, state_name(s), alloc)));
            let mark = it.ci.and_then(|c| w.try_lookup(&vocab_path("marks", ci_name(c), alloc)));
            for (rel, to) in [(w.component::<InlineState>().id().0, state), (w.component::<InlineMark>().id().0, mark)] {
                let cur = e.target(rel, 0).map(|t| t.id().0);
                match to {
                    Some(t) if cur != Some(t.id().0) => _ = e.add((rel, t.id().0)),
                    None if cur.is_some() => _ = e.remove((rel, flecs::Wildcard::ID)),
                    Some(_) | None => {}
                }
            }
        }
        // Each link's page: its title (or error) to say, its favicon to show in its icon's place.
        for (url, page) in &peeks.pages {
            let Some(key) = live.pages.get(url.as_str()) else { continue };
            let e = match have.get(key.as_str()) {
                Some(e) => *e,
                None => w.entity().child_of(root.id().0),
            };
            let tip = if page.error.is_empty() { page.title.as_str() } else { page.error.as_str() };
            let l = InlineLive { key: key.as_str().into(), tip: tip.into(), picture: page.icon.as_str().into() };
            if e.try_cloned::<&InlineLive>() != Some(l.clone()) {
                e.set(l);
            }
        }
        moving(&w);
    }

    /// Write what the file system says of each place into `ui.inline.live` (the `fs` feed): its component's `folder` or
    /// `file` state, or, for one that is not there, no state and why as its tooltip, naming it. Only a place that is the
    /// same wherever it is said (absolute, or from `~`) is kept: its key is the place as written, and a relative one is
    /// another place in each session's directory, so its chip keeps the icon its name says.
    fn sync_places(&self, w: WorldRef<'_>, places: &[(String, String, EntityView<'_>)]) {
        let home = self.home_dir.as_str();
        let alloc = self.alloc;
        let fixed = places.iter().filter(|(_, loc, _)| loc.starts_with('/') || loc == "~" || loc.starts_with("~/"));
        let mut fixed = fixed.peekable();
        if fixed.peek().is_none() {
            return;
        }
        let Some(root) = w.try_lookup(vocab::LIVE) else {
            eprintln!("harness-native: the scene has no {} (inline.flecs)", vocab::LIVE);
            return;
        };
        let have = live_entities(root, alloc);
        let rel = w.component::<InlineState>().id().0;
        for (key, loc, component) in fixed {
            let Ok(path) = harness_native_ui_inline::open_target(loc, None, "/", home) else { continue };
            // AMBIENT: the file system read in place; bstd's `fs` grants a rooted `Dir` and the app holds none (see
            // the report: `App.fs`).
            let (state, tip) = match std::fs::metadata(&path) {
                Ok(m) => (Some(if m.is_dir() { "folder" } else { "file" }), Said::new()),
                Err(e) => (None, text_in(alloc, |out| out.str(&path).str(": ").put_display(&e))),
            };
            let to = state.and_then(|s| match component.lookup_child(s) {
                Some(t) => Some(t.id().0),
                None => {
                    eprintln!("harness-native: {} has no `{s}` state (inline.flecs)", component.path());
                    None
                }
            });
            let e = match have.get(key.as_str()) {
                Some(e) => *e,
                None => w.entity().child_of(root.id().0),
            };
            let l = InlineLive { key: key.as_str().into(), tip: tip.as_str().into(), picture: "".into() };
            tip.drop_with(alloc);
            if e.try_cloned::<&InlineLive>() != Some(l.clone()) {
                e.set(l);
            }
            let cur = e.target(rel, 0).map(|t| t.id().0);
            match to {
                Some(t) if cur != Some(t) => _ = e.add((rel, t)),
                None if cur.is_some() => _ = e.remove((rel, flecs::Wildcard::ID)),
                Some(_) | None => {}
            }
        }
        moving(&w);
    }

    /// The chip under the pointer in chat pane `pv`'s transcript, when there is one.
    fn chip_under(&self, pv: View<'_>, rows: &[(String, Row)]) -> Option<Chip> {
        let (x, y) = (self.pointer.x, self.pointer.y);
        let list = pv.part("list")?;
        if !list.entity().try_cloned::<&Laid>().is_some_and(|l| l.contains(x, y)) {
            return None;
        }
        let stack = list.part("rows")?;
        let mut paint = self.paint.borrow_mut();
        let mut found = None;
        for (key, r) in rows {
            if found.is_some() {
                break;
            }
            let Some(row) = stack.part(key) else { continue };
            if !row.entity().try_cloned::<&Laid>().is_some_and(|l| l.contains(x, y)) {
                continue;
            }
            for t in texts(r, self.inline_cx()) {
                if !t.md || !t.src.contains('<') {
                    continue;
                }
                let Some(node) = t.node(row) else { continue };
                let src = t.src;
                let Some((lay, l)) = words_layout(&mut paint, node.entity()) else { continue };
                if !l.contains(x, y) {
                    continue;
                }
                let text = node.entity().try_cloned::<&Text>().map(|t| t.s.as_str().to_owned()).unwrap_or(src);
                let m: Inline = self.inline_cx().inline(&text);
                let size = node.entity().try_cloned::<&TextStyle>().unwrap_or_default().size;
                let inset = size * CHIP_INSET_EM;
                for (index, t) in m.tags.iter().enumerate() {
                    let hit = spans_of(&lay, t.start, t.end).into_iter().find_map(|[left, top, width, height]| {
                        let (x0, y0, w) = (l.x + left - inset, l.y + top, width + 2.0 * inset);
                        (x >= x0 && x < x0 + w && y >= y0 && y < y0 + height).then_some([x0, y0, w, height])
                    });
                    if let Some(rect) = hit {
                        found = Some(Chip { node: node.id(), index, tag: t.tag.clone(), rect });
                        break;
                    }
                }
                if found.is_some() {
                    break;
                }
            }
        }
        found
    }

    /// The card's lines for `tag`: what the link knows of its GitHub item, its page, or the file or folder it names (a
    /// relative one from `cwd`, the session's directory). A link's card carries its page's [`PageView`] (the live view's
    /// seam), and its live view line only once a browser host made one.
    /// Card `card` for component `tag`: a hover card, or (`block`) a card in the transcript, where the checks not passed
    /// are listed without the pointer and more of the description shows.
    pub(super) fn fill_card(&self, card: View<'_>, st: &mut ChatState, tag: &Tag, cwd: &str, block: bool) {
        let w = self.world.world_ref();
        let dark = self.chat_dark();
        let alloc = self.alloc;
        let mut lines = LinearGuard::new(Lines::new(), move |lines: Lines| {
            lines.drop_with_fn(alloc, |(_, _, line)| line.drop_with(alloc));
        });
        let mut page_view = None;
        with alloc = alloc {
            if let Some((r, _)) = gh_ref(w, tag, self.wire_alloc()) {
                let (item, checks) = {
                    let p = self.link.peeks();
                    (p.gh.get(&r).cloned(), p.checks.get(&r).cloned())
                };
                self.ask_checks(st, &r, item.as_ref(), checks.as_ref());
                // The checks' list opens while the pointer is on the state line or the list (one hit target, PeekState).
                // Listed at once on a card in the transcript, or whenever anything failed (what failed is the news); else
                // while the pointer is on the state line.
                let failed = item.as_ref().is_some_and(|it| it.ci == Some(GhCi::Failure))
                    || checks.as_ref().is_some_and(|c| c.checks.iter().any(|k| k.state == GhCheckState::Failed));
                let open = block || failed || card.part("state").is_some_and(|s| under_pointer(w, s));
                let at = Checks { known: checks.as_ref(), open, now: self.unix_now(), expand: block };
                gh_lines(w, tag, &r, item.as_ref(), &at, dark, &mut lines);
            } else {
                match vocab::target(w, tag, cwd, self.home_dir.as_str()) {
                    Ok(url) if url.starts_with("https://") || url.starts_with("http://") => {
                        self.link.page(&url);
                        let page = self.link.peeks().pages.get(&url).cloned();
                        let globe = vocab::icon(w, tag, dark);
                        let view = card.entity().try_cloned::<&PageView>().filter(|v| v.url.as_str() == url);
                        page_lines(&url, page.as_ref(), &globe, view.as_ref(), &mut lines);
                        page_view = Some(view.unwrap_or(PageView { url: url.as_str().into(), key: 0, ready: false }));
                    }
                    Ok(target) => {
                        let limit = |name| usize::try_from(crate::app::whole(crate::look::width(w, name))).unwrap_or(usize::MAX);
                        let n = limit("inline_peek_lines");
                        let entries = limit("inline_peek_entries");
                        let file_alloc = st.peek.alloc;
                        let peeked = &*st.peek.files.get_or_insert_with(target.as_str(), |path| {
                            with alloc = file_alloc { (said(path, file_alloc), peek_place(path, n, entries)) }
                        });
                        let path = target.split_once(':').filter(|(n, _)| n.parse::<u32>().is_ok()).map_or(target.as_str(), |(_, p)| p);
                        // Its icon by what the file system said (a folder's whatever its name), the name's when it said nothing.
                        let kind = match peeked {
                            Peeked::Folder { .. } => files::kind_at(path, true),
                            Peeked::Text(_) | Peeked::Note(_) => files::kind_of(path),
                        };
                        lines.push(header(&ChipIcon::Drawing(files::drawing(kind)), None, said(path, alloc), alloc));
                        // The card's lines copy what the chat keeps (it outlives this frame's lines), each into the app's
                        // allocator by name.
                        match peeked {
                            // A markdown file's lines read as the chat reads markdown (the transcript's own blocks and
                            // inline faces), never as its source; any other file's as code.
                            Peeked::Text(text) if matches!(files::kind_of(path), "markdown") => {
                                lines.push(("body", "hn.PeekMarkdown", Line::Markdown(said(text, alloc))));
                            }
                            Peeked::Text(text) => {
                                lines.push(("code", "hn.PeekCode", Line::Code { text: said(text, alloc), file: said(path, alloc) }));
                            }
                            Peeked::Note(note) => lines.push(("why", "hn.PeekMeta", Line::Words(said(note, alloc)))),
                            Peeked::Folder { entries, more } => {
                                let mut copy = CapVec::with_capacity(entries.len().min(256));
                                for (k, d, name) in entries.iter() {
                                    copy.push((said(k, alloc), *d, said(name, alloc)));
                                }
                                lines.push(("entries", "hn.PeekList", Line::Entries(copy)));
                                if *more > 0 {
                                    lines.push(("more", "hn.PeekMeta", Line::Words(text_in(alloc, |o| o.int(*more).str(" more")))));
                                }
                            }
                        }
                    }
                    // `TargetError` is harness-native-render's, still on `core::fmt`: its `Display`, named.
                    Err(why) => lines.push(("why", "hn.PeekMeta", Line::Words(text_in(alloc, |out| out.put_display(&why))))),
                }
            }
        }
        // The live view's seam, on the card: a link's page; nothing on any other card.
        match page_view {
            Some(v) => set_if(card, v),
            None if card.entity().has(PageView::id()) => _ = card.entity().remove(PageView::id()),
            None => {}
        }
        let mut markdown = None;
        view::for_each_of(card, lines.iter().map(|(k, p, l)| (*k, *p, l)), |v, l, _| match l {
            Line::Words(s) | Line::Title(s) => {
                v.text(s);
            }
            Line::Markdown(s) => markdown = Some((v, s.as_str())),
            // Code as the editor shows it: coloured by its language (tree-sitter, `code_ink.*`), each line whole and cut by
            // the card's edge, never wrapped onto the next (a wrapped line lost its indent and read as dedented).
            Line::Code { text, file } => {
                if let Some(c) = v.part("text") {
                    c.text(text);
                    let e = c.entity();
                    if harness_native_render::highlight::knows(file) {
                        if e.try_cloned::<&Highlight>().map_or(true, |h| h.file.as_str() != file.as_str()) {
                            e.set(Highlight { file: file.as_str().into() });
                        }
                    } else if e.has(Highlight::id()) {
                        e.remove(Highlight::id());
                    }
                }
            }
            Line::Site { glyph, ink, name } => {
                if let Some(i) = v.part("icon") {
                    set_if(i, Icon { glyph: glyph.as_str().into() });
                    if let Some(f) = ink {
                        set_if(i, *f);
                    }
                }
                if let Some(n) = v.part("name") {
                    n.text(name);
                }
            }
            Line::Art { drawing, name } => {
                if let Some(i) = v.part("icon") {
                    i.drawing(drawing);
                }
                if let Some(n) = v.part("name") {
                    n.text(name);
                }
            }
            Line::Entries(entries) => {
                view::for_each(v, "hn.PeekEntry", entries.iter().map(|(k, d, n)| (k.as_str(), (*d, n.as_str()))), |r, (d, n), _| {
                    if let Some(i) = r.part("icon") {
                        i.drawing(d);
                    }
                    if let Some(l) = r.part("name") {
                        l.text(n);
                    }
                });
            }
            Line::Favicon { picture, name } => {
                if let Some(i) = v.part("icon") {
                    set_if(i, Picture { handle: picture.as_str().into() });
                }
                if let Some(n) = v.part("name") {
                    n.text(name);
                }
            }
            Line::State { label, ink, mark, checks, running, rows } => {
                let top = v.part("top");
                if let Some(b) = top.and_then(|t| t.part("badge")) {
                    set_if(b, *ink);
                    if let Some(l) = b.part("label") {
                        l.text(label);
                    }
                }
                if let Some(m) = top.and_then(|t| t.part("mark")) {
                    let (g, f) = mark.as_ref().map_or(("", Fill::default()), |(g, f)| (g.as_str(), *f));
                    set_if(m, Icon { glyph: g.into() });
                    set_if(m, f);
                    breathe(m, *running);
                }
                if let Some(c) = top.and_then(|t| t.part("checks")) {
                    c.text(checks);
                }
                if let Some(list) = v.part("list") {
                    view::for_each_of(list, rows.iter().map(|(k, p, r)| (k.as_str(), *p, r)), |rv, r, _| fill_check(rv, r));
                }
            }
            Line::Image(path) => set_if(v, Picture { handle: path.as_str().into() }),
            Line::Page(key) => set_if(v, harness_native_ui_text_api::Surface { key: *key, cover: 1 }),
        });
        // The description as the transcript draws markdown: a row a block (a paragraph, a list item, a heading, code),
        // each filled as a transcript row is.
        if let Some((v, md)) = markdown {
            // std: `blocks` (chat.rs) fills a std `Vec<Row>` until chat.rs's rows move to the app's allocator.
            let mut rows = Vec::new();
            super::blocks(md, false, &mut rows, self.inline_cx());
            let mut paint = self.paint.borrow_mut();
            let mut measure = |s: &str, style: &TextStyle, md: bool| paint.width(s, style, md);
            // In the card's type: its body size and line (hn.PeekBody's), a step under its title, for every block's words.
            let body = view::prefab(w, "hn.PeekBody").and_then(|p| p.try_cloned::<&TextStyle>());
            view::for_each_of(v, rows.iter().enumerate().map(|(k, r)| (blaze_text::text_in(alloc, |o| o.str("b").int(k)), r.prefab(), r)), |row, r, _| {
                super::fill_row(row, r, &super::RowCtx::nowhere(self.inline_cx()), &mut measure);
                if let Some(b) = body {
                    card_type(row.entity(), b);
                }
            });
        }
    }

    /// A pull request's open card asks after its checks one by one while the rollup says some run or failed: once as it
    /// opens, then every [`REASK`] seconds while a check is unfinished (or the rollup still says running, a push GitHub
    /// has yet to list), and never for one whose checks all passed. One pull request at a time, only while its card
    /// shows: the daemon's answer is bounded by [`harness_proto::peek::CHECKS_MAX`] checks.
    fn ask_checks(&self, st: &mut ChatState, r: &GhRef, it: Option<&GhItem>, known: Option<&GhChecks>) {
        let Some(it) = it.filter(|it| r.kind == GhKind::Pr && it.error.is_empty()) else { return };
        if !matches!(it.ci, Some(GhCi::Pending | GhCi::Failure)) {
            return;
        }
        let stale = it.ci == Some(GhCi::Pending) || known.map_or(true, |c| c.unfinished() || !c.error.is_empty());
        let due = match &st.peek.checks_asked {
            Some((asked, at)) if asked == r => stale && self.time - at >= REASK,
            Some(_) | None => stale || known.is_none(),
        };
        if due {
            st.peek.checks_asked = Some((r.clone(), self.time));
            self.link.checks(r.clone());
        }
    }
}

/// Whether the pointer is on `v` or something inside it (the app's `Hovered`, a hit node, and its ancestors).
fn under_pointer(w: WorldRef<'_>, v: View<'_>) -> bool {
    let id = v.id();
    w.entity_named(APP)
        .target(Hovered::id(), 0)
        .is_some_and(|h| core::iter::successors(Some(h), |n| n.parent()).take(64).any(|n| n.id().0 == id))
}

impl App {
    /// Seconds since the Unix epoch, the clock GitHub's check times are on: the frame's wall clock, which the driver
    /// reads once a frame (`App::unix_ms`), never read here.
    fn unix_now(&self) -> i64 {
        self.unix_ms / 1000
    }
}

/// What a card knows of a pull request's checks one by one, whether its list is open, and the time to say them at.
struct Checks<'a> {
    known: Option<&'a GhChecks>,
    open: bool,
    now: i64,
    /// A card in the transcript (not a hover card): more of the description.
    expand: bool,
}

/// One row of the checks' list.
enum CheckRow {
    /// A check not passed: its name, the step it is on, its time, the words of its tooltip, and its press's action.
    Check { name: Said, step: Said, time: Said, tip: Said, action: Said },
    /// The passed and skipped ones, folded (`7 passed`).
    Folded(Said),
    /// Why its checks could not be read, naming the pull request.
    Why(Said),
}

/// The list's rows: each its key, its prefab and its row.
type CheckRows = CapVec<(Said, &'static str, CheckRow)>;

fn drop_check_rows(#[blaze::consumes] rows: CheckRows, alloc: Alloc<'_>) {
    rows.drop_with_fn(alloc, |(key, _, row)| (key, row).drop_with(alloc));
}

impl<'a> DropWith<Alloc<'a>> for CheckRow {
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Check { name, step, time, tip, action } => {
                name.drop_with(alloc);
                step.drop_with(alloc);
                time.drop_with(alloc);
                tip.drop_with(alloc);
                action.drop_with(alloc);
            }
            Self::Folded(words) | Self::Why(words) => words.drop_with(alloc),
        }
    }
}

/// A check's row's prefab: its mark by its state.
fn check_prefab(s: GhCheckState) -> &'static str {
    match s {
        GhCheckState::Failed => "hn.PeekCheckFailed",
        GhCheckState::Running => "hn.PeekCheckRunning",
        GhCheckState::Queued | GhCheckState::Passed | GhCheckState::Skipped => "hn.PeekCheckQueued",
    }
}

/// The list's rows for `c` at `now`: a row each check not passed (in [`checks::listed`]'s order, keyed by its place in
/// the answer so a row keeps its node while its state moves), then the folded rest; or why there are none.
fn check_rows(c: &GhChecks, now: i64) -> CheckRows using alloc: Alloc<'_> {
    let mut rows = LinearGuard::new(CapVec::new(), move |rows| drop_check_rows(rows, alloc));
    if !c.error.is_empty() {
        rows.push((said("why", alloc), "hn.PeekMeta", CheckRow::Why(said(&c.error, alloc))));
        return LinearGuard::dismiss(rows);
    }
    for (j, k) in checks::listed(c.checks.as_slice(), alloc).iter() {
        let step = if k.state == GhCheckState::Running { k.step.as_str() } else { "" };
        let mut tip = Said::new();
        for part in [k.workflow.as_str(), k.name.as_str(), step] {
            if part.is_empty() {
                continue;
            }
            if !tip.is_empty() {
                tip.push_str(" \u{b7} ");
            }
            tip.push_str(part);
        }
        let row = CheckRow::Check {
            name: said(&k.name, alloc),
            step: said(step, alloc),
            time: checks::elapsed(k, now).map_or_else(Said::new, |s| checks::clock(s, alloc)),
            tip,
            action: if k.url.is_empty() { Said::new() } else { text_in(alloc, |o| o.str("web:open:").str(&k.url)) },
        };
        rows.push((text_in(alloc, |o| o.str("c").int(*j)), check_prefab(k.state), row));
    }
    if let Some(words) = checks::folded(c.checks.as_slice(), c.total, alloc) {
        rows.push((said("rest", alloc), "hn.PeekChecksFolded", CheckRow::Folded(words)));
    }
    LinearGuard::dismiss(rows)
}

/// Fill one row of the checks' list.
fn fill_check(v: View<'_>, r: &CheckRow) {
    match r {
        CheckRow::Check { name, step, time, tip, action } => {
            for (part, words) in [("name", name), ("step", step), ("time", time)] {
                if let Some(p) = v.part(part) {
                    p.text(words);
                }
            }
            set_if(v, Tooltip { text: tip.as_str().into() });
            set_if(v, Action { name: action.as_str().into() });
        }
        CheckRow::Folded(words) => {
            if let Some(l) = v.part("label") {
                l.text(words);
            }
        }
        CheckRow::Why(words) => {
            v.text(words);
        }
    }
}

/// The running dot's breath (`hn.chat_status.running`'s, src/look.rs) on mark `m` while a check runs, none once none
/// does, so nothing moves on a card whose checks are done. The scene is compiled in, so a missing one is a bug.
fn breathe(m: View<'_>, on: bool) {
    use crate::look::Breath;
    let e = m.entity();
    match (on, e.has(Breath::id())) {
        (true, false) => {
            let Some(running) = view::prefab(e.world(), "hn.chat_status.running").and_then(|p| p.try_cloned::<&Breath>()) else {
                eprintln!("harness-native: hn.chat_status.running has no Breath (scene/widgets/chat_status.flecs)");
                return;
            };
            m.set(running);
        }
        (false, true) => _ = e.remove(Breath::id()),
        (true, true) | (false, false) => {}
    }
}

/// One line of a card.
enum Line {
    Words(Said),
    /// A file's lines from where the place points, and the file (its language colours them).
    Code { text: Said, file: Said },
    /// A description as markdown: its blocks as the transcript's rows draw them (hn.PeekMarkdown holds them).
    Markdown(Said),
    /// The title, strong, flush left.
    Title(Said),
    /// The header row: an icon in an ink (a pull request's state's; None: the look's) and where the thing is.
    Site { glyph: Said, ink: Option<Fill>, name: Said },
    /// The header row of a file or a folder: its kind's drawing and its path.
    Art { drawing: &'static str, name: Said },
    /// A folder's entries: each its row's key, its kind's drawing and its name.
    Entries(Entries),
    /// The header row of a page with a favicon (a local picture) and its site.
    Favicon { picture: Said, name: Said },
    /// A pull request's or issue's state: its pill, its checks' mark (breathing while one runs) and words, and the rows
    /// of its checks' list (empty while the list is shut).
    State { label: &'static str, ink: Fill, mark: Option<(Said, Fill)>, checks: Said, running: bool, rows: CheckRows },
    Image(Said),
    /// The live view of the page, by its Media key (only once a browser host made one).
    Page(u64),
}

/// A card's lines: each its key, its prefab and its line.
type Lines = CapVec<(&'static str, &'static str, Line)>;

type Entries = CapVec<(Said, &'static str, Said)>;

impl<'a> DropWith<Alloc<'a>> for Line {
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Words(text) | Self::Markdown(text) | Self::Title(text) | Self::Image(text)
            | Self::Art { name: text, .. } => text.drop_with(alloc),
            Self::Code { text, file } => (text, file).drop_with(alloc),
            Self::Site { glyph, name, .. } => (glyph, name).drop_with(alloc),
            Self::Entries(entries) => entries.drop_with_fn(alloc, |(key, _, name)| (key, name).drop_with(alloc)),
            Self::Favicon { picture, name } => (picture, name).drop_with(alloc),
            Self::State { mark, checks, rows, .. } => {
                if let Some((glyph, _)) = mark {
                    glyph.drop_with(alloc);
                }
                checks.drop_with(alloc);
                drop_check_rows(rows, alloc);
            }
            Self::Page(_) => {}
        }
    }
}

/// A card's header row: `icon` (a glyph, in `ink` or the look's, or a file kind's drawing in its own colours) and where
/// the thing is.
fn header(icon: &ChipIcon, ink: Option<Fill>, name: Said, alloc: Alloc<'_>) -> (&'static str, &'static str, Line) {
    match icon {
        ChipIcon::Glyph(glyph, _) => ("site", "hn.PeekSiteGlyph", Line::Site { glyph: said(glyph, alloc), ink, name }),
        ChipIcon::Drawing(drawing) => ("site", "hn.PeekSiteArt", Line::Art { drawing: *drawing, name }),
    }
}

/// Every words node under `e` in a card's type (`body`'s size and line, each node's own role, weight and boldness kept):
/// the transcript's rows drawn smaller, on a card.
fn card_type(e: EntityView<'_>, body: TextStyle) {
    if let Some(s) = e.try_cloned::<&TextStyle>() {
        let want = TextStyle { size: body.size, line: body.line, ..s };
        if want != s {
            e.set(want);
        }
    }
    e.each_child(|c| card_type(c, body));
}

/// `v`'s `c`, set only when it differs.
fn set_if<T: harness_native_flecs::prelude::ComponentId + Clone + PartialEq>(v: View<'_>, c: T) {
    if v.entity().try_cloned::<&T>() != Some(c.clone()) {
        v.set(c);
    }
}

/// A GitHub item's card: a header of its icon in its state's ink and `owner/repo #n`, its title, its state and checks
/// (what is left of them once they are known one by one, their list while it is open), who and how much, its
/// description's start. Before an answer: asking; after a failure: the error, naming it.
fn gh_lines(w: WorldRef<'_>, tag: &Tag, r: &GhRef, it: Option<&GhItem>, at: &Checks<'_>, dark: bool, out: &mut Lines) using alloc: Alloc<'_> {
    let icon = vocab::icon(w, tag, dark);
    let component = component_of(r.kind);
    let fill_of = |path: &str| w.try_lookup(path).and_then(|e| e.try_cloned::<&Fill>());
    let name = text_in(alloc, |o| o.str(&r.repo).str(" #").int(r.n));
    let Some(it) = it.filter(|it| it.error.is_empty()) else {
        let ink = fill_of(&vocab_path(component, "unknown", alloc));
        out.push(header(&icon, ink, name, alloc));
        let why = said(it.map_or("Asking GitHub…", |it| it.error.as_str()), alloc);
        out.push(("why", "hn.PeekMeta", Line::Words(why)));
        return;
    };
    let state = it.state.map(state_name);
    let ink = state.and_then(|s| fill_of(&vocab_path(component, s, alloc)));
    out.push(header(&icon, ink, name, alloc));
    out.push(("title", "hn.PeekTitle", Line::Title(said(&it.title, alloc))));
    if let (Some(s), Some(ink)) = (it.state, ink) {
        let label = match s {
            GhState::Open => "Open",
            GhState::Draft => "Draft",
            GhState::Merged => "Merged",
            GhState::Closed => "Closed",
            GhState::NotPlanned => "Not planned",
        };
        // The card's mark is the check, the cross or the dot (the mark's `card` child); the chip's is a dot.
        let mark = it.ci.and_then(|c| {
            let e = w.try_lookup(&vocab_path("marks", ci_name(c), alloc))?;
            let fill = e.try_cloned::<&Fill>()?;
            let g = said(e.lookup_child("card")?.try_cloned::<&harness_native_ui_text_api::InlineRef>()?.glyph.as_str(), alloc);
            Some((g, fill))
        });
        // One by one once the daemon has them (asked only while some run or failed); until then the rollup's word.
        let known = at.known.filter(|_| matches!(it.ci, Some(GhCi::Pending | GhCi::Failure)));
        let checks = match (known.filter(|c| c.error.is_empty()), it.ci) {
            (Some(c), _) => checks::summary(c.checks.as_slice(), c.total, at.now, alloc),
            (None, Some(GhCi::Success)) => said("All checks passed", alloc),
            (None, Some(GhCi::Failure)) => said("Checks failed", alloc),
            (None, Some(GhCi::Pending)) => said("Checks running", alloc),
            (None, None) if r.kind == GhKind::Pr => said("No checks", alloc),
            (None, None) => Said::new(),
        };
        // The mark breathes while anything is unfinished: the frames that keep coming tick the times it shows.
        let running = known.map_or(it.ci == Some(GhCi::Pending), GhChecks::unfinished);
        let rows = match known.filter(|_| at.open) {
            Some(c) => check_rows(c, at.now),
            None => CapVec::new(),
        };
        out.push(("state", "hn.PeekState", Line::State { label, ink, mark, checks, running, rows }));
    }
    // Who and how much: `author · +12 −3`.
    let pr = r.kind == GhKind::Pr;
    if !it.author.is_empty() || pr {
        let meta = text_in(alloc, |o| {
            o.str(&it.author);
            if pr {
                if !it.author.is_empty() {
                    o.str(" \u{b7} ");
                }
                o.str("+").int(it.additions).str(" \u{2212}").int(it.deletions);
            }
            o
        });
        out.push(("meta", "hn.PeekMeta", Line::Words(meta)));
    }
    let body = first_markdown(&it.body, if at.expand { 12 } else { 6 });
    if !body.is_empty() {
        out.push(("body", "hn.PeekMarkdown", Line::Markdown(body)));
    } else {
        body.drop_with(alloc);
    }
}

/// A page's card: a header of its favicon (else `globe`) and its site, its title flush left, its description, its
/// picture only when it has one, its live view only when a browser host made one; asking, or its error.
fn page_lines(url: &str, page: Option<&PageMeta>, globe: &ChipIcon, view: Option<&PageView>, out: &mut Lines) using alloc: Alloc<'_> {
    let host = harness_native_ui_inline::host(url);
    let Some(p) = page.filter(|p| p.error.is_empty()) else {
        out.push(header(globe, None, said(host, alloc), alloc));
        out.push(("title", "hn.PeekTitle", Line::Title(said(harness_native_ui_inline::bare(url), alloc))));
        let why = said(page.map_or("Fetching the page…", |p| p.error.as_str()), alloc);
        out.push(("why", "hn.PeekMeta", Line::Words(why)));
        return;
    };
    let site = said(if p.site.is_empty() { host } else { p.site.as_str() }, alloc);
    if p.icon.is_empty() {
        out.push(header(globe, None, site, alloc));
    } else {
        out.push(("site", "hn.PeekSite", Line::Favicon { picture: said(&p.icon, alloc), name: site }));
    }
    let title = if p.title.is_empty() { harness_native_ui_inline::bare(url) } else { p.title.as_str() };
    out.push(("title", "hn.PeekTitle", Line::Title(said(title, alloc))));
    if !p.description.is_empty() {
        out.push(("body", "hn.PeekBody", Line::Words(said(&p.description, alloc))));
    }
    if !p.image.is_empty() {
        out.push(("image", "hn.PeekImage", Line::Image(said(&p.image, alloc))));
    }
    if let Some(v) = view.filter(|v| v.ready) {
        out.push(("page", "hn.PeekPage", Line::Page(v.key)));
    }
}

/// The first `n` lines with words of a markdown description, as markdown (its HTML comments, which GitHub's templates
/// leave, out): what a card renders as the transcript's rows.
fn first_markdown(s: &str, n: usize) -> Said using alloc: Alloc<'_> {
    let mut out = Said::new();
    let mut count = 0;
    let mut blank = false;
    let mut comment = false;
    for l in s.lines() {
        let t = l.trim();
        if comment || t.starts_with("<!--") {
            comment = !t.contains("-->");
            continue;
        }
        if t.is_empty() {
            blank = true;
            continue;
        }
        if count == 0 {
            out.push_str(t);
        } else {
            out.push_str(if blank { "\n\n" } else { "\n" });
            out.push_str(l.trim_end());
        }
        count += 1;
        blank = false;
        if count >= n {
            break;
        }
    }
    out
}

/// `lines` joined by newlines.
fn joined_lines<'a>(lines: impl Iterator<Item = &'a str>) -> Said using alloc: Alloc<'_> {
    let mut out = Said::new();
    for (i, l) in lines.enumerate() {
        if i > 0 {
            out.push('\n');
        }
        out.push_str(l);
    }
    out
}

/// What a path's card shows of its place, read once and kept with the chat.
pub(super) enum Peeked {
    /// A file's first lines, in the code face.
    Text(Said),
    /// A quiet line: why the place could not be read (naming it), that a file is binary, that a folder is empty.
    Note(Said),
    /// A folder's first entries (each its row's key, its kind's drawing and its name) and how many more it has.
    Folder { entries: Entries, more: usize },
}

impl<'a> DropWith<Alloc<'a>> for Peeked {
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Text(text) | Self::Note(text) => text.drop_with(alloc),
            Self::Folder { entries, .. } => entries.drop_with_fn(alloc, |(key, _, name)| (key, name).drop_with(alloc)),
        }
    }
}

/// `path: why` for a place that could not be read.
fn unread(path: &str, why: &std::io::Error, alloc: Alloc<'_>) -> Peeked {
    Peeked::Note(text_in(alloc, |out| out.str(path).str(": ").put_display(why)))
}

/// `bytes` as text, each run that is not UTF-8 one U+FFFD (as `String::from_utf8_lossy`).
fn lossy(bytes: &[u8]) -> Said using alloc: Alloc<'_> {
    let mut out = Said::with_capacity(bytes.len().min(16 << 10));
    for chunk in bytes.utf8_chunks() {
        out.push_str(chunk.valid());
        if !chunk.invalid().is_empty() {
            out.push('\u{fffd}');
        }
    }
    out
}

/// What a path target (`<line>:<path>` from that line) shows: a file's first `n` lines from there, a folder's first
/// `entries` entries; what could not be read says why, naming it.
///
/// A driver over the file system: it reads `std::fs` in place (AMBIENT, the app holds no `fs` grant yet; see the
/// report's `App.fs`).
pub(super) fn peek_place(target: &str, n: usize, entries: usize) -> Peeked using alloc: Alloc<'_> {
    let (from, path) = match target.split_once(':') {
        Some((l, p)) => l.parse::<usize>().map_or((1, target), |line| (line.max(1), p)),
        None => (1, target),
    };
    let meta = match std::fs::metadata(path) {
        Ok(m) => m,
        Err(e) => return unread(path, &e, alloc),
    };
    if meta.is_dir() {
        return folder(path, entries);
    }
    use std::io::Read;
    let f = match std::fs::File::open(path) {
        Ok(f) => f,
        Err(e) => return unread(path, &e, alloc),
    };
    // Bounded: FILE_PEEK_BYTES, more for a line further in (a window's worth a 200 lines, at most 64), never the whole of
    // a large file. A std `Vec`: `Read::read_to_end` fills one (the driver seam).
    let mut buf = Vec::new();
    let limit = FILE_PEEK_BYTES * (1 + u64::try_from(from).unwrap_or(u64::MAX) / 200).min(64);
    if let Err(e) = f.take(limit).read_to_end(&mut buf) {
        return unread(path, &e, alloc);
    }
    if buf.iter().take(4096).any(|&b| b == 0) {
        return Peeked::Note(text_in(alloc, |out| out.str("Binary, ").int(meta.len()).str(" bytes")));
    }
    let text = lossy(&buf);
    let shown = joined_lines(text.lines().skip(from - 1).take(n));
    text.drop_with(alloc);
    Peeked::Text(shown)
}

/// A folder's entries the Finder's way: hidden ones left out, folders first (a link to a folder counts as one), then by
/// name whatever its case; the first `n`, each with its kind's drawing. A driver over the file system, as
/// [`peek_place`].
fn folder(path: &str, n: usize) -> Peeked using alloc: Alloc<'_> {
    let read = match std::fs::read_dir(path) {
        Ok(d) => d,
        Err(e) => return unread(path, &e, alloc),
    };
    // Each entry: a file (not a folder), its name.
    let mut all = LinearGuard::new(CapVec::new(), move |v: CapVec<(bool, Said)>| {
        v.drop_with_fn(alloc, |(_, name)| name.drop_with(alloc));
    });
    for e in read.filter_map(Result::ok) {
        let name = e.file_name();
        let name = name.to_string_lossy();
        if name.starts_with('.') {
            continue;
        }
        let dir = e.file_type().is_ok_and(|t| t.is_dir() || (t.is_symlink() && e.path().is_dir()));
        all.push((!dir, said(&name, alloc)));
    }
    if all.is_empty() {
        return Peeked::Note(said("Empty folder", alloc));
    }
    // Folders first, then by the name whatever its case, then by the name as written.
    // A fn, not a closure: its result borrows its argument, which a closure's inferred return type cannot name
    // (`|s: &str| s.chars()..` is refused by rustc too: E0521/"lifetime may not live long enough").
    fn folded(s: &str) -> impl Iterator<Item = char> + '_ {
        s.chars().flat_map(char::to_lowercase)
    }
    // Reverse order so popping moves the first names without shifting the tail.
    all.sort_unstable_by(|(fb, b), (fa, a)| fa.cmp(fb).then_with(|| folded(a).cmp(folded(b))).then_with(|| a.cmp(b)));
    let more = all.len().saturating_sub(n);
    let take = all.len().min(n);
    let mut entries = CapVec::with_capacity(take.min(256));
    for (i, (file, name)) in core::iter::from_fn(|| all.pop()).take(take).enumerate() {
        let drawing = files::drawing(files::kind_at(&name, !file));
        entries.push((text_in(alloc, |o| o.str("e").int(i)), drawing, name));
    }
    Peeked::Folder { entries, more }
}
