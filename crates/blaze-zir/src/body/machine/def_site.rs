//! Where a local or a label a body-local `macro_rules!` template names resolves: at the
//! definition.
//!
//! The Reference, "Macros By Example", Hygiene: "Macros by example have mixed-site hygiene.
//! This means that loop labels, block labels, and local variables are looked up at the macro
//! definition site while other symbols are looked up at the macro invocation site." So in
//!
//! ```text
//! fn decode(log: &Log, block: u64) -> Result<..> {
//!     macro_rules! ignored { ($e:ty, $n:literal) => {{ decode_event::<$e>(log, $n, block)?; .. }} }
//!     .. ignored!(A, "A") ..
//! }
//! ```
//!
//! (tempo's `zone_checker::l1::events::decode_portal_event`) the template's `log` and `block`
//! are the parameters: they are in scope where `ignored!` is written. And in
//! `macro_rules! m { () => { y } } let y = 1; m!()` the template's `y` is no local: no `y` is
//! in scope at the definition, and the caller's `let y` written after it is not seen.
//!
//! How the lowering does it. A name is bound and looked up by its key
//! ([`Machine::local_key`]: its hash and its local hygiene, blaze-expand's `body` module). An
//! expansion's own tokens carry a nonzero local hygiene, so a template's `log` is keyed apart
//! from the parameter's `log` (hygiene 0): its own `let`s see it, nothing of the caller's does.
//! That half is right; the other half is the definition site. Each local hygiene is noted, at
//! the expansion whose words first carry it, with the definition that expansion came from
//! ([`TemplateSite`]): for a `macro_rules!` the body wrote, how many locals were bound and how
//! many loops and labelled blocks were open when it was written, and the hygiene of the text
//! that wrote it; for any other macro, none (a macro defined outside the body sees none of
//! its locals). A lookup of a name of hygiene `h` first asks its own key (the expansion's own
//! bindings and labels); failing that, it asks again with the definition's hygiene, among the
//! bindings and labels that existed at the definition only. That strips one expansion at a
//! time, as many times as definitions nest (a work list, bounded by the sites noted). A name
//! passed in as `$x` keeps the hygiene of the text that wrote it (0 for the caller's own), so
//! it resolves where the caller wrote it, unchanged.
//!
//! Why "the locals bound at the definition" is a count: `locals` is a stack, a `macro_rules!`
//! is in textual scope only until its block closes ([`Machine::local_macro_count`]), and nothing
//! bound before it is popped while its block is open, so the bindings it sees are exactly
//! the stack's first `locals` entries; a later binding of the same name sits above them and
//! is skipped by its `prev` link. The same holds for `entries` and labels.

use super::{
    DiagKind, Guarded, Machine, MacroBody, NONE, NameIdx, PatId, Range, cap, guard, u32_to_usize,
};

/// One local hygiene's definition: what a template of that hygiene sees.
#[derive(Clone, Copy, Debug)]
pub(super) struct TemplateSite {
    /// The local hygiene of the text that wrote the `macro_rules!`: 0 when the item's own
    /// text did, else that expansion's.
    pub(super) outer: u64,
    /// How many of the machine's `locals` were bound at the definition: the bindings a
    /// template sees. 0 for a macro the body did not define.
    pub(super) locals: u32,
    /// How many of the machine's `entries` (loops, labelled blocks) were open at the
    /// definition: the labels a template sees. 0 for a macro the body did not define.
    pub(super) entries: u32,
}

/// The key a name of hash `hash` and local hygiene `hygiene` is bound and looked up by.
pub(super) fn keyed(hash: u64, hygiene: u64) -> u64 {
    match hygiene {
        0 => hash,
        hygiene => hash ^ hygiene.rotate_left(17),
    }
}

impl<'t, 's> Machine<'t, '_, '_, 's> {
    /// Exclude the optional trailing semicolon and, for a written rules macro,
    /// the outer delimiters. Generated definitions use token coordinates.
    pub(super) fn macro_body(&self, name: Range, item: Range, macro2: bool) -> Option<MacroBody> {
        let raw = self.text().get(u32_to_usize(name.end)..u32_to_usize(item.end))?;
        let trimmed = raw.trim_start();
        let start = name.end.checked_add(u32::try_from(raw.len().checked_sub(trimmed.len())?).ok()?)?;
        let trimmed = trimmed.trim_end();
        let body = if macro2 { trimmed } else { trimmed.strip_suffix(';').map_or(trimmed, str::trim_end) };
        let end = start.checked_add(u32::try_from(body.len()).ok()?)?;
        if body.is_empty() {
            return None;
        }
        if u32_to_usize(end) > self.text.len() {
            let words = &self.buffers.0.words;
            let first = words.partition_point(|w| w.text.start < start);
            let past = words.partition_point(|w| w.text.start < end);
            let span = words.get(first..past)?;
            let (a, b) = (span.first()?, span.last()?);
            if a.expansion != b.expansion || a.token >= b.end {
                return None;
            }
            return Some(MacroBody::Generated { expansion: a.expansion, start: a.token, end: b.end });
        }
        if macro2 {
            return Some(MacroBody::Written(Range::new(start, end)));
        }
        body.get(1..body.len().checked_sub(1)?)?;
        Some(MacroBody::Written(Range::new(start.checked_add(1)?, end.checked_sub(1)?)))
    }

    /// Build a visible definition once. Only the item's immutable text and the feed's
    /// stable copies may be borrowed across growth of the expansion and mark columns.
    pub(in crate::body) fn local_macro<'b>(
        &self, index: usize, generated: &'b cap::SharedSegs<Guarded<'s, cap::String>>,
        starts: &'b [u32], bytes: &'b [u8],
    ) -> crate::body::LocalMacro<'b>
    where
        't: 'b,
    {
        use crate::body::{InputMarks, LocalForm, LocalMacro};
        use blaze_expand::origin_column::MARK;
        let invalid = || LocalMacro { name: "", form: LocalForm::Rules { text: "", marks: InputMarks::NONE } };
        let Some(&l) = self.buffers.0.local_macros.get(index) else { return invalid() };
        match l.body {
            MacroBody::Written(r) => {
                let first = starts.partition_point(|&s| s < r.start);
                let past = starts.partition_point(|&s| s < r.end);
                let Some(starts) = starts.get(first..past) else { return invalid() };
                let Some(bytes) = bytes.get(first.saturating_mul(MARK)..past.saturating_mul(MARK)) else { return invalid() };
                let marks = InputMarks::new(r.start, starts, bytes);
                let Some(text) = r.get(self.text) else { return invalid() };
                let Some(name) = l.name.get(self.text) else { return invalid() };
                let form = if l.macro2 { LocalForm::Macro2 { text, marks } } else { LocalForm::Rules { text, marks } };
                LocalMacro { name, form }
            }
            MacroBody::Generated { expansion, start, end } => {
                let form = if l.macro2 {
                    LocalForm::Macro2Expanded { expansion, start, end }
                } else {
                    LocalForm::RulesExpanded { expansion, start, end }
                };
                let Some(text) = l.name.get(self.text()) else { return invalid() };
                let Some(mut appender) = generated.appender() else { return invalid() };
                let slot = with alloc = self.scratch {
                    let name = guard(cap::String::from_str(text), self.scratch);
                    appender.push(name)
                };
                let Some(name) = generated.get(slot) else { return invalid() };
                LocalMacro { name: name.as_str(), form }
            }
        }
    }

    /// Notes the definition site of each local hygiene `words` (an expansion,
    /// just appended) carry first: see the module's doc. Each template token's `outer` hygiene
    /// comes from its own [`blaze_expand::BodyWord::parent_hygiene`] (the hygiene it carried
    /// before this expansion), because a macro-generated local macro mixes outer-macro template
    /// tokens and call-site substituted tokens (e.g. `matchit`'s `backtracker!` passing `'walk`
    /// and local idents into `macro_rules! try_backtrack`).
    pub(super) fn note_templates(&mut self, local: Option<usize>, words: &[blaze_expand::BodyWord]) {
        let (locals, entries) = match local.and_then(|i| self.buffers.0.local_macros.get(i)) {
            Some(l) => (l.locals, l.entries),
            None => (0, 0),
        };
        let mut last = 0u64;
        for w in words {
            if w.hygiene == 0 || w.hygiene == last {
                continue;
            }
            let Some(outer) = w.parent_hygiene else {
                continue;
            };
            last = w.hygiene;
            if self.buffers.0.template_sites.contains_key(&w.hygiene) {
                continue;
            }
            with alloc = self.scratch {
                self.buffers.0.template_sites.insert(w.hygiene, TemplateSite { outer, locals, entries });
            }
        }
    }

    #[inline]
    #[blaze::max_complexity(O(1))]
    fn template_site(&self, hygiene: u64) -> Option<TemplateSite> {
        self.buffers.0.template_sites.get(&hygiene).copied()
    }

    /// The name `name`'s hash and its local hygiene.
    fn hash_and_hygiene(&self, name: NameIdx) -> Option<(u64, u64)> {
        let hash = *self.out.buffers.0.names.get(u32_to_usize(name.0))?;
        let range = self.out.buffers.0.name_ranges.get(u32_to_usize(name.0))?;
        Some((hash, self.hygiene_at(range.start)))
    }

    /// The innermost binding of key `key` among the first `below` of `locals`, inside the
    /// barrier.
    fn bound_below(&self, key: u64, below: usize) -> Option<PatId> {
        let mut at = *self.buffers.0.top.get(&key)?;
        loop {
            if at == NONE {
                return None;
            }
            if u32_to_usize(at) < below {
                break;
            }
            let prev = self.buffers.0.locals.get(u32_to_usize(at))?.prev;
            if prev >= at {
                return None;
            }
            at = prev;
        }
        let local = self.buffers.0.locals.get(u32_to_usize(at))?;
        (at >= self.barrier).then_some(PatId(local.pat))
    }

    /// The binding the local name `name` resolves to: its own hygiene's, else the one in
    /// scope at the definition that wrote it (the module's doc).
    pub(crate) fn lookup_name(&self, name: NameIdx) -> Option<PatId> {
        let (hash, mut hygiene) = self.hash_and_hygiene(name)?;
        let mut below = self.buffers.0.locals.len();
        // Each step goes to an earlier definition's hygiene: at most one per site noted.
        for _ in 0..=self.buffers.0.template_sites.len() {
            if let Some(pat) = self.bound_below(keyed(hash, hygiene), below) {
                return Some(pat);
            }
            if hygiene == 0 {
                return None;
            }
            let site = self.template_site(hygiene)?;
            if site.locals == 0 {
                return None;
            }
            hygiene = site.outer;
            below = below.min(u32_to_usize(site.locals));
        }
        None
    }

    /// The entry the label `name` of a `break` or `continue` leaves: its own hygiene's, else
    /// one open at the definition that wrote it (the module's doc).
    pub(super) fn find_label(&self, name: NameIdx, want_loop: bool) -> Result<usize, DiagKind> {
        let (hash, mut hygiene) = self.hash_and_hygiene(name).ok_or(DiagKind::UndeclaredLabel)?;
        let mut below = self.buffers.0.entries.len();
        for _ in 0..=self.buffers.0.template_sites.len() {
            match self.find_entry(keyed(hash, hygiene), want_loop, below) {
                Err(DiagKind::UndeclaredLabel) => {}
                Ok(entry) => return Ok(entry),
                Err(diag) => return Err(diag),
            }
            if hygiene == 0 {
                break;
            }
            let Some(site) = self.template_site(hygiene) else { break };
            if site.entries == 0 {
                break;
            }
            hygiene = site.outer;
            below = below.min(u32_to_usize(site.entries));
        }
        Err(DiagKind::UndeclaredLabel)
    }
}
