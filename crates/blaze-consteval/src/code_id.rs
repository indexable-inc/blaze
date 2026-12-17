//! Inputs to `blaze_code_id` before monomorphization. The two front ends
//! expose different source stores. Both close over the defining crate's
//! resolved links, including implementations and initializers which need
//! not have been type checked when the intrinsic runs.

use blaze_ids::{ContentId, Hasher};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};
use blaze_typeck::ItemKey;
use core::marker::PhantomData;
use core::ops::Deref;

/// The containing read list owns the grant for all of its decoded literals.
pub struct MacroText<'a>(String, PhantomData<&'a str>);

impl Deref for MacroText<'_> {
    type Target = String;

    fn deref(&self) -> &String {
        &self.0
    }
}

/// Inputs of an active item's body before the compiler requests its lowering.
pub enum MacroInput<'a> {
    Include(MacroText<'a>),
    Source(MacroText<'a>),
    Env(MacroText<'a>),
}

/// Immutable so individual literals cannot be removed from their teardown context.
pub struct MacroInputs<'a>(Vec<MacroInput<'a>>, Alloc<'a>);

impl<'a> Deref for MacroInputs<'a> {
    type Target = [MacroInput<'a>];

    fn deref(&self) -> &Self::Target {
        self.0.as_slice()
    }
}

impl Drop for MacroInputs<'_> {
    fn drop(&mut self) {
        let reads = replace_linear(&mut self.0, Vec::new());
        reads.drop_with_fn(self.1, |read| {
            let (MacroInput::Include(text) | MacroInput::Source(text) | MacroInput::Env(text)) = read;
            text.0.drop_with(self.1);
        });
    }
}

/// Skip documentation attributes whose Markdown includes need not be in a
/// source pack. Return the first token of any other attribute to the caller.
/// `Some(None)` means EOF. An unterminated doc attribute returns `None`.
fn next_code_token<'t>(tokens: &mut impl Iterator<Item = &'t str>) -> Option<Option<&'t str>> {
    let mut word = tokens.next();
    while word == Some("#") {
        word = tokens.next();
        if word == Some("!") {
            word = tokens.next();
        }
        if word == Some("[") {
            word = tokens.next();
            if word != Some("doc") {
                continue;
            }
            let mut depth = 1usize;
            while depth != 0 {
                let token = tokens.next()?;
                if token == "[" {
                    depth = depth.checked_add(1)?;
                } else if token == "]" {
                    depth -= 1;
                }
            }
            word = tokens.next();
        }
    }
    Some(word)
}

/// A matcher sees every token, including attributes and nested invocations.
/// Only an adjacent identifier, bang and opening delimiter start a token tree.
#[derive(Default)]
struct MacroNesting {
    arguments: usize,
    identifier: bool,
    bang: bool,
}

impl MacroNesting {
    fn next<'t>(&mut self, tokens: &mut impl Iterator<Item = &'t str>) -> Option<Option<&'t str>> {
        let word = if self.arguments == 0 { next_code_token(tokens)? } else { tokens.next() };
        let Some(word) = word else { return Some(None) };
        if matches!(word, "(" | "[" | "{") && (self.bang || self.arguments != 0) {
            self.arguments = self.arguments.checked_add(1)?;
        } else if matches!(word, ")" | "]" | "}") {
            self.arguments = self.arguments.saturating_sub(1);
        }
        self.bang = self.identifier && word == "!";
        // Keep possible macro names conservative across editions, including
        // `gen` before 2024 and reserved words the scanner has always tracked.
        self.identifier = word.starts_with("r#")
            || (word != "_" && word.starts_with(|c: char| c == '_' || c.is_alphabetic())
                && (!blaze_comptime::is_rust_keyword(word)
                    || matches!(word, "gen" | "abstract" | "final" | "macro" | "override" | "priv" | "typeof" | "unsized" | "virtual")));
        Some(Some(word))
    }
}

/// Conservative name graph for host reads introduced by macros. Only a
/// body call can demand a deferred expansion. References in a template or
/// renamed import carry that demand transitively, including through cycles.
/// Equal spellings in unrelated scopes can cause a refusal, never a hit.
pub struct DeferredReads<'a> {
    callers: blaze_hash::HashMap<ContentId, Vec<ContentId>, Alloc<'a>>,
    deferred: blaze_hash::HashSet<ContentId, Alloc<'a>>,
    opaque: blaze_hash::HashSet<ContentId, Alloc<'a>>,
    pending: Vec<ContentId>,
}

impl Drop for DeferredReads<'_> {
    fn drop(&mut self) {
        // The graph can be discarded before complete(). Its table owns the
        // allocator shared by the worklist and every adjacency list.
        let alloc = *self.callers.allocator();
        replace_linear(&mut self.pending, Vec::new()).drop_with(alloc);
        for (_, aliases) in self.callers.drain() {
            aliases.drop_with(alloc);
        }
    }
}

impl<'a> DeferredReads<'a> {
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self {
            callers: blaze_hash::HashMap::new_in(alloc),
            deferred: blaze_hash::HashSet::new_in(alloc),
            opaque: blaze_hash::HashSet::new_in(alloc),
            pending: Vec::new(),
        }
    }

    fn symbol(name: &str) -> ContentId {
        ContentId::of("blaze code identity macro name 1", name.strip_prefix("r#").unwrap_or(name).as_bytes())
    }

    pub fn opaque(&mut self, name: &str) -> Option<()> {
        self.opaque.try_reserve(1).ok()?;
        let key = Self::symbol(name);
        if self.opaque.insert(key) {
            with alloc = *self.callers.allocator() { self.pending.try_push(key).ok() }?;
        }
        Some(())
    }

    pub fn alias(&mut self, original: &str, alias: &str) -> Option<()> {
        if matches!(original.strip_prefix("r#").unwrap_or(original), "include" | "include_str" | "include_bytes" | "env" | "option_env") {
            return self.opaque(alias);
        }
        self.edge(Self::symbol(original), Self::symbol(alias))
    }

    fn edge(&mut self, original: ContentId, alias: ContentId) -> Option<()> {
        self.callers.try_reserve(1).ok()?;
        let alloc = *self.callers.allocator();
        let aliases = self.callers.entry(original).or_insert_with(Vec::new);
        with alloc = alloc { aliases.try_push(alias).ok() }
    }

    /// Merge only units in the requested closure. Imported templates can
    /// expand in another crate whose environment or include root differs.
    pub fn merge(&mut self, other: &DeferredReads<'_>) -> Option<()> {
        self.deferred.try_reserve(other.deferred.len()).ok()?;
        for &name in other.deferred.iter() {
            self.deferred.insert(name);
        }
        self.opaque.try_reserve(other.opaque.len()).ok()?;
        for &name in other.opaque.iter() {
            if self.opaque.insert(name) {
                with alloc = *self.callers.allocator() { self.pending.try_push(name).ok() }?;
            }
        }
        for (&original, aliases) in other.callers.iter() {
            for &alias in aliases.iter() {
                self.edge(original, alias)?;
            }
        }
        Some(())
    }

    pub fn template<'t>(&mut self, name: &str, tokens: impl Iterator<Item = &'t str>) -> Option<()> {
        self.calls(Some(name), tokens, false)
    }

    pub fn body<'t>(&mut self, tokens: impl Iterator<Item = &'t str>) -> Option<()> {
        self.calls(None, tokens, false)
    }

    /// Use only with the inventory of the crate in which this body expands.
    pub fn body_with_environment<'t>(
        &mut self,
        tokens: impl Iterator<Item = &'t str>,
        environment: HashedEnvironment,
    ) -> Option<()> {
        environment.0?;
        self.calls(None, tokens, true)
    }

    fn calls<'t>(
        &mut self,
        template: Option<&str>,
        tokens: impl Iterator<Item = &'t str>,
        hashed_environment: bool,
    ) -> Option<()> {
        // Bound the underlying stream so skipped attributes also spend fuel.
        // Probe the tail afterwards: a truncated prefix is never a complete scan.
        let mut source = tokens.fuse();
        let mut tokens = source.by_ref().take(usize::try_from(crate::Limits::DEFAULT.steps).ok()?).peekable();
        let mut previous = "";
        let mut nesting = MacroNesting::default();
        let mut in_use = false;
        while let Some(word) = nesting.next(&mut tokens)? {
            // A held block has no crate-level decls. Read its imports from
            // the current tokens, including grouped and chained renames.
            // Keep scanning the entire tree: calls may precede the import.
            match word {
                "use" if tokens.peek() != Some(&"<") => in_use = true,
                ";" => in_use = false,
                "as" if in_use && previous != "self" => {
                    let alias = tokens.peek().copied()?;
                    if alias != "_" {
                        self.alias(previous, alias)?;
                    }
                }
                _ => {}
            }
            let word = word.strip_prefix("r#").unwrap_or(word);
            previous = word;
            // Even the name in a nested literal call can be captured and
            // re-invoked with a different argument by the outer matcher.
            if nesting.arguments != 0 {
                if !word.starts_with(|c: char| c == '_' || c.is_alphabetic()) {
                    continue;
                }
                // A forwarded env builtin can only observe the hashed inventory.
                // Still track the name below in case it denotes another macro.
                if matches!(word, "include" | "include_str" | "include_bytes")
                    || (!hashed_environment && matches!(word, "option_env" | "env"))
                {
                    self.opaque(template?)?;
                    continue;
                }
            } else if tokens.peek() != Some(&"!") {
                continue;
            }
            if let Some(caller) = template {
                self.alias(word, caller)?;
            } else {
                self.deferred.try_reserve(1).ok()?;
                self.deferred.insert(Self::symbol(word));
            }
        }
        source.next().is_none().then_some(())
    }

    pub fn complete(mut self) -> Option<()> {
        // Each name enters pending only on its first insertion into opaque.
        // Even cyclic aliases therefore visit each adjacency list at most once.
        while let Some(name) = self.pending.pop() {
            if self.deferred.contains(&name) {
                return None;
            }
            if let Some(callers) = self.callers.get(&name) {
                for &caller in callers.iter() {
                    self.opaque.try_reserve(1).ok()?;
                    if self.opaque.insert(caller) {
                        with alloc = *self.callers.allocator() { self.pending.try_push(caller).ok() }?;
                    }
                }
            }
        }
        Some(())
    }
}

/// The front end supplies significant tokens (including each literal as a
/// single token) from a file item or expansion. A computed path that cannot
/// be resolved here must not silently disappear from the reflection key.
pub fn macro_inputs<'t, 'a>(
    tokens: impl Iterator<Item = &'t str>,
    alloc: Alloc<'a>,
) -> Option<MacroInputs<'a>> {
    // Charge nested concat! arguments and doc attributes to this same scan.
    let mut source = tokens.fuse();
    let mut tokens = source.by_ref().take(usize::try_from(crate::Limits::DEFAULT.steps).ok()?).peekable();
    let mut reads = MacroInputs(Vec::new(), alloc);
    let mut nesting = MacroNesting::default();
    while let Some(word) = nesting.next(&mut tokens)? {
        let name = word.strip_prefix("r#").unwrap_or(word);
        if !matches!(name, "include" | "include_str" | "include_bytes" | "env" | "option_env")
            || tokens.peek() != Some(&"!")
        {
            continue;
        }
        // The literal parser consumes the balanced call as a unit.
        nesting.identifier = false;
        tokens.next()?;
        let open = tokens.next()?;
        let close = if open == "(" {
            ")"
        } else if open == "[" {
            "]"
        } else if open == "{" {
            "}"
        } else {
            return None;
        };
        let mut value = LinearGuard::new(String::new(), move |s| s.drop_with(alloc));
        let mut part = tokens.next()?;
        let concat = part == "concat";
        if concat {
            if tokens.next()? != "!" || tokens.next()? != "(" {
                return None;
            }
            part = tokens.next()?;
        }
        loop {
            if part.starts_with('b') {
                return None;
            }
            let bytes = crate::lit::bytes(part, alloc, false).ok()?;
            let decoded = core::str::from_utf8(&bytes).ok()?;
            with alloc = alloc { value.try_push_str(decoded) }.ok()?;
            if !concat {
                break;
            }
            let end = tokens.next()?;
            if end == ")" {
                break;
            }
            if end != "," {
                return None;
            }
            part = tokens.next()?;
            if part == ")" {
                break;
            }
        }
        let mut end = tokens.next()?;
        if end == "," {
            end = tokens.next()?;
            // env! accepts a second literal as its diagnostic message.
            if name == "env" && end != close {
                if end.starts_with('b') {
                    return None;
                }
                crate::lit::bytes(end, alloc, false).ok()?;
                end = tokens.next()?;
                if end == "," {
                    end = tokens.next()?;
                }
            }
        }
        if end != close {
            return None;
        }
        with alloc = alloc { reads.0.try_reserve(1) }.ok()?;
        let value = MacroText(LinearGuard::dismiss(value), PhantomData);
        let input = if name == "include" {
            MacroInput::Source(value)
        } else if matches!(name, "include_str" | "include_bytes") {
            MacroInput::Include(value)
        } else {
            MacroInput::Env(value)
        };
        with alloc = alloc { reads.0.push(input) }
    }
    source.next().is_none().then_some(reads)
}

/// A completed environment scan authorizes forwarded reads. Exhaustion
/// invalidates both the crate digest and this independently passed proof.
#[derive(Clone, Copy)]
pub struct HashedEnvironment(Option<()>);

/// One resolved unit. Keep the categories tagged so omitting a field or
/// moving bytes between categories can never preserve the encoded stream.
pub struct CrateInputs {
    hash: Hasher,
    has_file: bool,
    valid: bool,
}

impl CrateInputs {
    pub fn new(key: ContentId, cfg: &[(&str, Option<&str>)]) -> Option<Self> {
        if key.0 == [0; 32] {
            return None;
        }
        let mut hash = Hasher::new("blaze code identity resolved crate 1");
        hash.id(&key);
        for &(name, value) in cfg {
            hash.update(b"c").part(name.as_bytes()).opt_part(value);
        }
        Some(Self { hash, has_file: false, valid: true })
    }

    pub fn edition(&mut self, edition: u8) {
        self.hash.update(&[b'e', edition]);
    }

    pub fn environment(&mut self, name: &str, value: &str) {
        self.hash.update(b"v").part(name.as_bytes()).part(value.as_bytes());
    }

    /// Hash both sorted inventories. A refused lookup differs from an absent
    /// variable and from a known variable whose value is empty.
    pub fn environment_inventory<'v, 'u>(
        &mut self,
        vars: impl Iterator<Item = (&'v str, &'v str)>,
        unknown: impl Iterator<Item = &'u str>,
    ) -> HashedEnvironment {
        let mut remaining = crate::Limits::DEFAULT.steps;
        for (name, value) in vars {
            if remaining == 0 {
                self.valid = false;
                return HashedEnvironment(None);
            }
            remaining -= 1;
            self.environment(name, value);
        }
        for name in unknown {
            if remaining == 0 {
                self.valid = false;
                return HashedEnvironment(None);
            }
            remaining -= 1;
            self.hash.update(b"u").part(name.as_bytes());
        }
        HashedEnvironment(Some(()))
    }

    pub fn external(&mut self, alias: &str, key: ContentId) {
        self.valid &= key.0 != [0; 32];
        self.hash.update(b"d").part(alias.as_bytes()).id(&key);
    }

    /// The solver pairs each package-relative path with the digest of the bytes it read.
    pub fn digested_file(&mut self, path: &str, digest: ContentId) {
        self.has_file = true;
        self.valid &= digest.0 != [0; 32];
        self.hash.update(b"s").part(path.as_bytes()).id(&digest);
    }

    /// In-memory names expose complete expansion outputs by macro call.
    pub fn expansions(&mut self, rows: &mut [(ContentId, ContentId)], alloc: Alloc<'_>) -> Option<()> {
        self.hash.update(b"x");
        let result = with alloc = alloc { write_rows(&mut self.hash, rows) };
        self.valid &= result.is_some();
        result
    }

    pub fn finish(self) -> Option<ContentId> {
        if !self.has_file || !self.valid {
            return None;
        }
        let id = self.hash.finish();
        (id.0 != [0; 32]).then_some(id)
    }
}

/// One row per visited crate, including the root itself. No arena index,
/// traversal order or caller's workspace enters the identity.
pub fn closure(
    owner: ItemKey,
    definition: &str,
    home: ContentId,
    crates: &mut [(ContentId, ContentId)],
    alloc: Alloc<'_>,
) -> Option<ContentId> {
    if owner.0 == 0 || definition.is_empty() || !crates.iter().any(|&(key, _)| key == home) {
        return None;
    }
    let mut hash = Hasher::new("blaze code identity resolved closure 1");
    hash.update(&owner.0.to_le_bytes()).part(definition.as_bytes()).id(&home);
    with alloc = alloc { write_rows(&mut hash, crates) }?;
    let id = hash.finish();
    (id.0 != [0; 32]).then_some(id)
}

/// Stable byte passes over fixed-width keys. This runs before the compiler
/// can depend on the standard library or the parallel radix runtime.
fn write_rows(
    hash: &mut Hasher,
    rows: &mut [(ContentId, ContentId)],
) -> Option<()> using alloc: Alloc<'_> {
    if rows.len() > 1 {
        let mut scratch = LinearGuard::new(Vec::try_from_slice(rows).ok()?, move |v| v.drop_with(alloc));
        // ContentId has 32 bytes, each selecting one of 256 buckets.
        // Counts, prefix sums and cursors never exceed rows.len().
        for byte in (0..32).rev() {
            let mut next = [0usize; 256];
            for &(key, _) in rows.iter() {
                *next.get_mut(usize::from(*key.0.get(byte)?))? += 1;
            }
            let mut start = 0;
            for n in &mut next {
                let count = *n;
                *n = start;
                start += count;
            }
            for &(key, value) in rows.iter() {
                let at = next.get_mut(usize::from(*key.0.get(byte)?))?;
                *scratch.get_mut_at(*at)? = (key, value);
                *at += 1;
            }
            rows.copy_from_slice(&scratch);
        }
    }
    hash.update(&u64::try_from(rows.len()).ok()?.to_le_bytes());
    let mut previous = None;
    for &(key, id) in rows.iter() {
        if key.0 == [0; 32] || id.0 == [0; 32] || previous == Some(key) {
            return None;
        }
        hash.id(&key).id(&id);
        previous = Some(key);
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::{ContentId, CrateInputs, DeferredReads, ItemKey, MacroInput, closure, macro_inputs};

    #[test]
    fn deferred_graph_and_radix_scratch_release_every_allocation_on_refusal() -> Result<(), blaze_own::testing::EveryFailure<()>> {
        let base = blaze_own::testing::heap().alloc();
        let events = blaze_own::testing::every_failure(&base, |failing| {
            let erased = blaze_own::Erased::new(failing);
            let alloc = erased.handle();
            let mut lib = DeferredReads::new(alloc);
            lib.opaque("read").ok_or(())?;
            lib.alias("read", "load").ok_or(())?;
            let mut app = DeferredReads::new(alloc);
            app.merge(&lib).ok_or(())?;
            app.complete().ok_or(())?;
            let a = ContentId([1; 32]);
            let b = ContentId([2; 32]);
            let mut inputs = CrateInputs::new(a, &[]).ok_or(())?;
            inputs.expansions(&mut [(b, a), (a, b)], alloc).ok_or(())
        })?;
        assert!(events > 0);
        Ok(())
    }

    #[test]
    fn deferred_inputs_decode_literal_calls_and_refuse_unknown_paths() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let words = [
            "#", "[", "doc", "=", "include_str", "!", "(", "$", "doc", ")", "]",
            "env", "!", "(", "\"FEATURE\"", ")", "include_bytes", "!", "(",
            "concat", "!", "(", "\"../\"", ",", "r#\"data.bin\"#", ")", ")",
        ];
        let reads = macro_inputs(words.into_iter(), alloc).ok_or("expected complete macro inputs")?;
        let [MacroInput::Env(name), MacroInput::Include(path)] = &*reads else {
            panic!("expected one environment and one data read");
        };
        assert_eq!(name.as_str(), "FEATURE");
        assert_eq!(path.as_str(), "../data.bin");
        assert!(macro_inputs(["include", "!", "(", "path", ")"].into_iter(), alloc).is_none());
        Ok(())
    }

    #[test]
    fn incomplete_reads_never_publish_a_prefix() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let call = ["include_str", "!", "[", "concat", "!", "(", "\"a\"", ",", "\"b\"", ",", ")", "]"];
        for end in 2..call.len() {
            assert!(macro_inputs(call[..end].iter().copied(), alloc).is_none());
        }
        let complete = macro_inputs(call.into_iter(), alloc).ok_or("expected complete macro inputs")?;
        assert!(matches!(&*complete, [MacroInput::Include(path)] if path.as_str() == "ab"));
        assert!(macro_inputs(["env", "!", "{", "\"A\"", ")"].into_iter(), alloc).is_none());
        assert!(macro_inputs(["include", "!", "(", "\"a\"", "+", "suffix", ")"].into_iter(), alloc).is_none());
        assert!(macro_inputs(["include", "!", "(", "b\"a\"", ")"].into_iter(), alloc).is_none());
        assert!(macro_inputs(["option_env", "!", "(", "\"A\"", ",", "\"B\"", ")"].into_iter(), alloc).is_none());
        Ok(())
    }

    #[test]
    fn held_imports_propagate_host_reads_even_after_the_call() {
        let alloc = blaze_own::testing::heap().alloc();
        for original in ["r#include_str", "wrapper"] {
            let mut reads = DeferredReads::new(alloc);
            assert!(reads.template("wrapper", ["env", "!", "(", "\"NAME\"", ")"].into_iter()).is_some());
            assert!(reads.body(["fetch", "!", "(", ")", ";", "use", "m", ":", ":", "{",
                original, "as", "r#load", "}", ";", "use", "load", "as", "fetch", ";"]
                .into_iter()).is_some());
            assert!(reads.complete().is_none());
        }
        let mut unused = DeferredReads::new(alloc);
        assert!(unused.body(["use", "env", "as", "load", ";"].into_iter()).is_some());
        assert!(unused.complete().is_some());
    }

    #[test]
    fn imported_template_forwarding_a_host_read_refuses_only_on_demand() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut lib = DeferredReads::new(alloc);
        assert!(lib.template("read", ["include_str", "!", "(", "$", "path", ")"].into_iter()).is_some());
        assert!(lib.template("wrapper", ["read", "!", "(", "$", "path", ")"].into_iter()).is_some());
        let mut app = DeferredReads::new(alloc);
        assert!(app.alias("wrapper", "load").is_some());
        assert!(app.alias("load", "wrapper").is_some());
        assert!(app.body(["load", "!", "(", "\"file\"", ")"].into_iter()).is_some());
        assert!(app.merge(&lib).is_some());
        assert!(app.complete().is_none());
        assert!(lib.complete().is_some());
        let mut calls = DeferredReads::new(alloc);
        assert!(calls.body(["fn", "include", "(", "env", ":", "Env", ")", "{", "env", ".", "include", "(", ")", "}"].into_iter()).is_some());
        assert!(calls.body(["forward", "!", "(", "include_bytes", ",", "\"file\"", ")"].into_iter()).is_none());
    }

    #[test]
    fn forwarded_names_do_not_depend_on_matcher_separators() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for separator in [";", "=>", "=", "@", "|", "::"] {
            let tokens = ["invoke", "!", "(", "include_str", separator, "\"data.txt\"", ")"];
            assert!(DeferredReads::new(alloc).body(tokens.into_iter()).is_none());
            let mut reads = DeferredReads::new(alloc);
            assert!(reads.body(["invoke", "!", "{", "[", separator, "r#load", separator, "]", "}"].into_iter()).is_some());
            assert!(reads.alias("include_bytes", "load").is_some());
            assert!(reads.complete().is_none());
        }
        let attr = ["invoke", "!", "(", "#", "[", "flag", "]", "r#include_bytes", ";", "\"x\"", ")"];
        assert!(DeferredReads::new(alloc).body(attr.into_iter()).is_none());
        let mut wrapper = DeferredReads::new(alloc);
        assert!(wrapper.template("wrapper", ["invoke", "!", "(", "@", "r#env", ";", "\"KEY\"", ")"].into_iter()).is_some());
        assert!(wrapper.body(["wrapper", "!", "(", ")"].into_iter()).is_some());
        assert!(wrapper.complete().is_none());

        let nested = ["outer", "!", "(", "r#include_str", "!", "(", "\"data.txt\"", ")", ";", "\"env\"", ")"];
        assert!(DeferredReads::new(alloc).body(nested.into_iter()).is_none());
        let direct = ["r#include_str", "!", "(", "\"data.txt\"", ")"];
        let mut reads = DeferredReads::new(alloc);
        assert!(reads.body(direct.into_iter()).is_some());
        assert!(reads.complete().is_some());
        assert!(matches!(&*macro_inputs(direct.into_iter(), alloc).ok_or("expected complete macro inputs")?,
            [MacroInput::Include(path)] if path.as_str() == "data.txt"));
        Ok(())
    }

    #[test]
    fn nested_invocations_and_doc_attributes_are_matcher_input() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let nested = ["m", "!", "(", "include_str", "!", "(", "\"a\"", ")", ";", "\"b\"", ")"];
        assert!(DeferredReads::new(alloc).body(nested.into_iter()).is_none());
        let alias = ["m", "!", "(", "load", "!", "(", "\"a\"", ")", ";", "\"b\"", ")"];
        let mut reads = DeferredReads::new(alloc);
        assert!(reads.body(alias.into_iter()).is_some());
        assert!(reads.alias("include_str", "load").is_some());
        assert!(reads.complete().is_none());
        let doc = ["m", "!", "(", "#", "[", "doc", "=", "include_str", "!", "(", "\"x\"", ")", "]", ")"];
        assert!(DeferredReads::new(alloc).body(doc.into_iter()).is_none());
        assert!(matches!(&*macro_inputs(doc.into_iter(), alloc).ok_or("expected complete macro inputs")?,
            [MacroInput::Include(path)] if path.as_str() == "x"));
        Ok(())
    }

    #[test]
    fn weak_keyword_macro_names_can_forward_includes() {
        let alloc = blaze_own::testing::heap().alloc();
        let tokens = ["union", "!", "(", "include_str", ",", "\"x\"", ")"];
        assert!(DeferredReads::new(alloc).body(tokens.into_iter()).is_none());
    }

    #[test]
    fn unary_negation_does_not_start_macro_arguments() {
        let alloc = blaze_own::testing::heap().alloc();
        let tokens = [
            "let", "include_str", "=", "false", ";",
            "let", "result", "=", "!", "(", "include_str", "&&", "true", ")", ";",
            "return", "!", "(", "include_str", "&&", "true", ")", ";",
        ];
        let mut reads = DeferredReads::new(alloc);
        assert!(reads.body(tokens.into_iter()).is_some());
        assert!(reads.body(["macro_rules", "!", "foo", "{", "include_str", "}"].into_iter()).is_some());
        assert!(reads.complete().is_some());
    }

    #[test]
    fn forwarded_environment_names_require_an_inventory_and_keep_alias_edges() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut inputs = CrateInputs::new(ContentId([1; 32]), &[]).ok_or("invalid crate inputs")?;
        let proof = inputs.environment_inventory([("NAME", "value")].into_iter(), ["UNKNOWN"].into_iter());
        for name in ["env", "option_env"] {
            let tokens = ["require_capability", "!", "(", name, ",", "need_env", ",", "Env", ")"];
            assert!(DeferredReads::new(alloc).body(tokens.into_iter()).is_none());
            let mut tracked = DeferredReads::new(alloc);
            assert!(tracked.body_with_environment(tokens.into_iter(), proof).is_some());
            assert!(tracked.complete().is_some());
            let mut aliased = DeferredReads::new(alloc);
            assert!(aliased.body_with_environment(tokens.into_iter(), proof).is_some());
            assert!(aliased.alias("include_str", name).is_some());
            assert!(aliased.complete().is_none());
        }
        for name in ["include", "include_str", "include_bytes"] {
            let tokens = ["forward", "!", "(", name, ",", "\"file\"", ")"];
            assert!(DeferredReads::new(alloc).body_with_environment(tokens.into_iter(), proof).is_none());
        }
        Ok(())
    }

    #[test]
    fn refused_absent_and_known_environment_values_hash_differently() -> Result<(), &'static str> {
        let digest = |known: Option<(&str, &str)>, unknown: Option<&str>| -> Result<ContentId, &'static str> {
            let mut inputs = CrateInputs::new(ContentId([1; 32]), &[]).ok_or("invalid crate inputs")?;
            inputs.digested_file("lib.rs", ContentId([2; 32]));
            inputs.environment_inventory(known.into_iter(), unknown.into_iter());
            inputs.finish().ok_or("incomplete digest")
        };
        let absent = digest(None, None)?;
        let refused = digest(None, Some("NAME"))?;
        let empty = digest(Some(("NAME", "")), None)?;
        assert_ne!(absent, refused);
        assert_ne!(empty, refused);
        assert_ne!(empty, absent);
        assert_ne!(refused, digest(None, Some("OTHER"))?);
        assert_ne!(empty, digest(Some(("NAME", "value")), None)?);
        Ok(())
    }

    #[test]
    fn template_tokens_and_generated_items_keep_source_reads_distinct() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let doc = ["#", "!", "[", "doc", "=", "include_str", "!", "(", "\"readme\"", ")", "]"];
        assert!(macro_inputs(doc.into_iter(), alloc).ok_or("expected complete macro inputs")?.is_empty());
        assert!(macro_inputs(doc[..doc.len() - 1].iter().copied(), alloc).is_none());
        let attributes = [
            "#", "[", "doc", "=", "concat", "!", "(", "stringify", "!", "[", "]", ",",
            "env", "!", "(", "\"DOC\"", ")", ")", "]",
            "#", "[", "env", "!", "(", "\"FEATURE\"", ")", "]",
        ];
        let reads = macro_inputs(attributes.into_iter(), alloc).ok_or("expected complete macro inputs")?;
        assert!(matches!(&*reads, [MacroInput::Env(name)] if name.as_str() == "FEATURE"));
        assert!(macro_inputs(["\"include!\""].into_iter(), alloc).ok_or("expected complete macro inputs")?.is_empty());
        let template = ["r#include_bytes", "!", "(", "$", "path", ")"];
        assert!(macro_inputs(template.into_iter(), alloc).is_none());
        let generated = [
            "r#include", "!", "{", "\"generated.rs\"", ",", "}",
            "env", "!", "(", "\"OUT_DIR\"", ",", "\"missing output\"", ",", ")",
        ];
        let reads = macro_inputs(generated.into_iter(), alloc).ok_or("expected complete macro inputs")?;
        let [MacroInput::Source(path), MacroInput::Env(name)] = &*reads else {
            panic!("expected a source read and an environment read");
        };
        assert_eq!(path.as_str(), "generated.rs");
        assert_eq!(name.as_str(), "OUT_DIR");
        Ok(())
    }

    #[test]
    fn source_closure_is_order_independent_and_refuses_partial_inputs() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let home = ContentId([1; 32]);
        let dep = ContentId([2; 32]);
        let root = |rows: &mut [(ContentId, ContentId)]| {
            closure(ItemKey(1), "fn root() { dep::f() }", home, rows, alloc)
        };
        let unit = |key, text: &str| {
            let mut inputs = CrateInputs::new(key, &[("target_arch", Some("aarch64"))]).ok_or("invalid crate inputs")?;
            inputs.digested_file("src/lib.rs", ContentId::of("test file", text.as_bytes()));
            inputs.finish().map(|digest| (key, digest)).ok_or("incomplete unit")
        };
        let a = unit(home, "fn root() { dep::f() }")?;
        let b = unit(dep, "pub fn f() {}")?;
        let before = root(&mut [a, b]).ok_or("incomplete closure")?;
        assert_eq!(root(&mut [b, a]), Some(before));
        assert_ne!(root(&mut [a, unit(dep, "pub fn f() { g() }")?]).ok_or("incomplete closure")?, before);
        assert_eq!(root(&mut [b]), None);
        assert_eq!(root(&mut [a, b, b]), None);
        assert_eq!(root(&mut [a, (dep, ContentId([0; 32]))]), None);
        assert_eq!(CrateInputs::new(home, &[]).ok_or("invalid crate inputs")?.finish(), None);
        let mut invalid = CrateInputs::new(home, &[]).ok_or("invalid crate inputs")?;
        invalid.digested_file("src/lib.rs", ContentId::of("test file", b"generate!()"));
        assert!(invalid.expansions(&mut [a, a], alloc).is_none());
        assert_eq!(invalid.finish(), None);
        Ok(())
    }
}
