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

/// Only a matcher can turn an arbitrary identifier into a call. Once inside
/// one, even apparent builtins and attributes are tokens it can recapture.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Context {
    Code,
    Matcher,
    Ignore,
    Predicate,
    Attribute,
    Conditional,
    AttributeTail,
    Doc,
    Derive,
}

fn arguments(name: &str) -> Context {
    // assert_eq!, debug_assert! and friends are library macro_rules!
    // definitions. They retain matcher semantics like other templates.
    match name.strip_prefix("r#").unwrap_or(name) {
        "stringify" => Context::Ignore,
        "cfg" | "include" | "include_str" | "include_bytes" | "env" | "option_env" | "concat"
        | "compile_error" | "file" | "line" | "column" | "module_path" | "format_args"
        | "format_args_nl" | "assert" => Context::Code,
        _ => Context::Matcher,
    }
}

// The lexer already split the tokens. Keep non-ASCII starts such as ℘
// (XID_Start but not alphabetic) even without a Unicode identifier table.
fn possible_ident_start(c: char) -> bool {
    !c.is_ascii() || c == '_' || c.is_ascii_alphabetic()
}

fn macro_name(word: &str) -> bool {
    word.starts_with("r#")
        || (word != "_" && word.starts_with(possible_ident_start)
            && (!blaze_comptime::is_rust_keyword(word)
                || matches!(word, "async" | "await" | "dyn" | "try" | "gen" | "abstract" | "final"
                    | "macro" | "override" | "priv" | "typeof" | "unsized" | "virtual")))
}

fn host_read_name(name: &str) -> bool {
    matches!(name, "include" | "include_str" | "include_bytes" | "env" | "option_env")
}

#[derive(Clone, Copy)]
enum Path {
    Bare,
    Root,
    Standard,
    Relative,
    Other,
}

#[derive(Clone, Copy)]
struct Frame {
    context: Context,
    depth: usize,
    close: u8,
}

/// One frame per change of interpretation. Uniform groups only need a
/// counter. For mixed delimiters, remember exceptions to the frame's
/// default closer in two bits per nesting level, clearing them on pop.
struct MacroNesting {
    parents: [Frame; 512],
    level: usize,
    current: Frame,
    exceptions: [u64; 512],
    first_mixed: Option<usize>,
    depth: usize,
    segment: Path,
    path: Path,
    dollar: bool,
}

struct Word<'t> {
    text: &'t str,
    call: bool,
    dynamic: bool,
    forwarded: bool,
    attribute: bool,
}

impl MacroNesting {
    fn new() -> Self {
        let root = Frame { context: Context::Code, depth: 0, close: 0 };
        Self {
            parents: [root; 512],
            level: 0,
            current: root,
            exceptions: [0; 512],
            first_mixed: None,
            depth: 0,
            segment: Path::Root,
            path: Path::Bare,
            dollar: false,
        }
    }

    fn enter(&mut self, open: &str, context: Context) -> Option<()> {
        let close = match open {
            "(" => b')',
            "[" => b']',
            "{" => b'}',
            _ => return None,
        };
        if context != self.current.context || context == Context::Predicate {
            *self.parents.get_mut(self.level)? = self.current;
            self.level = self.level.checked_add(1)?;
            self.current = Frame { context, depth: 0, close };
        }
        if self.current.depth == 0 {
            self.current.close = close;
        } else if close != self.current.close {
            let code = if close == b')' { 1u64 } else if close == b']' { 2 } else { 3 };
            let base = *self.first_mixed.get_or_insert(self.depth);
            let offset = self.depth.checked_sub(base)?;
            *self.exceptions.get_mut(offset / 32)? |= code << (2 * (offset % 32));
        }
        self.current.depth = self.current.depth.checked_add(1)?;
        self.depth = self.depth.checked_add(1)?;
        self.segment = Path::Root;
        Some(())
    }

    fn leave(&mut self) -> Option<u8> {
        self.depth = self.depth.checked_sub(1)?;
        self.current.depth = self.current.depth.checked_sub(1)?;
        let mut close = self.current.close;
        if let Some(base) = self.first_mixed {
            let offset = self.depth.checked_sub(base)?;
            if offset == 0 {
                self.first_mixed = None;
            }
            // Beyond the bitmap only default closers could have entered.
            if let Some(bits) = self.exceptions.get_mut(offset / 32) {
                let shift = 2 * (offset % 32);
                match (*bits >> shift) & 3 {
                    1 => close = b')',
                    2 => close = b']',
                    3 => close = b'}',
                    _ => {}
                }
                *bits &= !(3u64 << shift);
            }
        }
        if self.current.depth == 0 && self.level != 0 {
            self.level = self.level.checked_sub(1)?;
            self.current = *self.parents.get(self.level)?;
        }
        Some(close)
    }

    fn next<'t>(
        &mut self,
        tokens: &mut core::iter::Peekable<impl Iterator<Item = &'t str>>,
    ) -> Option<Option<Word<'t>>> {
        use Context::{Attribute, AttributeTail, Code, Conditional, Derive, Doc, Ignore, Matcher, Predicate};
        while let Some(text) = tokens.next() {
            // LexedStr splits :: into two tokens. Unknown module paths may
            // refer to user macros even when their final name is familiar.
            let path = self.path;
            let user_path = matches!(path, Path::Other | Path::Root);
            let variable = self.dollar;
            self.dollar = text == "$";
            let split_path = text == ":" && tokens.peek() == Some(&":");
            self.path = if split_path || text == "::" { self.segment } else { Path::Bare };
            if split_path {
                tokens.next()?;
            }
            self.segment = if matches!(path, Path::Root) && matches!(text, "core" | "std") {
                Path::Standard
            } else if (matches!(path, Path::Bare) && !variable && matches!(text, "core" | "std" | "bstd"))
                || (matches!(path, Path::Root) && text == "bstd")
            {
                Path::Relative
            } else if macro_name(text) || matches!(text, "self" | "crate" | "super") {
                Path::Other
            } else {
                Path::Root
            };
            if matches!(text, ")" | "]" | "}") {
                if self.current.context == Predicate || text.as_bytes() != [self.leave()?] {
                    return None;
                }
                continue;
            }
            if matches!(text, "(" | "[" | "{") {
                let inner = match self.current.context {
                    Ignore | Predicate | Doc => Ignore,
                    Matcher => Matcher,
                    Code | Attribute | Conditional | AttributeTail | Derive => Code,
                };
                self.enter(text, inner)?;
                continue;
            }
            if text == "," && matches!(self.current.context, Predicate | AttributeTail) {
                self.current.context = Conditional;
                continue;
            }
            if matches!(self.current.context, Ignore | Predicate | Doc) {
                continue;
            }
            if text == "#" && self.current.context != Matcher {
                if tokens.peek() == Some(&"!") {
                    tokens.next()?;
                }
                if tokens.peek() == Some(&"[") {
                    self.enter(tokens.next()?, Attribute)?;
                    continue;
                }
            }
            let name = text.strip_prefix("r#").unwrap_or(text);
            let path_prefix = matches!(tokens.peek().copied(), Some(":" | "::"));
            let mut attribute = self.current.context == Derive && macro_name(text) && !path_prefix;
            if matches!(self.current.context, Attribute | Conditional) {
                let standalone = self.current.context == Attribute;
                if path_prefix || matches!(text, ":" | "::") {
                    continue;
                }
                self.current.context = AttributeTail;
                if !user_path && name == "doc" {
                    // Markdown includes need not be in the source pack.
                    if standalone {
                        self.current.context = Doc;
                    }
                    continue;
                }
                if !user_path && matches!(name, "cfg" | "cfg_attr" | "derive") && tokens.peek() == Some(&"(") {
                    let inner = if name == "cfg_attr" { Predicate } else if name == "derive" { Derive } else { Ignore };
                    self.enter(tokens.next()?, inner)?;
                    continue;
                }
                attribute = user_path || !matches!(name, "inline" | "test" | "allow" | "warn" | "deny" | "forbid" | "expect");
            }
            let forwarded = self.current.context == Matcher;
            let mut call = false;
            if macro_name(text) && tokens.peek() == Some(&"!") {
                tokens.next()?;
                if matches!(tokens.peek().copied(), Some("(" | "[" | "{")) {
                    call = true;
                    let inner = if forwarded || variable || user_path
                        || (name == "stringify" && matches!(path, Path::Relative))
                    {
                        Matcher
                    } else {
                        arguments(name)
                    };
                    self.enter(tokens.next()?, inner)?;
                    if name == "cfg" && inner == Code && matches!(tokens.peek().copied(), Some(")" | "]" | "}")) {
                        return None;
                    }
                } else if !forwarded && !variable && matches!(name, "cfg" | "stringify" | "include" | "include_bytes" | "include_str" | "env" | "option_env")
                    && tokens.peek() != Some(&"=")
                {
                    return None;
                }
            }
            let text = if split_path { "::" } else { text };
            return Some(Some(Word { text, call, dynamic: call && variable, forwarded, attribute }));
        }
        (self.depth == 0).then_some(None)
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
        if arguments(alias) != Context::Matcher && original != alias {
            return self.opaque(alias);
        }
        self.reference(original, alias)
    }

    fn reference(&mut self, original: &str, alias: &str) -> Option<()> {
        if host_read_name(original.strip_prefix("r#").unwrap_or(original)) {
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
        // Definitions and imports can arrive after calls, even via merge.
        // A user definition can reinterpret the arguments we skipped.
        if arguments(name) != Context::Matcher {
            self.opaque(name)?;
        }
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
        let mut nesting = MacroNesting::new();
        let mut in_use = false;
        while let Some(Word { text: word, call, dynamic, forwarded, attribute }) = nesting.next(&mut tokens)? {
            if dynamic {
                self.opaque(template?)?;
                continue;
            }
            // A held block has no crate-level decls. Read its imports from
            // the current tokens, including grouped and chained renames.
            // Keep scanning the entire tree: calls may precede the import.
            match word {
                "macro_rules" | "macro" if !forwarded => {
                    if let Some(&name) = tokens.peek() {
                        if arguments(name) != Context::Matcher {
                            self.opaque(name)?;
                        }
                    }
                }
                "use" if tokens.peek() != Some(&"<") => in_use = true,
                ";" => in_use = false,
                "as" if in_use => {
                    let alias = tokens.peek().copied()?;
                    if alias != "_" {
                        if previous == "self" || arguments(alias) != Context::Matcher {
                            self.opaque(alias)?;
                        } else {
                            self.alias(previous, alias)?;
                        }
                    }
                }
                _ => {}
            }
            let word = word.strip_prefix("r#").unwrap_or(word);
            let after_colon = previous == ":";
            previous = word;
            // A template can supply the bang as a token tree. Peek here
            // because the nesting scanner skips intervening delimiters.
            if let Some(caller) = template {
                if !call && tokens.peek() == Some(&"$") {
                    if host_read_name(word) {
                        self.opaque(caller)?;
                        continue;
                    } else if !after_colon && macro_name(word) {
                        self.reference(word, caller)?;
                        continue;
                    }
                }
            }
            // Even the name in a nested literal call can be captured and
            // re-invoked with a different argument by the outer matcher.
            if forwarded {
                if !word.starts_with(possible_ident_start) {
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
            } else if !call && !attribute {
                continue;
            }
            if let Some(caller) = template {
                self.reference(word, caller)?;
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
    let mut nesting = MacroNesting::new();
    while let Some(Word { text: word, call, dynamic, .. }) = nesting.next(&mut tokens)? {
        let name = word.strip_prefix("r#").unwrap_or(word);
        if !host_read_name(name) || dynamic || !call {
            continue;
        }
        // The literal parser consumes the balanced call as a unit.
        let close = nesting.leave()?;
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
            if name == "env" && end.as_bytes() != [close] {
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
        if end.as_bytes() != [close] {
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
    fn cfg_predicates_and_quoted_tokens_never_demand_templates() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for source in [
            "cfg ! ( test )",
            "Flags { enabled : cfg ! ( test ) }",
            "cfg ! ( not ( test ) )",
            "cfg ! ( all ( test , not ( feature = \"x\" ) ) )",
            "core : : cfg ! ( test )",
            "core :: cfg ! ( not ( test ) )",
            "std :: cfg ! ( test )",
            ": : core : : cfg ! ( not ( test ) )",
            ":: std :: cfg ! [ test ]",
            "bstd :: cfg ! { test }",
            "# [ cfg ( test ) ] # ! [ cfg ( not ( test ) ) ]",
            "# [ cfg_attr ( test , inline ) ]",
            "# ! [ cfg_attr ( not ( test ) , inline ) ]",
            "# [ cfg_attr ( all ( test , unix ) , cfg_attr ( test , inline ) , derive ( Clone ) ) ]",
            "# [ doc = include_str ! ( \"outer\" ) ] # ! [ doc = include_str ! ( \"inner\" ) ]",
            "stringify ! ( test )",
            ":: std :: stringify ! { include_str ! ( \"secret\" ) use env as test ; }",
            ": : core : : stringify ! ( env ! ( \"SECRET\" ) )",
            "concat ! ( stringify ! [ test ! ( ) ] , \"x\" )",
            "concat ! ( test , file ! ( ) , line ! ( ) , column ! ( ) , module_path ! ( ) )",
            "compile_error ! ( stringify ! ( test ) )",
            "r#cfg ! ( r#test )",
            "assert ! ( x . test == test )",
            "format_args ! ( \"{}\" , test :: value )",
            "let test : test = x . test ;",
        ] {
            let mut reads = DeferredReads::new(alloc);
            reads.template("test", "include_str ! ( \"x\" )".split_whitespace()).ok_or("test template")?;
            reads.template("wrapper", source.split_whitespace()).ok_or("wrapper template")?;
            reads.body("wrapper ! ( )".split_whitespace()).ok_or("wrapper call")?;
            reads.body(source.split_whitespace()).ok_or("body")?;
            assert!(reads.complete().is_some(), "{source}");
            assert!(macro_inputs(source.split_whitespace(), alloc).ok_or("literal scan")?.is_empty(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn conditional_doc_reads_do_not_invoke_predicate_names() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let source = "# [ cfg_attr ( test , doc = include_str ! ( \"foo\" ) ) ]";
        let mut graph = DeferredReads::new(alloc);
        graph.template("test", "include_str ! ( \"x\" )".split_whitespace()).ok_or("test macro")?;
        graph.body(source.split_whitespace()).ok_or("conditional doc")?;
        assert!(graph.complete().is_some());
        let inputs = macro_inputs(source.split_whitespace(), alloc).ok_or("conditional read")?;
        assert!(matches!(&*inputs, [MacroInput::Include(path)] if path.as_str() == "foo"));
        Ok(())
    }

    #[test]
    fn unresolved_macro_paths_and_cfg_calls_preserve_nested_reads() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for source in [
            "( $ stringify : ident ) => { $ stringify ! ( include_str ! ( \"secret\" ) ) }",
            "core :: stringify ! ( include_str ! ( \"secret\" ) )",
            "std : : stringify ! ( include_str ! ( \"secret\" ) )",
            "bstd :: stringify ! ( include_str ! ( \"secret\" ) )",
            "user :: core :: stringify ! ( include_str ! ( \"secret\" ) )",
            "core :: cfg ! ( include_str ! ( \"secret\" ) )",
            "mod core { macro_rules ! cfg { ( $ x : expr ) => { $ x } } } core :: cfg ! ( include_str ! ( \"secret\" ) )",
        ] {
            let inputs = macro_inputs(source.split_whitespace(), alloc).ok_or("nested read")?;
            assert!(matches!(&*inputs, [MacroInput::Include(path)] if path.as_str() == "secret"), "{source}");
        }
        let mut graph = DeferredReads::new(alloc);
        graph.opaque("test").ok_or("test macro")?;
        graph.template("wrapper", "$ cfg ! ( test )".split_whitespace()).ok_or("wrapper")?;
        graph.body("wrapper ! ( )".split_whitespace()).ok_or("wrapper call")?;
        assert!(graph.complete().is_none());
        let shadow = "macro_rules ! cfg { ( $ m : ident ) => { $ m ! ( ) } } cfg ! ( test )";
        let mut local = DeferredReads::new(alloc);
        local.opaque("test").ok_or("test macro")?;
        assert!(local.body(shadow.split_whitespace()).is_none() || local.complete().is_none());
        Ok(())
    }

    #[test]
    fn unicode_and_edition_specific_names_demand_templates() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for name in ["℘", "async", "await", "dyn", "try"] {
            for call in [[name, "!", "(", ")"].as_slice(), &["invoke", "!", "(", name, ")"]] {
                let mut graph = DeferredReads::new(alloc);
                graph.opaque(name).ok_or("opaque macro")?;
                graph.body(call.iter().copied()).ok_or("call")?;
                assert!(graph.complete().is_none(), "{call:?}");
            }
        }
        Ok(())
    }

    #[test]
    fn substituted_bang_demands_only_host_read_templates() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for name in ["include_str", "r#include_str", "include", "include_bytes", "env", "option_env"] {
            let mut graph = DeferredReads::new(alloc);
            let template = ["(", "$", "bang", ":", "tt", ")", "=>", "{", name, "$", "bang", "(", "\"secret\"", ")", "}"];
            graph.template("read", template.into_iter()).ok_or("read template")?;
            graph.body("read ! ( ! )".split_whitespace()).ok_or("read call")?;
            assert!(graph.complete().is_none(), "{name}");
        }
        for load in [
            "( $ bang : tt ) => { read $ bang ( \"secret\" ) }",
            "( $ bang : tt ) => { crate : : read $ bang ( \"secret\" ) }",
        ] {
            let mut graph = DeferredReads::new(alloc);
            graph.body("use std :: include_str as read ;".split_whitespace()).ok_or("read import")?;
            graph.template("load", load.split_whitespace()).ok_or("load template")?;
            graph.body("load ! ( ! ) ;".split_whitespace()).ok_or("load call")?;
            assert!(graph.complete().is_none(), "{load}");
        }
        let mut graph = DeferredReads::new(alloc);
        graph.opaque("tt").ok_or("unrelated macro")?;
        let ordinary = "( $ a : tt $ b : tt ) => { ( $ a , $ b , cfg ! ( test ) ) }";
        graph.template("pair", ordinary.split_whitespace()).ok_or("pair template")?;
        graph.body("pair ! ( 1 2 )".split_whitespace()).ok_or("pair call")?;
        assert!(graph.complete().is_some());
        Ok(())
    }

    #[test]
    fn ten_thousand_nested_delimiters_need_no_allocation() -> Result<(), &'static str> {
        let empty = blaze_own::Inline::<0>::new();
        let erased = blaze_own::Erased::new(&empty);
        let tokens = ["(", "{"].into_iter().cycle().take(10_000)
            .chain(["}", ")"].into_iter().cycle().take(10_000));
        let inputs = macro_inputs(tokens, erased.handle()).ok_or("delimiter scan")?;
        assert!(inputs.is_empty());
        Ok(())
    }

    #[test]
    fn ordinary_delimiters_share_one_mode_at_depth_ten_thousand() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let tokens = ["(", "{"].into_iter().cycle().take(10_000)
            .chain(["include_str", "!", "[", "\"deep\"", "]"])
            .chain(["}", ")"].into_iter().cycle().take(10_000));
        let mut graph = DeferredReads::new(alloc);
        graph.body(tokens.clone()).ok_or("deep body")?;
        assert!(graph.complete().is_some());
        let inputs = macro_inputs(tokens, alloc).ok_or("deep read")?;
        assert!(matches!(&*inputs, [MacroInput::Include(path)] if path.as_str() == "deep"));
        Ok(())
    }

    #[test]
    fn only_the_predicate_or_quoted_group_is_inert() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for source in [
            "cfg ! ( test ) ; test ! ( )",
            "cfg ! ( test ! ( ) )",
            "mod core { macro_rules ! cfg { ( $ x : expr ) => { $ x } } } core :: cfg ! ( test )",
            "use provider :: forward :: { self as stringify } ; stringify ! ( include_str ! ( \"secret\" ) )",
            "use provider :: { self as cfg } ; cfg ! ( test )",
            "concat ! ( test ! ( ) , \"x\" )",
            "env ! ( test ! ( ) )",
            "assert_eq ! ( test ! ( ) , 1 )",
            "invoke ! ( test )",
            "invoke ! ( stringify ! ( test ) )",
            "custom :: cfg ! ( test )",
            "# [ real_attr ]",
            "# [ cfg_attr ( test , real_attr ) ]",
            "# [ cfg_attr ( any ( test , unix ) , doc = \"x\" , real_attr ( ) ) ]",
            "# [ cfg_attr ( test , cfg_attr ( unix , derive ( real_attr ) ) ) ]",
            "# [ cfg_attr ( test , custom ( test ! ( ) ) ) ]",
        ] {
            let mut reads = DeferredReads::new(alloc);
            reads.opaque("test").ok_or("test macro")?;
            reads.opaque("real_attr").ok_or("attribute")?;
            reads.body(source.split_whitespace()).ok_or("body")?;
            assert!(reads.complete().is_none(), "{source}");
        }
        let source = "concat ! ( stringify ! ( env ! ( \"NO\" ) ) , env ! ( \"YES\" ) )";
        let reads = macro_inputs(source.split_whitespace(), alloc).ok_or("nested environment")?;
        assert!(matches!(&*reads, [MacroInput::Env(name)] if name.as_str() == "YES"));
        Ok(())
    }

    #[test]
    fn late_shadows_cannot_authorize_skipped_arguments() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for name in ["cfg", "stringify", "concat"] {
            let mut app = DeferredReads::new(alloc);
            app.body([name, "!", "(", "test", ")"].into_iter()).ok_or("call")?;
            let mut lib = DeferredReads::new(alloc);
            lib.template(name, "$ m ! ( )".split_whitespace()).ok_or("shadow")?;
            app.merge(&lib).ok_or("merge")?;
            assert!(app.complete().is_none());
            let mut imported = DeferredReads::new(alloc);
            imported.alias("forward", name).ok_or("rename")?;
            imported.body([name, "!", "(", "test", ")"].into_iter()).ok_or("call")?;
            assert!(imported.complete().is_none());
        }
        Ok(())
    }

    #[test]
    fn mode_changes_still_have_a_hard_limit() {
        let alloc = blaze_own::testing::heap().alloc();
        let tokens = ["#", "[", "custom", "("].into_iter().cycle().take(4 * 257)
            .chain([")", "]"].into_iter().cycle().take(2 * 257));
        assert!(DeferredReads::new(alloc).body(tokens.clone()).is_none());
        assert!(macro_inputs(tokens, alloc).is_none());
    }

    #[test]
    fn malformed_skipped_groups_refuse_both_scans() {
        let alloc = blaze_own::testing::heap().alloc();
        for source in [
            "cfg !", "cfg ! ( )", "cfg ! ( test", "cfg ! ( not ( test ] )",
            "stringify ! [ ( ] )", "# [ cfg ( test )", "# [ cfg_attr ( test ) ]",
        ] {
            assert!(DeferredReads::new(alloc).body(source.split_whitespace()).is_none(), "{source}");
            assert!(macro_inputs(source.split_whitespace(), alloc).is_none(), "{source}");
        }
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
