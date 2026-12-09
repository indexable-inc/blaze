//! Pure sans-IO `blaze_zir` / `parser` 1-hop dependency graph and syntax-aware hierarchical
//! reduction span finders.
//!
//! Shared as the ONE canonical implementation (rule 30) between `scripts/src/bin/corpus/perses.rs`
//! (Pass 0 1-hop slicing + Pass 3c hierarchical reduction) and `scripts/src/bin/smith/` (`slice`,
//! `minimize`, `fuzz`).

#![blaze::sans_io]

use std::collections::{BTreeMap, BTreeSet};

use blaze_own::{Alloc, DropWith};
use blaze_surface::ItemDetail;
use blaze_zir::{Bodies, Edition, Extensions, SyntaxKind, word_kind};

/// Maximum nesting depth for balanced delimiter scans inside token streams.
const MAX_DELIM_DEPTH: usize = 256;

/// Rust primitive types, prelude types/traits/variants, and built-in path keywords that never
/// require a same-crate definition in a standalone slice.
const BUILTIN_IDENTS: &[&str] = &[
    // Primitives
    "bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64",
    "i128", "isize", "f16", "f32", "f64", "f128",
    // Core / std prelude types, traits, and variants
    "Option", "Some", "None", "Result", "Ok", "Err", "Box", "Vec", "String", "ToOwned", "ToString",
    "Copy", "Clone", "Debug", "Default", "Drop", "Send", "Sync", "Sized", "Unpin", "PartialEq",
    "Eq", "PartialOrd", "Ord", "Ordering", "Hash", "Hasher", "Iterator", "IntoIterator",
    "ExactSizeIterator", "DoubleEndedIterator", "Extend", "FromIterator", "From", "Into",
    "TryFrom", "TryInto", "AsRef", "AsMut", "Borrow", "BorrowMut", "Deref", "DerefMut", "Fn",
    "FnMut", "FnOnce", "Display", "Write", "Read", "Pin", "PhantomData", "NonZeroU8",
    "NonZeroU16", "NonZeroU32", "NonZeroU64", "NonZeroU128", "NonZeroUsize", "NonZeroI32",
    "NonZeroI64", "Cell", "RefCell", "UnsafeCell", "AtomicBool", "AtomicU8", "AtomicU16",
    "AtomicU32", "AtomicU64", "AtomicUsize", "AtomicI32", "AtomicI64", "Mutex", "RwLock",
    "OnceLock", "Arc", "Rc", "BTreeMap", "BTreeSet", "HashMap", "HashSet", "VecDeque", "Cow",
    "Duration", "Instant", "Path", "PathBuf", "OsStr", "OsString", "Command", "Range",
    "RangeInclusive", "ControlFlow", "Poll", "Future", "IntoFuture", "Error", "FmtError",
    // Built-in macros and common prelude functions
    "drop", "size_of", "align_of", "replace", "swap", "take", "forget", "transmute", "min", "max",
    "assert", "assert_eq", "assert_ne", "debug_assert", "debug_assert_eq", "panic", "unreachable",
    "unimplemented", "todo", "format", "format_args", "println", "eprintln", "print", "eprint",
    "write", "writeln", "vec", "matches", "cfg", "env", "option_env", "include_str", "file",
    "line", "column", "module_path", "stringify", "concat", "compile_error", "pin",
    // Path / standard crate roots
    "core", "std", "alloc", "proc_macro", "test", "self", "Self", "super", "crate", "main",
];

/// Classification of a top-level `ZIR` item relevant to 1-hop dependency slicing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SliceItemKind {
    Fn,
    Struct,
    Enum,
    Union,
    Trait,
    Impl,
    TypeAlias,
    Const,
    Static,
    Mod,
    Use,
    Macro,
    Other,
}

impl SliceItemKind {
    fn from_detail(detail: ItemDetail) -> Self {
        match detail {
            ItemDetail::Fn { .. } => Self::Fn,
            ItemDetail::Struct => Self::Struct,
            ItemDetail::Enum => Self::Enum,
            ItemDetail::Union => Self::Union,
            ItemDetail::Trait | ItemDetail::TraitAlias => Self::Trait,
            ItemDetail::Impl => Self::Impl,
            ItemDetail::TypeAlias => Self::TypeAlias,
            ItemDetail::Const { .. } => Self::Const,
            ItemDetail::Static { .. } => Self::Static,
            ItemDetail::Mod { .. } => Self::Mod,
            ItemDetail::Use { .. } => Self::Use,
            ItemDetail::MacroRules { .. } | ItemDetail::MacroDef => Self::Macro,
            ItemDetail::ExternCrate { .. }
            | ItemDetail::ExternBlock { .. }
            | ItemDetail::MacroCall { .. }
            | ItemDetail::Variant { .. }
            | ItemDetail::Field { .. }
            | ItemDetail::Error
            | ItemDetail::Unhandled { .. } => Self::Other,
        }
    }

    pub(crate) fn is_def(self) -> bool {
        matches!(
            self,
            Self::Fn
                | Self::Struct
                | Self::Enum
                | Self::Union
                | Self::Trait
                | Self::TypeAlias
                | Self::Const
                | Self::Static
                | Self::Macro
        )
    }
}

/// One parsed top-level item with its exact `ZIR` span, declared name, impl target types,
/// and referenced identifier tokens.
#[derive(Debug, Clone)]
pub(crate) struct ParsedItem {
    pub(crate) file_rel: String,
    pub(crate) kind: SliceItemKind,
    pub(crate) name: Option<String>,
    /// For `impl [Trait for] Type`, the type/trait names attached to this `impl` header.
    pub(crate) impl_targets: Vec<String>,
    /// Distinct non-builtin identifier tokens referenced inside this item's span.
    pub(crate) refs: BTreeSet<String>,
    /// Exact source text of this item.
    pub(crate) text: String,
    /// True if item carries `#[test]` or `#[cfg(test)]`.
    pub(crate) is_test_item: bool,
    /// True if item is a `use` that references only `core::` / `std::` / `alloc::`.
    pub(crate) is_std_use: bool,
}

/// Token slice extracted from a `ZirView` (byte range + `SyntaxKind`).
#[derive(Debug, Clone, Copy)]
struct ZirToken {
    kind: SyntaxKind,
    start: usize,
    end: usize,
}

fn valid_span(source: &str, start: usize, end: usize) -> bool {
    start <= end
        && end <= source.len()
        && source.is_char_boundary(start)
        && source.is_char_boundary(end)
}

fn is_builtin_ident(ident: &str) -> bool {
    BUILTIN_IDENTS.contains(&ident)
}

fn is_pascal_case(ident: &str) -> bool {
    let mut chars = ident.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    first.is_ascii_uppercase() && chars.any(|c| c.is_ascii_lowercase())
}

/// Parses `source` once with `blaze_zir` and collects top-level [`ParsedItem`] metadata plus
/// exact token-driven identifier references (zero regex).
pub(crate) fn parse_top_level_items(
    file_rel: &str,
    source: &str,
    extensions: Extensions,
    alloc: Alloc<'_>,
) -> Vec<ParsedItem> {
    let Ok(zir) = blaze_zir::outline_with_extensions(
        source,
        Edition::CURRENT,
        Bodies::Skipped,
        extensions,
        alloc,
    ) else {
        return Vec::new();
    };
    let mut items = Vec::new();
    {
        let view = zir.view();
        let outline = view.outline();
        let tokens = collect_zir_tokens(source, view.raw_tokens, view.token_ranges);

        for entry in outline.surface_items() {
            let item = &entry.item;
            if item.parent.is_some() {
                continue;
            }
            let start = item.range.start as usize;
            let end = item.range.end as usize;
            if !valid_span(source, start, end) {
                continue;
            }
            let kind = SliceItemKind::from_detail(item.detail);
            let name = item.name.and_then(|rel| {
                let abs = item.in_file(rel);
                let ns = abs.start as usize;
                let ne = abs.end as usize;
                valid_span(source, ns, ne).then(|| source[ns..ne].to_owned())
            });
            let text = source[start..end].to_owned();
            let mut is_test_item = false;
            for attr in outline.attrs(item) {
                let abs = item.in_file(attr.range);
                let as_ = abs.start as usize;
                let ae = abs.end as usize;
                if valid_span(source, as_, ae) {
                    let attr_text = &source[as_..ae];
                    if attr_text.contains("#[test]")
                        || attr_text.contains("::test]")
                        || attr_text.contains("cfg(test)")
                    {
                        is_test_item = true;
                    }
                }
            }

            let sig_end = item.in_file(item.signature).end as usize;
            let item_tokens = tokens_in_range(&tokens, start, end);
            let sig_tokens = tokens_in_range(&tokens, start, sig_end.min(end));
            let impl_targets = if kind == SliceItemKind::Impl {
                extract_impl_header_targets(source, sig_tokens)
            } else {
                Vec::new()
            };

            let refs = collect_item_ident_refs(source, item_tokens, name.as_deref(), kind);
            let is_std_use =
                kind == SliceItemKind::Use && is_std_core_use_tokens(source, item_tokens);

            items.push(ParsedItem {
                file_rel: file_rel.to_owned(),
                kind,
                name,
                impl_targets,
                refs,
                text,
                is_test_item,
                is_std_use,
            });
        }
    }
    zir.drop_with(alloc);
    items
}

fn collect_zir_tokens(
    source: &str,
    raw_tokens: &[u32],
    token_ranges: &[blaze_zir::RangeU32],
) -> Vec<ZirToken> {
    let count = raw_tokens.len().min(token_ranges.len());
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let range = token_ranges[i];
        let start = range.start as usize;
        let end = range.end as usize;
        if !valid_span(source, start, end) {
            continue;
        }
        let kind = word_kind(raw_tokens[i]);
        if kind.is_trivia() {
            continue;
        }
        out.push(ZirToken { kind, start, end });
    }
    out
}

fn tokens_in_range(tokens: &[ZirToken], start: usize, end: usize) -> &[ZirToken] {
    let lo = tokens.partition_point(|t| t.start < start);
    let hi = tokens.partition_point(|t| t.end <= end);
    if lo <= hi && hi <= tokens.len() { &tokens[lo..hi] } else { &[] }
}

fn is_colon2(tokens: &[ZirToken], idx: usize) -> bool {
    let Some(first) = tokens.get(idx) else {
        return false;
    };
    let Some(second) = tokens.get(idx + 1) else {
        return false;
    };
    first.kind == SyntaxKind::COLON
        && second.kind == SyntaxKind::COLON
        && first.end == second.start
}

fn is_fat_arrow(tokens: &[ZirToken], idx: usize) -> bool {
    let Some(first) = tokens.get(idx) else {
        return false;
    };
    let Some(second) = tokens.get(idx + 1) else {
        return false;
    };
    first.kind == SyntaxKind::EQ
        && second.kind == SyntaxKind::R_ANGLE
        && first.end == second.start
}

fn is_preceded_by_adjacent(tokens: &[ZirToken], idx: usize, kind: SyntaxKind) -> bool {
    idx > 0
        && tokens[idx - 1].kind == kind
        && tokens[idx - 1].end == tokens[idx].start
}

fn is_followed_by_adjacent(tokens: &[ZirToken], idx: usize, kind: SyntaxKind) -> bool {
    tokens
        .get(idx + 1)
        .is_some_and(|next| next.kind == kind && tokens[idx].end == next.start)
}

/// Extracts the target `Self` type and optional trait name from an `impl` header token stream
/// (e.g., `impl<T> MyTrait for MyStruct<T>` -> `["MyTrait", "MyStruct"]`).
fn extract_impl_header_targets(source: &str, sig_tokens: &[ZirToken]) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut angle_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut seen_impl = false;
    while i < sig_tokens.len() {
        let tok = sig_tokens[i];
        match tok.kind {
            SyntaxKind::IMPL_KW => {
                seen_impl = true;
            }
            SyntaxKind::WHERE_KW | SyntaxKind::L_CURLY => break,
            SyntaxKind::L_ANGLE => angle_depth += 1,
            SyntaxKind::R_ANGLE
                if !is_preceded_by_adjacent(sig_tokens, i, SyntaxKind::MINUS)
                    && !is_preceded_by_adjacent(sig_tokens, i, SyntaxKind::EQ) =>
            {
                angle_depth = angle_depth.saturating_sub(1);
            }
            SyntaxKind::L_PAREN => paren_depth += 1,
            SyntaxKind::R_PAREN => paren_depth = paren_depth.saturating_sub(1),
            SyntaxKind::IDENT if seen_impl && angle_depth == 0 && paren_depth == 0 => {
                let name = &source[tok.start..tok.end];
                if !is_colon2(sig_tokens, i + 1)
                    && !is_builtin_ident(name)
                    && !out.iter().any(|s| s == name)
                {
                    out.push(name.to_owned());
                }
            }
            _ => {}
        }
        i += 1;
    }
    out
}

fn is_std_core_use_tokens(source: &str, tokens: &[ZirToken]) -> bool {
    let mut saw_use = false;
    for tok in tokens {
        if tok.kind == SyntaxKind::USE_KW {
            saw_use = true;
            continue;
        }
        if !saw_use {
            continue;
        }
        if tok.kind == SyntaxKind::COLON {
            continue;
        }
        if tok.kind == SyntaxKind::IDENT {
            let root = &source[tok.start..tok.end];
            return matches!(root, "core" | "std" | "alloc");
        }
        break;
    }
    false
}

/// Collects candidate referenced item identifiers inside `item_tokens`, ignoring field accesses
/// (`.field`), local `let [mut] x = ...` and `fn` parameter bindings, and builtin names.
fn collect_item_ident_refs(
    source: &str,
    item_tokens: &[ZirToken],
    self_name: Option<&str>,
    kind: SliceItemKind,
) -> BTreeSet<String> {
    let mut refs = BTreeSet::new();
    let mut locals = BTreeSet::new();

    if kind == SliceItemKind::Fn {
        // Capture `fn` parameter binding names (`fn foo(mut a: T, b: U)`) before the body `{`.
        if let Some(fn_pos) = item_tokens.iter().position(|t| t.kind == SyntaxKind::FN_KW) {
            let mut paren_depth = 0usize;
            let mut in_params = false;
            for k in (fn_pos + 1)..item_tokens.len() {
                match item_tokens[k].kind {
                    SyntaxKind::L_PAREN => {
                        paren_depth += 1;
                        if paren_depth == 1 {
                            in_params = true;
                        }
                    }
                    SyntaxKind::R_PAREN => {
                        paren_depth = paren_depth.saturating_sub(1);
                        if in_params && paren_depth == 0 {
                            break;
                        }
                    }
                    SyntaxKind::L_CURLY if paren_depth == 0 => break,
                    SyntaxKind::IDENT
                        if in_params
                            && paren_depth == 1
                            && item_tokens
                                .get(k + 1)
                                .is_some_and(|n| n.kind == SyntaxKind::COLON)
                            && !is_colon2(item_tokens, k + 1) =>
                    {
                        locals.insert(&source[item_tokens[k].start..item_tokens[k].end]);
                    }
                    _ => {}
                }
            }
        }

        // Capture `let [mut] <ident>` local bindings.
        for i in 0..item_tokens.len() {
            if item_tokens[i].kind == SyntaxKind::LET_KW
                && let Some(next) = item_tokens.get(i + 1)
            {
                let binding_tok = if next.kind == SyntaxKind::MUT_KW {
                    item_tokens.get(i + 2)
                } else {
                    Some(next)
                };
                if let Some(bt) = binding_tok
                    && bt.kind == SyntaxKind::IDENT
                {
                    locals.insert(&source[bt.start..bt.end]);
                }
            }
        }
    }

    for i in 0..item_tokens.len() {
        let tok = item_tokens[i];
        if tok.kind != SyntaxKind::IDENT {
            continue;
        }
        let ident = &source[tok.start..tok.end];
        if is_builtin_ident(ident) || self_name == Some(ident) {
            continue;
        }
        if i > 0 && item_tokens[i - 1].kind == SyntaxKind::DOT {
            continue;
        }
        let next_is_call_or_path = item_tokens.get(i + 1).is_some_and(|n| {
            matches!(n.kind, SyntaxKind::L_PAREN | SyntaxKind::L_CURLY)
        }) || is_colon2(item_tokens, i + 1);
        if locals.contains(ident) && !next_is_call_or_path {
            continue;
        }
        if !is_pascal_case(ident)
            && item_tokens.get(i + 1).is_some_and(|n| n.kind == SyntaxKind::COLON)
            && !is_colon2(item_tokens, i + 1)
            && i > 0
            && matches!(
                item_tokens[i - 1].kind,
                SyntaxKind::COMMA | SyntaxKind::L_CURLY | SyntaxKind::L_PAREN
            )
        {
            continue;
        }
        refs.insert(ident.to_owned());
    }
    refs
}

/// Multi-file crate index allowing 1-hop resolution across sibling `.rs` files in one crate.
#[derive(Debug, Default)]
pub(crate) struct CrateSliceIndex {
    pub(crate) items: Vec<ParsedItem>,
    /// Definition name -> indices into `items`.
    pub(crate) defs_by_name: BTreeMap<String, Vec<usize>>,
    /// Target type/trait name -> indices of `impl` blocks in `items`.
    pub(crate) impls_by_target: BTreeMap<String, Vec<usize>>,
}

impl CrateSliceIndex {
    /// Builds a `CrateSliceIndex` across a collection of `(rel_path, source)` files.
    pub(crate) fn build(
        files: &BTreeMap<String, String>,
        extensions: Extensions,
        alloc: Alloc<'_>,
    ) -> Self {
        let mut idx = Self::default();
        for (rel, src) in files {
            let parsed = parse_top_level_items(rel, src, extensions, alloc);
            for item in parsed {
                let item_idx = idx.items.len();
                if item.kind.is_def()
                    && let Some(name) = &item.name
                {
                    idx.defs_by_name.entry(name.clone()).or_default().push(item_idx);
                }
                if item.kind == SliceItemKind::Impl {
                    for target in &item.impl_targets {
                        idx.impls_by_target.entry(target.clone()).or_default().push(item_idx);
                    }
                }
                idx.items.push(item);
            }
        }
        idx
    }
}

/// Pass 0 helper for `perses`: given a large Rust source file and an optional `target_hint`
/// function name, returns candidate 1-hop dependency closure sources (preserving inner `#![...]`
/// crate attributes and strictly smaller than `source`) so `perses` can jump from 5,000 lines
/// straight to ~80 lines in O(1) oracle calls before starting `ddmin`.
pub(crate) fn extract_1hop_candidate_sources(
    source: &str,
    target_hint: Option<&str>,
    extensions: Extensions,
    alloc: Alloc<'_>,
) -> Vec<(String, String)> {
    let mut files = BTreeMap::new();
    files.insert("src/lib.rs".to_owned(), source.to_owned());
    let index = CrateSliceIndex::build(&files, extensions, alloc);
    let total_items = index.items.len();
    if total_items < 4 {
        return Vec::new();
    }

    // Preserve crate-level inner attributes (`#![feature(...)]`, `#![no_std]`, `#![no_main]`,
    // `#![blaze::edition = "..."]`) so Pass 0 never drops required crate headers.
    let file_attr_header = extract_file_attrs_header(source, extensions, alloc);

    let mut root_indices: Vec<usize> = Vec::new();
    if let Some(hint) = target_hint {
        for (i, it) in index.items.iter().enumerate() {
            if it.kind == SliceItemKind::Fn && it.name.as_deref() == Some(hint) {
                root_indices.push(i);
            }
        }
    }
    for (i, it) in index.items.iter().enumerate() {
        if it.kind == SliceItemKind::Fn
            && it.name.as_deref() == Some("main")
            && !root_indices.contains(&i)
        {
            root_indices.push(i);
        }
    }
    if root_indices.is_empty() {
        let mut scored: Vec<(usize, usize)> = index
            .items
            .iter()
            .enumerate()
            .filter(|(_, it)| it.kind == SliceItemKind::Fn && it.name.is_some() && !it.is_test_item)
            .map(|(i, it)| (it.refs.len(), i))
            .collect();
        if scored.is_empty() {
            scored = index
                .items
                .iter()
                .enumerate()
                .filter(|(_, it)| it.kind == SliceItemKind::Fn && it.name.is_some())
                .map(|(i, it)| (it.refs.len(), i))
                .collect();
        }
        scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for (_, idx) in scored.into_iter().take(6) {
            root_indices.push(idx);
        }
    }

    let mut out = Vec::new();
    for root_idx in root_indices {
        let root = &index.items[root_idx];
        let Some(fn_name) = root.name.clone() else {
            continue;
        };
        let mut keep: BTreeSet<usize> = BTreeSet::new();
        keep.insert(root_idx);
        for (i, it) in index.items.iter().enumerate() {
            if it.file_rel == root.file_rel && it.is_std_use {
                keep.insert(i);
            }
        }
        let mut direct_defs: BTreeSet<String> = BTreeSet::new();
        for ident in &root.refs {
            if let Some(def_indices) = index.defs_by_name.get(ident) {
                for &d in def_indices {
                    keep.insert(d);
                }
                direct_defs.insert(ident.clone());
            }
        }
        for def_name in &direct_defs {
            if let Some(impl_indices) = index.impls_by_target.get(def_name) {
                for &imp in impl_indices {
                    keep.insert(imp);
                }
            }
        }
        if keep.len() >= total_items {
            continue;
        }
        let mut candidate = String::with_capacity(source.len() / 2);
        if !file_attr_header.is_empty() {
            candidate.push_str(&file_attr_header);
            candidate.push('\n');
        }
        for &idx in &keep {
            candidate.push_str(index.items[idx].text.trim());
            candidate.push_str("\n\n");
        }
        if candidate.len() < source.len() {
            out.push((fn_name, candidate));
        }
    }
    out
}

fn extract_file_attrs_header(source: &str, extensions: Extensions, alloc: Alloc<'_>) -> String {
    let Ok(zir) = blaze_zir::outline_with_extensions(
        source,
        Edition::CURRENT,
        Bodies::Skipped,
        extensions,
        alloc,
    ) else {
        return String::new();
    };
    let mut header = String::new();
    {
        let outline = zir.view().outline();
        for attr in outline.file_attrs() {
            let s = attr.range.start as usize;
            let e = attr.range.end as usize;
            if valid_span(source, s, e) {
                header.push_str(source[s..e].trim());
                header.push('\n');
            }
        }
    }
    zir.drop_with(alloc);
    header
}

// =============================================================================
// Syntax-Aware Hierarchical Reduction Span Finders (Used by `perses` Pass 3c)
// =============================================================================

/// Finds byte spans of removable `match` arms inside `[body_start..body_end]` using `blaze_zir`
/// token kinds (`MATCH_KW`, `L_CURLY`, `R_CURLY`, adjacent `EQ`+`R_ANGLE` `=>`, `COMMA`).
pub(crate) fn match_arm_spans(
    source: &str,
    body_start: usize,
    body_end: usize,
    extensions: Extensions,
    alloc: Alloc<'_>,
) -> Vec<(usize, usize)> {
    let tokens = tokenize_with_zir(source, extensions, alloc);
    let body_toks = tokens_in_range(&tokens, body_start, body_end);
    let mut arms = Vec::new();
    let mut i = 0usize;

    while i < body_toks.len() {
        if body_toks[i].kind != SyntaxKind::MATCH_KW {
            i += 1;
            continue;
        }
        let mut j = i + 1;
        let mut paren = 0usize;
        let mut brack = 0usize;
        while j < body_toks.len() {
            match body_toks[j].kind {
                SyntaxKind::L_PAREN => paren += 1,
                SyntaxKind::R_PAREN => paren = paren.saturating_sub(1),
                SyntaxKind::L_BRACK => brack += 1,
                SyntaxKind::R_BRACK => brack = brack.saturating_sub(1),
                SyntaxKind::L_CURLY if paren == 0 && brack == 0 => break,
                _ => {}
            }
            j += 1;
        }
        if j >= body_toks.len() || body_toks[j].kind != SyntaxKind::L_CURLY {
            i += 1;
            continue;
        }

        let mut k = j + 1;
        let mut block_arms: Vec<(usize, usize)> = Vec::new();
        let mut arm_start_idx = k;
        let mut seen_arrow = false;
        let mut depth = 0usize;

        while k < body_toks.len() {
            let tk = body_toks[k];
            match tk.kind {
                SyntaxKind::L_CURLY | SyntaxKind::L_PAREN | SyntaxKind::L_BRACK => {
                    depth = (depth + 1).min(MAX_DELIM_DEPTH);
                }
                SyntaxKind::R_CURLY if depth == 0 => {
                    if seen_arrow && arm_start_idx < k {
                        let s = body_toks[arm_start_idx].start;
                        let e = body_toks[k - 1].end;
                        if valid_span(source, s, e) {
                            block_arms.push((s, e));
                        }
                    }
                    break;
                }
                SyntaxKind::R_CURLY => {
                    depth = depth.saturating_sub(1);
                    let continues_expr = body_toks.get(k + 1).is_some_and(|n| {
                        matches!(n.kind, SyntaxKind::ELSE_KW | SyntaxKind::DOT | SyntaxKind::QUESTION)
                    });
                    if depth == 0 && seen_arrow && !continues_expr {
                        let end_tok = if body_toks
                            .get(k + 1)
                            .is_some_and(|n| n.kind == SyntaxKind::COMMA)
                        {
                            k += 1;
                            body_toks[k].end
                        } else {
                            tk.end
                        };
                        let s = body_toks[arm_start_idx].start;
                        if valid_span(source, s, end_tok) {
                            block_arms.push((s, end_tok));
                        }
                        arm_start_idx = k + 1;
                        seen_arrow = false;
                    }
                }
                SyntaxKind::R_PAREN | SyntaxKind::R_BRACK => {
                    depth = depth.saturating_sub(1);
                }
                SyntaxKind::EQ if depth == 0 && is_fat_arrow(body_toks, k) => {
                    seen_arrow = true;
                    k += 1;
                }
                SyntaxKind::COMMA if depth == 0 && seen_arrow => {
                    let s = body_toks[arm_start_idx].start;
                    let e = tk.end;
                    if valid_span(source, s, e) {
                        block_arms.push((s, e));
                    }
                    arm_start_idx = k + 1;
                    seen_arrow = false;
                }
                _ => {}
            }
            k += 1;
        }

        if block_arms.len() >= 2 {
            block_arms.pop();
            arms.extend(block_arms);
        }
        i = j + 1;
    }
    arms
}

/// Finds RHS expression spans of `let pat [: Ty] = <expr>;` statements inside `[body_start..body_end]`
/// so Pass 3c can simplify complex expressions to `0` / `Default::default()` / `todo!()` / `loop {}`.
pub(crate) fn rhs_expr_spans(
    source: &str,
    body_start: usize,
    body_end: usize,
    extensions: Extensions,
    alloc: Alloc<'_>,
) -> Vec<(usize, usize)> {
    let tokens = tokenize_with_zir(source, extensions, alloc);
    let body_toks = tokens_in_range(&tokens, body_start, body_end);
    let mut spans = Vec::new();
    let mut i = 0usize;

    while i < body_toks.len() {
        if body_toks[i].kind != SyntaxKind::LET_KW {
            i += 1;
            continue;
        }
        // Skip `if let`, `while let`, and `&& let` chain conditions.
        if i > 0
            && matches!(
                body_toks[i - 1].kind,
                SyntaxKind::IF_KW | SyntaxKind::WHILE_KW | SyntaxKind::AMP
            )
        {
            i += 1;
            continue;
        }
        let mut j = i + 1;
        let mut depth = 0usize;
        let mut eq_idx = None;
        let mut semi_idx = None;
        while j < body_toks.len() {
            match body_toks[j].kind {
                SyntaxKind::L_PAREN | SyntaxKind::L_BRACK | SyntaxKind::L_CURLY => {
                    depth = (depth + 1).min(MAX_DELIM_DEPTH);
                }
                SyntaxKind::R_PAREN | SyntaxKind::R_BRACK | SyntaxKind::R_CURLY => {
                    depth = depth.saturating_sub(1);
                }
                SyntaxKind::EQ
                    if depth == 0
                        && eq_idx.is_none()
                        && !is_preceded_by_adjacent(body_toks, j, SyntaxKind::EQ)
                        && !is_preceded_by_adjacent(body_toks, j, SyntaxKind::BANG)
                        && !is_preceded_by_adjacent(body_toks, j, SyntaxKind::L_ANGLE)
                        && !is_preceded_by_adjacent(body_toks, j, SyntaxKind::R_ANGLE)
                        && !is_followed_by_adjacent(body_toks, j, SyntaxKind::EQ)
                        && !is_followed_by_adjacent(body_toks, j, SyntaxKind::R_ANGLE) =>
                {
                    eq_idx = Some(j);
                }
                SyntaxKind::SEMICOLON if depth == 0 => {
                    semi_idx = Some(j);
                    break;
                }
                _ => {}
            }
            j += 1;
        }
        if let (Some(eq), Some(semi)) = (eq_idx, semi_idx)
            && eq + 1 < semi
        {
            let s = body_toks[eq + 1].start;
            let e = body_toks[semi - 1].end;
            if valid_span(source, s, e) && e.saturating_sub(s) > 4 {
                spans.push((s, e));
            }
        }
        i = j + 1;
    }
    spans
}

/// Finds removable named field spans (including trailing comma when present) inside a `struct`
/// field list `[body_start..body_end]` using `blaze_zir` tokens.
pub(crate) fn struct_field_spans(
    source: &str,
    body_start: usize,
    body_end: usize,
    extensions: Extensions,
    alloc: Alloc<'_>,
) -> Vec<(usize, usize)> {
    let tokens = tokenize_with_zir(source, extensions, alloc);
    let item_toks = tokens_in_range(&tokens, body_start, body_end);

    let Some(open_idx) = item_toks.iter().position(|t| t.kind == SyntaxKind::L_CURLY) else {
        return Vec::new();
    };
    let mut fields = Vec::new();
    let mut field_start = open_idx + 1;
    let mut depth = 0usize;
    let mut k = open_idx + 1;

    while k < item_toks.len() {
        let tk = item_toks[k];
        match tk.kind {
            SyntaxKind::L_PAREN | SyntaxKind::L_BRACK | SyntaxKind::L_CURLY => {
                depth = (depth + 1).min(MAX_DELIM_DEPTH);
            }
            SyntaxKind::L_ANGLE
                if !is_preceded_by_adjacent(item_toks, k, SyntaxKind::L_ANGLE)
                    && !is_followed_by_adjacent(item_toks, k, SyntaxKind::L_ANGLE)
                    && !is_followed_by_adjacent(item_toks, k, SyntaxKind::EQ) =>
            {
                depth = (depth + 1).min(MAX_DELIM_DEPTH);
            }
            SyntaxKind::R_PAREN | SyntaxKind::R_BRACK => {
                depth = depth.saturating_sub(1);
            }
            SyntaxKind::R_ANGLE
                if !is_preceded_by_adjacent(item_toks, k, SyntaxKind::MINUS)
                    && !is_preceded_by_adjacent(item_toks, k, SyntaxKind::EQ)
                    && !is_preceded_by_adjacent(item_toks, k, SyntaxKind::R_ANGLE)
                    && !is_followed_by_adjacent(item_toks, k, SyntaxKind::R_ANGLE)
                    && !is_followed_by_adjacent(item_toks, k, SyntaxKind::EQ) =>
            {
                depth = depth.saturating_sub(1);
            }
            SyntaxKind::R_CURLY if depth == 0 => {
                if field_start < k {
                    let s = item_toks[field_start].start;
                    let e = item_toks[k - 1].end;
                    if valid_span(source, s, e) {
                        fields.push((s, e));
                    }
                }
                break;
            }
            SyntaxKind::R_CURLY => {
                depth = depth.saturating_sub(1);
            }
            SyntaxKind::COMMA if depth == 0 => {
                if field_start < k {
                    let s = item_toks[field_start].start;
                    let e = tk.end;
                    if valid_span(source, s, e) {
                        fields.push((s, e));
                    }
                }
                field_start = k + 1;
            }
            _ => {}
        }
        k += 1;
    }
    fields
}

/// Finds removable generic parameter spans inside `<T, U, const N: usize>` in an item's signature
/// `[sig_start..sig_end]`, returning `(angle_span, param_spans)` so removing the last parameter
/// cleanly excises the enclosing `<...>` too.
pub(crate) fn generic_param_spans(
    source: &str,
    sig_start: usize,
    sig_end: usize,
    extensions: Extensions,
    alloc: Alloc<'_>,
) -> Option<((usize, usize), Vec<(usize, usize)>)> {
    let tokens = tokenize_with_zir(source, extensions, alloc);
    let sig_toks = tokens_in_range(&tokens, sig_start, sig_end);

    // Advance past outer attributes (`#[...]`) and visibility (`pub(crate)`) to the item keyword.
    let item_kw_idx = sig_toks.iter().position(|t| {
        matches!(
            t.kind,
            SyntaxKind::FN_KW
                | SyntaxKind::STRUCT_KW
                | SyntaxKind::ENUM_KW
                | SyntaxKind::UNION_KW
                | SyntaxKind::TRAIT_KW
                | SyntaxKind::TYPE_KW
                | SyntaxKind::IMPL_KW
        )
    })?;

    let mut open_idx = None;
    for (idx, tok) in sig_toks.iter().enumerate().skip(item_kw_idx + 1) {
        match tok.kind {
            SyntaxKind::L_ANGLE => {
                open_idx = Some(idx);
                break;
            }
            SyntaxKind::L_PAREN | SyntaxKind::L_CURLY | SyntaxKind::WHERE_KW => break,
            _ => {}
        }
    }
    let open = open_idx?;
    let mut depth = 0usize;
    let mut param_start = open + 1;
    let mut params = Vec::new();
    let mut close_byte = None;

    for (k, tok) in sig_toks.iter().enumerate().skip(open + 1) {
        match tok.kind {
            SyntaxKind::L_PAREN | SyntaxKind::L_BRACK | SyntaxKind::L_CURLY => {
                depth = (depth + 1).min(MAX_DELIM_DEPTH);
            }
            SyntaxKind::L_ANGLE
                if !is_preceded_by_adjacent(sig_toks, k, SyntaxKind::L_ANGLE)
                    && !is_followed_by_adjacent(sig_toks, k, SyntaxKind::L_ANGLE)
                    && !is_followed_by_adjacent(sig_toks, k, SyntaxKind::EQ) =>
            {
                depth = (depth + 1).min(MAX_DELIM_DEPTH);
            }
            SyntaxKind::R_PAREN | SyntaxKind::R_BRACK | SyntaxKind::R_CURLY => {
                depth = depth.saturating_sub(1);
            }
            SyntaxKind::R_ANGLE
                if !is_preceded_by_adjacent(sig_toks, k, SyntaxKind::MINUS)
                    && !is_preceded_by_adjacent(sig_toks, k, SyntaxKind::EQ)
                    && !is_preceded_by_adjacent(sig_toks, k, SyntaxKind::R_ANGLE)
                    && !is_followed_by_adjacent(sig_toks, k, SyntaxKind::R_ANGLE)
                    && !is_followed_by_adjacent(sig_toks, k, SyntaxKind::EQ) =>
            {
                if depth == 0 {
                    if param_start < k {
                        let s = sig_toks[param_start].start;
                        let e = sig_toks[k - 1].end;
                        if valid_span(source, s, e) {
                            params.push((s, e));
                        }
                    }
                    close_byte = Some(tok.end);
                    break;
                }
                depth = depth.saturating_sub(1);
            }
            SyntaxKind::COMMA if depth == 0 => {
                if param_start < k {
                    let s = sig_toks[param_start].start;
                    let e = tok.end;
                    if valid_span(source, s, e) {
                        params.push((s, e));
                    }
                }
                param_start = k + 1;
            }
            _ => {}
        }
    }

    let end_byte = close_byte?;
    let start_byte = sig_toks[open].start;
    if params.is_empty() || !valid_span(source, start_byte, end_byte) {
        return None;
    }
    Some(((start_byte, end_byte), params))
}

fn tokenize_with_zir(source: &str, extensions: Extensions, alloc: Alloc<'_>) -> Vec<ZirToken> {
    let Ok(zir) = blaze_zir::outline_with_extensions(
        source,
        Edition::CURRENT,
        Bodies::Skipped,
        extensions,
        alloc,
    ) else {
        return Vec::new();
    };
    let tokens = {
        let view = zir.view();
        collect_zir_tokens(source, view.raw_tokens, view.token_ranges)
    };
    zir.drop_with(alloc);
    tokens
}
