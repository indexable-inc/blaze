//! Request-local body demand. The outline walk operates on base names. Only production
//! tasks, with their concrete views and source keys, enter the final partition.
use super::{CheckScope, Frame, Kind, Name, Planned, SVec, ScopedUnits, SharedAlloc};
use blaze_build_script::guarded::GuardedVec;
use blaze_ids::ContentId;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DeferredReason {
    Dependency,
    ColdTarget,
    ExportWalk,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DemandPolicy {
    RunnableProgram,
    ExportWalk,
    ScopedCheck,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum BodySlotState {
    EagerRoot,
    PredictedReachable,
    ColdRetained,
    Deferred(DeferredReason),
}

impl DemandPolicy {
    pub(super) fn select(scope: CheckScope<'_>, program: bool) -> Self {
        if matches!(scope, CheckScope::Export { .. }) {
            Self::ExportWalk
        } else if program {
            Self::RunnableProgram
        } else {
            Self::ScopedCheck
        }
    }

    pub(super) fn eager_units<'a>(
        self,
        scoped: Option<&'a ScopedUnits>,
        target: Option<&'a ScopedUnits>,
        eager: Option<&'a ScopedUnits>,
    ) -> Option<&'a ScopedUnits> {
        match self {
            Self::RunnableProgram => scoped,
            Self::ExportWalk => target.or(eager),
            Self::ScopedCheck => eager,
        }
    }

    pub(super) fn predicts_entry(self) -> bool {
        self != Self::ExportWalk
    }

    pub(super) fn filter_tasks<'a>(
        self,
        planned: &mut SVec<'a, Planned>,
        prediction: Option<(&[Name], &[Name])>,
        dependency: impl Fn(Name) -> bool,
    ) -> DemandPlan<'a> {
        let plan = DemandPlan::from_tasks(planned, *planned.allocator(), self, prediction, dependency);
        debug_assert!(plan.roots.iter().all(|name| plan.reachable.binary_search(name).is_ok()));
        #[cfg(test)]
        super::r4_tests::reachability::observe_plan(&plan, planned);
        planned.retain(|task| task.name.kind != Kind::BodyCheck || plan.reachable.binary_search(&task.name).is_ok());
        plan
    }

    fn classify(self, name: Name, dependency: bool, prediction: Option<(&[Name], &[Name])>) -> BodySlotState {
        if dependency {
            return BodySlotState::Deferred(DeferredReason::Dependency);
        }
        let unvisited = match self {
            Self::RunnableProgram => BodySlotState::ColdRetained,
            Self::ScopedCheck => BodySlotState::Deferred(DeferredReason::ColdTarget),
            Self::ExportWalk => return BodySlotState::Deferred(DeferredReason::ExportWalk),
        };
        let Some((roots, cold)) = prediction else {
            return BodySlotState::ColdRetained;
        };
        if roots.binary_search(&name).is_ok() {
            BodySlotState::EagerRoot
        } else if cold.binary_search(&name).is_err() {
            BodySlotState::PredictedReachable
        } else {
            unvisited
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct BodySlot {
    pub(super) name: Name,
    pub(super) file: Name,
    pub(super) source: ContentId,
    pub(super) state: BodySlotState,
}

pub(super) struct BodyCatalog<'a> {
    pub(super) slots: SVec<'a, BodySlot>,
}

pub(super) struct DemandPlan<'a> {
    pub(super) catalog: BodyCatalog<'a>,
    /// Sorted projections of the catalog. Only reachable controls membership.
    pub(super) roots: SVec<'a, Name>,
    pub(super) priority: SVec<'a, Name>,
    pub(super) reachable: SVec<'a, Name>,
}

impl<'a> DemandPlan<'a> {
    fn from_tasks(
        planned: &[Planned],
        alloc: SharedAlloc<'a>,
        policy: DemandPolicy,
        prediction: Option<(&[Name], &[Name])>,
        dependency: impl Fn(Name) -> bool,
    ) -> Self {
        let mut slots = SVec::new_in(alloc);
        for task in planned.iter().filter(|task| task.name.kind == Kind::BodyCheck) {
            slots.push(BodySlot {
                name: task.name,
                file: task.file,
                source: task.source,
                state: policy.classify(task.name, dependency(task.file), prediction),
            });
        }
        slots.sort_unstable_by_key(|slot| slot.name);
        slots.dedup_by_key(|slot| slot.name);
        let mut roots = SVec::new_in(alloc);
        let mut priority = SVec::new_in(alloc);
        let mut reachable = SVec::new_in(alloc);
        for slot in &slots {
            match slot.state {
                BodySlotState::EagerRoot => {
                    roots.push(slot.name);
                    priority.push(slot.name);
                }
                BodySlotState::PredictedReachable => priority.push(slot.name),
                BodySlotState::ColdRetained => {}
                BodySlotState::Deferred(_) => continue,
            }
            reachable.push(slot.name);
        }
        Self { catalog: BodyCatalog { slots }, roots, priority, reachable }
    }

    pub(super) fn skipped(&self) -> (u32, u32) {
        let mut deps = 0u32;
        let mut target = 0u32;
        for slot in &self.catalog.slots {
            if let BodySlotState::Deferred(reason) = slot.state {
                match reason {
                    DeferredReason::Dependency => deps = deps.saturating_add(1),
                    DeferredReason::ColdTarget | DeferredReason::ExportWalk => target = target.saturating_add(1),
                }
            }
        }
        (deps, target)
    }
}

#[cfg(test)]
#[test]
fn runnable_membership_is_independent_of_prediction() {
    let tasks = [1, 2, 3, 4].map(|byte| Planned {
        name: Name::new(Kind::BodyCheck, ContentId([byte; 32])),
        phase: blaze_engine::Phase::new(blaze_engine::Stage::Bodies, 0),
        file: Name::file(&[byte]),
        source: ContentId([byte; 32]),
    });
    let plan = |prediction: Option<(&[Name], &[Name])>| DemandPlan::from_tasks(
        &tasks, blaze_own::testing::heap().shared(), DemandPolicy::RunnableProgram,
        prediction, |file| file == tasks[3].file,
    );
    let names = [tasks[0].name, tasks[1].name, tasks[2].name];
    let full = plan(Some((&names[..1], &[])));
    assert_eq!(full.reachable.as_slice(), &names);
    assert_eq!(full.priority.as_slice(), &names);
    assert_eq!(full.roots.as_slice(), &names[..1]);
    for empty in [plan(None), plan(Some((&[], &names)))] {
        assert_eq!(empty.reachable.as_slice(), full.reachable.as_slice());
        assert!(empty.priority.is_empty());
        assert_eq!(empty.skipped(), (1, 0));
        assert_eq!(empty.catalog.slots.len(), tasks.len());
        for (slot, task) in empty.catalog.slots.iter().zip(tasks) {
            assert_eq!((slot.name, slot.file, slot.source), (task.name, task.file, task.source));
            assert_eq!(slot.state, if task.file == tasks[3].file {
                BodySlotState::Deferred(DeferredReason::Dependency)
            } else {
                BodySlotState::ColdRetained
            });
        }
    }
}

/// One outlined source file handed into the pure sans-IO reachability core
/// ([`compute_reachable_body_names`]).
pub(super) struct ReachableSourceFile<'a> {
    pub(super) name: Name,
    pub(super) path: &'a str,
    pub(super) view: blaze_surface::FileItemsView<'a>,
    pub(super) text: &'a str,
    /// Sorted base `Kind::BodyCheck` part names emitted by this file's outline.
    pub(super) body_parts: &'a [Name],
}

/// Pure sans-IO result of [`compute_reachable_body_names`].
pub(super) struct ReachablePlan<'a> {
    pub(super) root_bases: GuardedVec<'a, Name>,
    /// Sorted, deduplicated base `Kind::BodyCheck` names reachable from entry + soundness roots.
    pub(super) reachable_bases: GuardedVec<'a, Name>,
    /// Sorted, deduplicated set of ALL base `Kind::BodyCheck` names positively mapped to an
    /// outline item. Any planned task whose base name is absent from `mapped_bases` is retained
    /// conservatively (fail-closed — only positively-mapped unreachable items are pruned).
    pub(super) mapped_bases: GuardedVec<'a, Name>,
}

/// Traits whose methods can be invoked implicitly by the compiler (drop glue, operators,
/// indexing, deref, formatting, closures, futures, iterators, `?`, global allocator, coercion)
/// without their method name appearing in the caller's tokens.
#[inline]
fn is_implicit_trait(name: &str) -> bool {
    matches!(
        name,
        "Drop" | "DropWith" | "Deref" | "DerefMut" | "Index" | "IndexMut"
            | "Fn" | "FnMut" | "FnOnce" | "AsyncFn" | "AsyncFnMut" | "AsyncFnOnce"
            | "Future" | "IntoFuture" | "Iterator" | "IntoIterator"
            | "Try" | "FromResidual" | "Termination"
            | "Display" | "Debug" | "LowerHex" | "UpperHex" | "Octal" | "Binary"
            | "Pointer" | "LowerExp" | "UpperExp"
            | "PartialEq" | "Eq" | "PartialOrd" | "Ord" | "Hash"
            | "Add" | "Sub" | "Mul" | "Div" | "Rem" | "Neg" | "Not"
            | "BitAnd" | "BitOr" | "BitXor" | "Shl" | "Shr"
            | "AddAssign" | "SubAssign" | "MulAssign" | "DivAssign" | "RemAssign"
            | "BitAndAssign" | "BitOrAssign" | "BitXorAssign" | "ShlAssign" | "ShrAssign"
            | "From" | "Into" | "TryFrom" | "TryInto" | "AsRef" | "AsMut"
            | "Borrow" | "BorrowMut" | "Clone" | "Copy" | "Default" | "Error"
            | "GlobalAlloc" | "Allocator" | "Write" | "Read"
            | "CoerceUnsized" | "DispatchFromDyn"
    )
}

// A custom derive or attribute can register a callback just like a linker attribute.
// Use the same conservative classification as module demand.
pub(super) use blaze_lazy_demand::attr_requires_eager_pull as is_soundness_root_attr;

#[inline]
fn is_ident_start_char(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

#[inline]
fn is_ident_continue_char(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

/// Extracts Rust 2021+ implicit format-string identifier captures (`"{IDENT}"`, `"{CAFÉ:?}"`)
/// AND width/precision `$`-parameter captures (`"{:WIDTH$}"`, `"{:.PREC$}"`) from a string
/// literal without heap allocation.
pub(super) fn scan_format_captures<'a>(lit: &'a str, emit: &mut impl FnMut(&'a str)) {
    let bytes = lit.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            if bytes.get(i + 1) == Some(&b'{') {
                i += 2;
                continue;
            }
            let inner_start = i + 1;
            let mut end = inner_start;
            while end < bytes.len() && bytes[end] != b'}' {
                end += 1;
            }
            if let Some(inner) = lit.get(inner_start..end).filter(|_| end < bytes.len()) {
                let (arg_part, spec_part) = match inner.split_once(':') {
                    Some((arg, spec)) => (arg, Some(spec)),
                    None => (inner, None),
                };
                // Format captures spell raw identifiers without their r# prefix.
                let mut arg_chars = arg_part.chars();
                if arg_chars.next().map_or(false, is_ident_start_char) && arg_chars.all(is_ident_continue_char) {
                    emit(arg_part);
                }
                if let Some(spec) = spec_part {
                    // Scan for `<ident>$` width/precision parameter captures (e.g. `WIDTH$`, `.PREC$`).
                    let mut chars = spec.char_indices().peekable();
                    while let Some((start_idx, ch)) = chars.next() {
                        if is_ident_start_char(ch) {
                            let mut stop_idx = start_idx + ch.len_utf8();
                            while let Some(&(next_idx, next_ch)) = chars.peek() {
                                if is_ident_continue_char(next_ch) {
                                    stop_idx = next_idx + next_ch.len_utf8();
                                    chars.next();
                                } else {
                                    break;
                                }
                            }
                            if matches!(chars.peek(), Some(&(_, '$'))) {
                                if let Some(ident) = spec.get(start_idx..stop_idx) {
                                    emit(ident);
                                }
                            }
                        }
                    }
                }
                i = end + 1;
                continue;
            }
        }
        i += 1;
    }
}

/// Zero-allocation streaming identifier extractor over a Rust source slice (`blaze_lex::tokenize`).
/// Automatically skips comments and whitespace while capturing raw idents and format captures.
fn scan_idents_in_slice<'a>(slice: &'a str, emit: &mut impl FnMut(&'a str)) {
    use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
    let mut pos = 0usize;
    for tok in tokenize(slice, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        let len = usize::try_from(tok.len).unwrap_or(0);
        pos = pos.saturating_add(len);
        if let Some(word) = slice.get(start..pos) {
            if tok.kind == TokenKind::Ident {
                emit(word);
            } else if tok.kind == TokenKind::RawIdent {
                let unraw = word.strip_prefix("r#").unwrap_or(word);
                if !unraw.is_empty() {
                    emit(unraw);
                }
            } else if matches!(tok.kind, TokenKind::Literal { kind: LiteralKind::Str { .. } | LiteralKind::RawStr { .. }, .. }) {
                scan_format_captures(word, emit);
            }
        }
    }
}

/// Extracts `orig as alias` rename edges from a `use` item's text into `aliases` as `(alias, orig)`.
fn extract_use_aliases<'a>(
    use_text: &'a str,
    aliases: &mut GuardedVec<'_, (&'a str, &'a str)>,
    frame: &Frame,
    mut imported: impl FnMut(&'a str),
) {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
    let mut pos = 0usize;
    let mut prev_ident: Option<&'a str> = None;
    let mut prefixes: GuardedVec<'_, Option<&'a str>> = GuardedVec::new_in(frame.arena().alloc());
    let mut saw_as = false;
    let mut in_path = false;
    for tok in tokenize(use_text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        let len = usize::try_from(tok.len).unwrap_or(0);
        pos = pos.saturating_add(len);
        if matches!(tok.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        if matches!(tok.kind, TokenKind::Ident | TokenKind::RawIdent) {
            let Some(word) = use_text.get(start..pos) else { continue };
            if !in_path {
                in_path = word == "use";
                continue;
            }
            let ident = blaze_scope::task::unraw(word);
            imported(ident);
            if saw_as {
                if let Some(orig) = prev_ident.take().filter(|_| word != "_") {
                    aliases.push((ident, orig));
                }
                saw_as = false;
            } else if word == "as" {
                saw_as = true;
            } else if word == "self" {
                // Each nested use tree inherits its enclosing path's last segment.
                prev_ident = prefixes.last().copied().flatten().or(Some(ident));
            } else {
                prev_ident = Some(ident);
            }
        } else {
            saw_as = false;
            if tok.kind == TokenKind::OpenBrace {
                let prefix = prev_ident.take().or_else(|| prefixes.last().copied().flatten());
                prefixes.push(prefix);
            } else if tok.kind == TokenKind::CloseBrace {
                let _ = prefixes.pop();
                prev_ident = None;
            } else if matches!(tok.kind, TokenKind::Comma | TokenKind::Semi) {
                prev_ident = None;
            }
        }
    }
}

pub(super) struct ParsedImplHeader<'a> {
    pub(super) trait_name: Option<&'a str>,
    pub(super) explicit_foreign: bool,
    pub(super) uncertain: bool,
}

#[inline]
fn is_arrow_gt(tokens: &[(blaze_lex::TokenKind, &str)], at: usize) -> bool {
    matches!(at.checked_sub(1).and_then(|i| tokens.get(i)), Some((blaze_lex::TokenKind::Minus | blaze_lex::TokenKind::Eq, _)))
}

#[inline]
fn is_path_prefix(tokens: &[(blaze_lex::TokenKind, &str)], at: usize) -> bool {
    matches!(tokens.get(at + 1), Some((blaze_lex::TokenKind::Colon, _)))
        && matches!(tokens.get(at + 2), Some((blaze_lex::TokenKind::Colon, _)))
}

/// Parses an `impl` header (`impl<...> [Trait<...> for] SelfTy<...> [where ...]`), returning
/// `ParsedImplHeader` (with `trait_name` and fail-closed `uncertain` flag) and pushing every
/// concrete non-keyword, non-generic-param, non-module-prefix type identifier mentioned in the
/// `Self` type or trait generic arguments into `header_types`.
pub(super) fn parse_impl_header<'a>(
    sig: &'a str,
    header_types: &mut GuardedVec<'_, &'a str>,
    frame: &Frame,
) -> ParsedImplHeader<'a> {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
    let mut tokens: GuardedVec<'_, (TokenKind, &'a str)> = GuardedVec::new_in(frame.arena().alloc());
    let mut pos = 0usize;
    for tok in tokenize(sig, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = pos;
        let len = usize::try_from(tok.len).unwrap_or(0);
        pos = pos.saturating_add(len);
        if matches!(tok.kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }) {
            continue;
        }
        if let Some(word) = sig.get(start..pos) {
            tokens.push((tok.kind, word));
        }
    }
    let slice = tokens.as_slice();
    let mut idx = 0usize;
    let mut bracket_depth = 0u32;
    let mut found_impl = false;
    while idx < slice.len() {
        let (kind, word) = slice[idx];
        if kind == TokenKind::OpenBracket {
            bracket_depth += 1;
        } else if kind == TokenKind::CloseBracket {
            bracket_depth = bracket_depth.saturating_sub(1);
        } else if kind == TokenKind::Ident && word == "impl" && bracket_depth == 0 {
            found_impl = true;
            idx += 1;
            break;
        }
        idx += 1;
    }
    if !found_impl {
        return ParsedImplHeader { trait_name: None, explicit_foreign: false, uncertain: true };
    }
    let mut generic_params: GuardedVec<'_, &'a str> = GuardedVec::new_in(frame.arena().alloc());
    let mut uncertain = false;
    if matches!(slice.get(idx), Some((TokenKind::Lt, _))) {
        let mut depth = 0u32;
        let mut paren_depth = 0u32;
        let mut expect_param = true;
        while idx < slice.len() {
            let (kind, word) = slice[idx];
            if matches!(kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
                paren_depth += 1;
            } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
                paren_depth = paren_depth.saturating_sub(1);
            } else if kind == TokenKind::Lt && paren_depth == 0 {
                depth += 1;
                if depth == 1 {
                    expect_param = true;
                }
            } else if kind == TokenKind::Gt && paren_depth == 0 && !is_arrow_gt(slice, idx) {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    idx += 1;
                    break;
                }
            } else if kind == TokenKind::Comma && depth == 1 && paren_depth == 0 {
                expect_param = true;
            } else if matches!(kind, TokenKind::Colon | TokenKind::Eq) && depth == 1 && paren_depth == 0 {
                expect_param = false;
            } else if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) && depth == 1 && paren_depth == 0 && expect_param {
                if word != "const" {
                    generic_params.push(blaze_scope::task::unraw(word));
                    expect_param = false;
                }
            }
            idx += 1;
        }
        if depth != 0 || paren_depth != 0 {
            uncertain = true;
        }
    }
    let head_start = idx;
    let mut head_end = slice.len();
    let mut for_at: Option<usize> = None;
    let mut depth = 0u32;
    for at in head_start..slice.len() {
        let (kind, word) = slice[at];
        if matches!(kind, TokenKind::Lt | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
            depth += 1;
        } else if kind == TokenKind::Gt && !is_arrow_gt(slice, at) {
            depth = depth.saturating_sub(1);
        } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
            depth = depth.saturating_sub(1);
        } else if kind == TokenKind::Ident && word == "where" && depth == 0 {
            head_end = at;
            break;
        } else if kind == TokenKind::Ident && word == "for" && depth == 0 && for_at.is_none() {
            for_at = Some(at);
        }
    }
    if depth != 0 {
        uncertain = true;
    }
    // Only inspect the outer path. A qualified argument in Local<dep::T>
    // says nothing about the origin of Local itself.
    let mut explicit_foreign = false;
    let trait_name = for_at.and_then(|for_idx| {
        let mut d = 0u32;
        let mut last = None;
        for (at, &(kind, word)) in slice.iter().enumerate().take(for_idx).skip(head_start) {
            if matches!(kind, TokenKind::Lt | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
                d += 1;
            } else if kind == TokenKind::Gt && !is_arrow_gt(slice, at) {
                d = d.saturating_sub(1);
            } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
                d = d.saturating_sub(1);
            } else if kind == TokenKind::Colon && d == 0 {
                explicit_foreign = !matches!(slice.get(head_start), Some((_, "crate" | "self" | "super")));
            } else if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) && d == 0 {
                last = Some(blaze_scope::task::unraw(word));
            }
        }
        last
    });
    let mut push_type_ident = |at: usize, word: &'a str| {
        if is_path_prefix(slice, at) {
            return;
        }
        let ident = blaze_scope::task::unraw(word);
        if !generic_params.iter().any(|&p| p == ident)
            && !header_types.iter().any(|&t| t == ident)
        {
            header_types.push(ident);
        }
    };
    if let Some(for_idx) = for_at {
        // Collect concrete type arguments inside trait `<...>` (never module prefixes like `std::fmt`).
        let mut d = 0u32;
        for (at, &(kind, word)) in slice.iter().enumerate().take(for_idx).skip(head_start) {
            if matches!(kind, TokenKind::Lt | TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace) {
                d += 1;
            } else if kind == TokenKind::Gt && !is_arrow_gt(slice, at) {
                d = d.saturating_sub(1);
            } else if matches!(kind, TokenKind::CloseParen | TokenKind::CloseBracket | TokenKind::CloseBrace) {
                d = d.saturating_sub(1);
            } else if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) && d > 0 {
                push_type_ident(at, word);
            }
        }
    }
    let self_start = for_at.map_or(head_start, |at| at + 1);
    for (at, &(kind, word)) in slice.iter().enumerate().take(head_end).skip(self_start) {
        if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) {
            push_type_ident(at, word);
        }
    }
    uncertain |= for_at.is_some() && trait_name.is_none();
    ParsedImplHeader { trait_name, explicit_foreign, uncertain }
}

#[inline]
fn range_in_sorted_by_key<'index, 'src, V>(
    slice: &'index [(&'src str, V)],
    key: &str,
) -> &'index [(&'src str, V)] {
    let lo = slice.partition_point(|&(k, _)| k < key);
    let hi = slice.partition_point(|&(k, _)| k <= key);
    &slice[lo..hi]
}

/// Pure sans-IO demand-driven BFS/Kahn reachability core (Rule 14): computes a conservative set of
/// base `Kind::BodyCheck` names in `files` transitively reachable from `entry_root` + `entry_items`
/// and all runtime/linker soundness roots (`#[start]`, `#[no_mangle]`, `#[export_name]`,
/// `#[used]`, `#[link_section]`, `#[global_allocator]`, `#[panic_handler]`,
/// `#[alloc_error_handler]`, `#[lang]`, anonymous `const _`, and macro-call expansions).
///
/// Unreachable function/const/static bodies are NEVER lexed (only their `FileItemsView` headers
/// are indexed, hitting `O(reachable_bytes + item_headers)`). Returns `None` (fail-closed) when
/// `files` contain `BodyCheck` items yet zero entry/soundness roots were identified.
pub(super) fn compute_reachable_body_names<'a, 'f>(
    files: &[ReachableSourceFile<'a>],
    entry_root: &str,
    entry_items: &[&str],
    frame: &'f Frame,
) -> Option<ReachablePlan<'f>> {
    use blaze_hash::{HashMap, HashSet};
    use blaze_surface::{Item, ItemIndex, ItemKind};

    struct Node<'a> {
        file_idx: usize,
        item: Item,
        name: &'a str,
        parent: Option<usize>,
        end_node: usize,
        base_body_name: Option<Name>,
    }

    struct ImplInfo {
        node_id: usize,
        trait_ready: bool,
        type_ready: bool,
    }

    let entry_file_name = Name::file(entry_root.as_bytes());
    let total_entries = files.iter().try_fold(0usize, |sum, file| sum.checked_add(file.view.len()))?;
    let alloc = frame.arena().alloc();
    let mut nodes: GuardedVec<'f, Node<'a>> = GuardedVec::with_capacity_in(total_entries, alloc);
    let mut by_ident: GuardedVec<'f, (&'a str, usize)> = GuardedVec::with_capacity_in(total_entries, alloc);
    let mut defined_types: HashSet<&'a str, &'f Frame> = HashSet::new_in(frame);
    let mut defined_traits = blaze_own::BTreeSet::new_in(frame);
    let mut imported = blaze_own::BTreeSet::new_in(frame);
    let mut aliases_by_target: HashMap<&'a str, GuardedVec<'f, &'a str>, &'f Frame> = HashMap::new_in(frame);
    let mut use_aliases: GuardedVec<'f, (&'a str, &'a str)> = GuardedVec::new_in(alloc);
    let mut impl_nodes: GuardedVec<'f, usize> = GuardedVec::with_capacity_in(total_entries, alloc);
    let mut mapped_bases: GuardedVec<'f, Name> = GuardedVec::with_capacity_in(total_entries, alloc);

    // Step A: Build item table & symbol indexes from `FileItemsView` headers (0 body lexing!).
    for (fi, file) in files.iter().enumerate() {
        let base_node = nodes.len();
        for (raw_idx, entry) in file.view.items().enumerate() {
            let Ok(index) = u32::try_from(raw_idx) else { return None };
            let item_idx = ItemIndex(index);
            let item = entry.item;
            let unraw = blaze_scope::task::unraw(entry.name);
            let parent = match item.parent {
                Some(p) => {
                    let id = base_node.checked_add(p.at())?;
                    if id >= nodes.len() { return None; }
                    Some(id)
                }
                None => None,
            };
            let end_node = base_node.checked_add(item.end.at())?;
            let base_body_name = if !file.body_parts.is_empty()
                && (crate::work::checked_body_view(file.view, &item).is_some()
                    || crate::work::expansion_entry_view(file.view, &item, file.text))
            {
                let candidate = crate::work::body_name_from_chain(
                    file.name,
                    crate::signature::stored_chain(file.view, item_idx),
                );
                if file.body_parts.binary_search(&candidate).is_ok() {
                    mapped_bases.push(candidate);
                    Some(candidate)
                } else {
                    None
                }
            } else {
                None
            };
            let node_id = nodes.len();
            nodes.push(Node {
                file_idx: fi,
                item,
                name: unraw,
                parent,
                end_node,
                base_body_name,
            });
            match item.kind() {
                ItemKind::Function
                | ItemKind::Const
                | ItemKind::Static
                | ItemKind::Struct
                | ItemKind::Enum
                | ItemKind::Union
                | ItemKind::TypeAlias
                | ItemKind::Trait
                | ItemKind::TraitAlias
                | ItemKind::MacroRules
                | ItemKind::Macro2 => {
                    if unraw.is_empty() {
                        continue;
                    }
                    by_ident.push((unraw, node_id));
                    if matches!(item.kind(), ItemKind::Struct | ItemKind::Enum | ItemKind::Union) {
                        defined_types.insert(unraw);
                    } else if matches!(item.kind(), ItemKind::Trait | ItemKind::TraitAlias) {
                        defined_traits.insert(unraw);
                    } else if item.kind() == ItemKind::TypeAlias
                        && parent.map_or(true, |p| nodes[p].item.kind() == ItemKind::Module)
                    {
                        // Keep every possible target of an ambiguous spelling.
                        if let Some(full) = item.range.get(file.text) {
                            scan_idents_in_slice(full, &mut |name| {
                                if name != unraw {
                                    aliases_by_target.entry(name)
                                        .or_insert_with(|| GuardedVec::new_in(alloc))
                                        .push(unraw);
                                }
                            });
                        }
                    }
                }
                ItemKind::Variant => {
                    if let Some(enum_node) = parent.filter(|_| !unraw.is_empty()) {
                        by_ident.push((unraw, enum_node));
                    }
                }
                ItemKind::Impl => {
                    impl_nodes.push(node_id);
                }
                ItemKind::Use => {
                    if let Some(use_slice) = item.range.get(file.text) {
                        // Program demand can span crates. A same-named trait elsewhere
                        // in the input doesn't prove an imported trait is local.
                        extract_use_aliases(use_slice, &mut use_aliases, frame, |name| {
                            imported.insert((fi, name));
                        });
                    }
                }
                ItemKind::Module | ItemKind::ExternCrate | ItemKind::Field | ItemKind::ExternBlock
                | ItemKind::MacroCall | ItemKind::Error | ItemKind::Unhandled => {}
            }
        }
    }
    mapped_bases.sort_unstable();
    mapped_bases.dedup();
    if mapped_bases.is_empty() {
        return Some(ReachablePlan {
            root_bases: GuardedVec::new_in(alloc),
            reachable_bases: GuardedVec::new_in(alloc),
            mapped_bases,
        });
    }

    by_ident.sort_unstable();
    by_ident.dedup();
    use_aliases.sort_unstable();
    use_aliases.dedup();
    for &(alias, target) in &use_aliases {
        aliases_by_target.entry(target).or_insert_with(|| GuardedVec::new_in(alloc)).push(alias);
    }

    // A header can wait for a type event iff it names a concrete local type
    // or an alias leading to one. Compute this once, even for cyclic renames.
    let mut pending_types: GuardedVec<'f, &'a str> = GuardedVec::new_in(alloc);
    pending_types.extend_from_iter(defined_types.iter().copied());
    let mut local_types = HashSet::new_in(frame);
    while let Some(name) = pending_types.pop() {
        if local_types.insert(name) {
            if let Some(aliases) = aliases_by_target.get(name) {
                pending_types.extend_from_slice(aliases.as_slice());
            }
        }
    }

    // Index `impl` blocks by header type/trait names (lexing ONLY the tiny impl signature!),
    // resolving trait aliases through `use_aliases` so `use core::ops::Drop as Cleanup; impl Cleanup for Guard`
    // is still classified as an implicit trait.
    let mut impl_infos: GuardedVec<'f, ImplInfo> = GuardedVec::with_capacity_in(impl_nodes.len(), alloc);
    let mut impls_by_type: HashMap<&'a str, GuardedVec<'f, usize>, &'f Frame> = HashMap::new_in(frame);
    let mut impls_by_trait: GuardedVec<'f, (&'a str, usize)> = GuardedVec::with_capacity_in(impl_nodes.len(), alloc);
    let mut header_types: GuardedVec<'f, &'a str> = GuardedVec::new_in(frame.arena().alloc());
    let mut alias_stack: GuardedVec<'f, &'a str> = GuardedVec::with_capacity_in(use_aliases.len() + 1, alloc);
    let mut alias_seen = blaze_own::BTreeSet::new_in(frame);
    for &node_id in impl_nodes.iter() {
        let node = nodes.get(node_id)?;
        let file = files.get(node.file_idx)?;
        let sig_slice = node.item.in_file(node.item.signature).get(file.text)?;
        header_types.clear();
        let parsed = parse_impl_header(sig_slice, &mut header_types, frame);
        let trait_name = parsed.trait_name;
        let impl_idx = impl_infos.len();
        // A dependency can call these methods without any local call-site token.
        // Only a positively local trait can wait for the trait side of the join.
        let mut external_trait = parsed.uncertain || parsed.explicit_foreign;
        if let Some(tr) = trait_name {
            alias_seen.clear();
            alias_stack.push(tr);
            while let Some(cur) = alias_stack.pop() {
                if !alias_seen.insert(cur) {
                    continue;
                }
                if !defined_traits.contains(cur) || imported.contains(&(node.file_idx, cur)) || is_implicit_trait(cur) {
                    external_trait = true;
                }
                impls_by_trait.push((cur, impl_idx));
                for &(_, orig) in range_in_sorted_by_key(use_aliases.as_slice(), cur) {
                    alias_stack.push(orig);
                }
            }
        }
        let has_member_macro = (node_id + 1..node.end_node.min(nodes.len()))
            .any(|child| nodes[child].item.kind() == ItemKind::MacroCall && nodes[child].base_body_name.is_some());
        // Store only direct edges. Many impls can share the same alias.
        let mut has_local_type = false;
        for &ident in &header_types {
            if local_types.contains(ident) {
                has_local_type = true;
                impls_by_type.entry(ident).or_insert_with(|| GuardedVec::new_in(alloc)).push(impl_idx);
            }
        }
        impl_infos.push(ImplInfo {
            node_id,
            trait_ready: external_trait || has_member_macro,
            type_ready: !has_local_type,
        });
    }

    impls_by_trait.sort_unstable();
    impls_by_trait.dedup();

    // Step B: Seed Wave 0 (entry points + linker/runtime soundness roots).
    let mut visited_nodes = GuardedVec::with_capacity_in(nodes.len(), alloc);
    visited_nodes.resize(nodes.len(), false);
    let mut visited_idents: blaze_own::BTreeSet<&'a str, &'f Frame> = blaze_own::BTreeSet::new_in(frame);
    // Now the local closure doubles as the set of type events still to fire.
    let mut unreached_types = local_types;
    let mut frontier: GuardedVec<'f, usize> = GuardedVec::with_capacity_in(nodes.len(), alloc);
    let mut next_frontier: GuardedVec<'f, usize> = GuardedVec::with_capacity_in(nodes.len(), alloc);
    let mut pending_idents: GuardedVec<'f, &'a str> = GuardedVec::new_in(alloc);

    let seed_node = |node_id: usize, visited_nodes: &mut [bool], frontier: &mut GuardedVec<'f, usize>| {
        if let Some(slot) = visited_nodes.get_mut(node_id).filter(|slot| !**slot) {
            *slot = true;
            frontier.push(node_id);
        }
    };

    // Each side becomes ready at most once. An impl with no concrete local
    // type (including a blanket impl) has no type event to wait for.
    let activate_impl = |info: &ImplInfo, visited: &mut [bool], wave: &mut GuardedVec<'f, usize>| -> Option<()> {
        if info.trait_ready && info.type_ready {
            let id = info.node_id;
            seed_node(id, visited, wave);
            for child in (id + 1)..nodes.get(id)?.end_node.min(nodes.len()) {
                if nodes[child].base_body_name.is_some() || nodes[child].item.kind() == ItemKind::TypeAlias {
                    seed_node(child, visited, wave);
                }
            }
        }
        Some(())
    };

    let mut entry_items = GuardedVec::from_slice_in(entry_items, alloc);
    entry_items.sort_unstable();
    let mut entry_file_has_bodies = false;
    let mut entry_fn_seeded = false;
    for (node_id, node) in nodes.iter().enumerate() {
        let file = files.get(node.file_idx)?;
        let is_entry_file = file.name == entry_file_name || file.path == entry_root;
        if is_entry_file && node.base_body_name.is_some() {
            entry_file_has_bodies = true;
        }
        let mut is_root = false;
        if is_entry_file
            && node.item.kind() == ItemKind::Function
            && entry_items.binary_search(&node.name).is_ok()
            && node.parent.map_or(true, |p| nodes[p].item.kind() == ItemKind::Module)
        {
            is_root = true;
            entry_fn_seeded = true;
        }
        if !is_root && node.base_body_name.is_some() {
            let has_root_attr = file.view.attrs(&node.item).any(|attr| {
                !attr.inner
                    && !matches!(attr.kind, blaze_surface::AttrKind::Doc | blaze_surface::AttrKind::Cfg)
                    && is_soundness_root_attr(node.item.text(file.text, attr.range), frame)
            });
            let is_anon_const = node.item.kind() == ItemKind::Const && node.item.name.is_none();
            let is_macro_call = node.item.kind() == ItemKind::MacroCall;
            if has_root_attr || is_anon_const || is_macro_call {
                is_root = true;
            }
        }
        if is_root {
            seed_node(node_id, visited_nodes.as_mut_slice(), &mut frontier);
        }
    }

    // A glob re-export need not spell the entry name anywhere in the root.
    // Follow the requested names and all their renames even if other roots exist.
    if !entry_fn_seeded {
        alias_seen.clear();
        while let Some(ident) = entry_items.pop() {
            if !alias_seen.insert(ident) {
                continue;
            }
            for &(_, orig) in range_in_sorted_by_key(use_aliases.as_slice(), ident) {
                entry_items.push(orig);
            }
            for &(_, target) in range_in_sorted_by_key(by_ident.as_slice(), ident) {
                seed_node(target, visited_nodes.as_mut_slice(), &mut frontier);
            }
        }
    }

    for info in &impl_infos {
        activate_impl(info, visited_nodes.as_mut_slice(), &mut frontier)?;
    }

    if frontier.is_empty() && entry_file_has_bodies {
        return None;
    }

    let mut root_bases = GuardedVec::new_in(alloc);
    for &id in &frontier {
        if let Some(name) = nodes.get(id)?.base_body_name {
            root_bases.push(name);
        }
    }
    root_bases.sort_unstable();
    root_bases.dedup();

    // Step C: BFS / Kahn frontier waves (lazy lexing of reached items ONLY!).
    while !frontier.is_empty() {
        next_frontier.clear();
        pending_idents.clear();

        for &node_id in frontier.iter() {
            let node = nodes.get(node_id)?;
            let file = files.get(node.file_idx)?;

            if let Some(parent_id) = node.parent.filter(|&id| {
                matches!(nodes[id].item.kind(), ItemKind::Impl | ItemKind::Trait)
            }) {
                seed_node(parent_id, visited_nodes.as_mut_slice(), &mut next_frontier);
            }

            match node.item.kind() {
                ItemKind::Impl | ItemKind::Trait | ItemKind::TraitAlias => {
                    // Include required method signatures and associated types, even
                    // when they have no body task. The trait header names supertraits.
                    if node.item.kind() == ItemKind::Trait {
                        for child in (node_id + 1)..node.end_node.min(nodes.len()) {
                            if nodes[child].parent == Some(node_id) {
                                seed_node(child, visited_nodes.as_mut_slice(), &mut next_frontier);
                            }
                        }
                    }
                    let sig_slice = node.item.in_file(node.item.signature).get(file.text)?;
                    scan_idents_in_slice(sig_slice, &mut |ident| pending_idents.push(ident));
                }
                ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::TypeAlias
                | ItemKind::Function
                | ItemKind::Const
                | ItemKind::Static
                | ItemKind::MacroCall
                | ItemKind::MacroRules
                | ItemKind::Macro2 => {
                    if let Some(full) = node.item.range.get(file.text) {
                        scan_idents_in_slice(full, &mut |ident| pending_idents.push(ident));
                    }
                }
                ItemKind::Module | ItemKind::Use | ItemKind::ExternCrate | ItemKind::Variant
                | ItemKind::Field | ItemKind::ExternBlock | ItemKind::Error | ItemKind::Unhandled => {}
            }
        }

        for &raw_ident in pending_idents.iter() {
            alias_stack.clear();
            alias_stack.push(raw_ident);
            while let Some(ident) = alias_stack.pop() {
                if !visited_idents.insert(ident) {
                    continue;
                }
                for &(_, orig) in range_in_sorted_by_key(use_aliases.as_slice(), ident) {
                    alias_stack.push(orig);
                }
                for &(_, target) in range_in_sorted_by_key(by_ident.as_slice(), ident) {
                    seed_node(target, visited_nodes.as_mut_slice(), &mut next_frontier);
                }
                for &(_, idx) in range_in_sorted_by_key(impls_by_trait.as_slice(), ident) {
                    let info = impl_infos.get_mut(idx)?;
                    if !info.trait_ready {
                        info.trait_ready = true;
                        activate_impl(info, visited_nodes.as_mut_slice(), &mut next_frontier)?;
                    }
                }
                if defined_types.contains(ident) {
                    pending_types.push(ident);
                }
            }
        }

        // Reverse aliases unlock impls only. Treating them as lexical uses
        // would also pull in unrelated functions and traits of the same name.
        while let Some(name) = pending_types.pop() {
            if !unreached_types.remove(name) {
                continue;
            }
            if let Some(aliases) = aliases_by_target.get(name) {
                pending_types.extend_from_slice(aliases.as_slice());
            }
            if let Some(indices) = impls_by_type.get(name) {
                for &idx in indices {
                    let info = impl_infos.get_mut(idx)?;
                    if !info.type_ready {
                        info.type_ready = true;
                        activate_impl(info, visited_nodes.as_mut_slice(), &mut next_frontier)?;
                    }
                }
            }
        }

        core::mem::swap(&mut frontier, &mut next_frontier);
    }

    // Step D: Collect sorted base `Kind::BodyCheck` names for every reached body-bearing node.
    let mut reachable_bases: GuardedVec<'f, Name> = GuardedVec::new_in(alloc);
    for (node, &visited) in nodes.iter().zip(visited_nodes.iter()) {
        if let Some(base_name) = node.base_body_name.filter(|_| visited) {
            reachable_bases.push(base_name);
        }
    }
    reachable_bases.sort_unstable();
    reachable_bases.dedup();
    if reachable_bases.is_empty() && !mapped_bases.is_empty() {
        return None;
    }
    Some(ReachablePlan {
        root_bases,
        reachable_bases,
        mapped_bases,
    })
}

#[cfg(test)]
#[test]
fn impl_paths_distinguish_trait_qualification_from_nested_types() -> Result<(), bstd::mem::MemError> {
    let frame = Frame::new(bstd::mem::Tag::Query)?;
    let mut types = GuardedVec::new_in(frame.arena().alloc());
    for (sig, foreign) in [
        ("impl ::dep::Callback for &Local", true),
        ("impl dep::Callback for [Local]", true),
        ("impl crate::Callback for [Local; N]", false),
        ("impl self::Callback for (Local, u32)", false),
        ("impl super::Callback for fn() -> Local", false),
        ("impl Callback<dep::Arg> for Local", false),
        ("impl dep::Local for Local", true),
    ] {
        types.clear();
        let parsed = parse_impl_header(sig, &mut types, &frame);
        assert_eq!(parsed.explicit_foreign, foreign, "{sig}");
        assert!(!parsed.uncertain && types.contains(&"Local"), "{sig}");
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn raw_keywords_survive_alias_lookup_and_impl_indexing() -> Result<(), bstd::mem::MemError> {
    let frame = Frame::new(bstd::mem::Tag::Query)?;
    let mut aliases = GuardedVec::new_in(frame.arena().alloc());
    extract_use_aliases("use crate::{r#as as r#type, r#match as invoke};", &mut aliases, &frame, |_| {});
    aliases.sort_unstable();
    let mut called = GuardedVec::new_in(frame.arena().alloc());
    scan_idents_in_slice("r#type(); invoke();", &mut |ident| {
        for &(_, original) in range_in_sorted_by_key(aliases.as_slice(), ident) {
            called.push(original);
        }
    });
    assert_eq!(called.as_slice(), &["as", "match"]);

    let mut types = GuardedVec::new_in(frame.arena().alloc());
    let parsed = parse_impl_header("impl<r#const> r#trait for r#struct<r#const>", &mut types, &frame);
    assert_eq!(parsed.trait_name, Some("trait"));
    assert!(!parsed.uncertain);
    assert_eq!(types.as_slice(), &["struct"]);

    let mut captures = GuardedVec::new_in(frame.arena().alloc());
    scan_format_captures("{type:match$.loop$}", &mut |name| captures.push(name));
    assert_eq!(captures.as_slice(), &["type", "match", "loop"]);
    Ok(())
}

#[cfg(test)]
#[test]
fn self_aliases_follow_nested_use_prefixes() -> Result<(), bstd::mem::MemError> {
    let frame = Frame::new(bstd::mem::Tag::Query)?;
    let mut aliases = GuardedVec::new_in(frame.arena().alloc());
    extract_use_aliases("use foo::{Bar::{self as Baz, union as call}, self as parent};", &mut aliases, &frame, |_| {});
    assert_eq!(aliases.as_slice(), &[("Baz", "Bar"), ("call", "union"), ("parent", "foo")]);
    Ok(())
}
