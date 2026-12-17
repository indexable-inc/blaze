//! Report direct store result discards and error paths that manufacture a cache miss.
//! Work from the discard back to its call, using the engine's delimiter table. A store
//! call nested inside some other operation is no evidence about that operation's result.

use super::{Kind, Module, Sink, View, closure_end, find_fn_parts, path_end};
use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};
use crate::engine::K;
use crate::loop_tokens::is_map_or_set_type_name;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::SilentStoreErrorDrop,
    template: Template::SilentStoreErrorDrop,
    name: "silent-store-error-drop",
    lint: "silent_store_error_drop",
    version: 13,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "discard",
            message: "discards a store result: propagate the failure or report its cause",
        },
        Kind {
            name: "miss",
            message: "turns a store failure into a cache miss: preserve the error separately from absence",
        },
    ],
};

fn error_type(v: &View<'_, '_>, at: usize) -> bool {
    matches!(v.ident(at), Some("SnapshotError" | "StoreError" | "StoreRefusal"))
}

/// Advance once to each candidate. Record which declaration each use saw,
/// including receivers in earlier assignments, before later shadowing.
pub(crate) struct Bindings<'u> {
    next: usize,
    active: Map<&'u str, usize>,
    restore: Vec<(usize, &'u str, Option<usize>)>,
    scopes: Vec<(usize, usize)>,
    functions: Vec<(usize, bool)>,
    last_use: Map<&'u str, usize>,
    declarations: Map<usize, usize>,
}

impl<'u> Bindings<'u> {
    pub(crate) fn new() -> Self {
        Self {
            next: 0, active: Map::new(), restore: Vec::new(),
            scopes: Vec::new(), functions: Vec::new(), last_use: Map::new(),
            declarations: Map::new(),
        }
    }

    pub(crate) fn free(self) using alloc: Alloc<'_> {
        self.active.free();
        self.restore.free();
        self.scopes.free();
        self.functions.free();
        self.last_use.free();
        self.declarations.free();
    }

    fn advance(&mut self, v: &View<'u, '_>, through: usize) using alloc: Alloc<'_> {
        while self.next <= through && self.next < v.len() {
            let at = self.next;
            self.next += 1;
            while self.scopes.last().is_some_and(|&(_, end)| end <= at) {
                self.scopes.pop();
            }
            while self.functions.last().is_some_and(|&(end, _)| end <= at) {
                self.functions.pop();
            }
            while self.restore.last().is_some_and(|&(end, _, _)| end <= at) {
                let Some((_, name, previous)) = self.restore.pop() else { break };
                if let Some(old) = previous {
                    self.active.insert(name, old);
                } else {
                    self.active.remove(name);
                }
            }
            if v.punct(at, b'{') {
                if let Some(end) = v.closing(at) {
                    self.scopes.push((at, end));
                }
            }
            let Some(name) = v.path_ident(at) else { continue };
            if v.is_ident(at, "fn") {
                if let Some((_, close, body, end)) = find_fn_parts(v, at) {
                    self.scopes.push((body, end));
                    let store_result = v.pair(close + 1, b'-', b'>') && typed_store(v, close + 3, true);
                    self.functions.push((end, store_result));
                }
            }
            if at == 0 || name == "_" || v.punct(at - 1, b'.') {
                continue;
            }
            if !v.colons(at + 1) && !v.is_ident(at - 1, "let") {
                self.last_use.insert(name, at);
            }
            if let Some(&decl) = self.active.get(name) {
                // In `let x = x.ok()` the receiver still names the previous binding.
                if at == decl + 2 && v.punct(decl + 1, b'=') {
                    if let Some(&previous) = self.declarations.get(&decl) {
                        self.declarations.insert(at, previous);
                    }
                } else {
                    self.declarations.insert(at, decl);
                }
            }
            let typed = v.punct(at + 1, b':') && !v.colons(at + 1);
            let assigned = v.punct(at + 1, b'=') && !v.pair(at + 1, b'=', b'=')
                && !v.pair(at + 1, b'=', b'>');
            let scope_end = self.scopes.last().map_or(v.len(), |&(_, end)| end);
            let closure = if v.punct(at - 1, b'|') && (typed || v.punct(at + 1, b'|')) {
                closure_end(v, at - 1, scope_end)
            } else {
                None
            };
            if typed || assigned || closure.is_some() {
                let end = closure.map_or(scope_end, |last| last + 1);
                let previous = self.active.insert(name, at);
                self.restore.push((end, name, previous));
            }
        }
    }

    fn declaration(&self, v: &View<'_, '_>, at: usize) -> Option<usize> {
        if at >= self.next {
            return self.active.get(v.path_ident(at)?).copied();
        }
        self.declarations.get(&at).copied()
    }

    fn store_handle(&self, v: &View<'_, '_>, at: usize) -> bool {
        matches!(v.path_ident(at), Some("snap" | "snapshot" | "stored" | "codes" | "store" | "cas" | "keyed"))
            && !self.map_binding(v, at)
    }

    fn store_call(&self, v: &View<'_, '_>, name: usize) -> bool {
        if !v.punct(name + 1, b'(') {
            return false;
        }
        match v.path_ident(name) {
            // Manifests also have entry_of and telemetry recorders have snapshot_in.
            // Require evidence on the receiver, namespace or free function argument.
            Some("entry_of" | "snapshot_in") => {
                if name >= 2 && v.punct(name - 1, b'.') {
                    return self.store_handle(v, name - 2)
                        || v.path_ident(name) == Some("snapshot_in") && v.path_ident(name - 2) == Some("lent");
                }
                let arg = name + 2 + usize::from(v.punct(name + 2, b'&'));
                name >= 3 && v.colons(name - 2) && matches!(v.ident(name - 3), Some("store" | "cas" | "blaze_cas"))
                    || self.store_handle(v, arg) || v.path_ident(name) == Some("snapshot_in") && v.path_ident(arg) == Some("lent")
            }
            Some("ensure_persisted" | "snapshot_get" | "snapshot_record"
                | "open_lazy_snapshot_in" | "get_pointed_code" | "get_proved" | "get_tagged"
                | "get_pointed" | "get_radix_record" | "expansion_get" | "from_lent" | "from_lent_lazy") => true,
            Some("get" | "read" | "map" | "put" | "commit" | "compact" | "pointed" | "point"
                | "get_into" | "get_hinted" | "get_root") if name >= 2 && v.punct(name - 1, b'.') => {
                let mut recv = name - 2;
                if recv > 0 && v.punct(recv, b'?') {
                    recv -= 1;
                }
                self.store_handle(v, recv)
            }
            Some(_) | None => false,
        }
    }

    /// A variable named `store` may itself be an ordinary map. Check explicit
    /// parameter types and local constructors only at a candidate discard site.
    fn map_binding(&self, v: &View<'_, '_>, recv: usize) -> bool {
        if recv > 0 && v.punct(recv - 1, b'.') {
            return false;
        }
        let Some(at) = self.declaration(v, recv) else { return false };
        let mut ty = at + 2;
        if v.punct(ty, b'&') {
            ty += 1;
            ty += usize::from(v.kind(ty) == Some(K::Life));
        }
        ty += usize::from(v.is_ident(ty, "mut"));
        while let Some(segment) = v.path_ident(ty) {
            if is_map_or_set_type_name(segment) {
                return true;
            }
            if !v.colons(ty + 1) {
                break;
            }
            ty += 3;
        }
        false
    }

    /// Is the immediately preceding expression a call to one of the store APIs?
    fn after_call(&self, v: &View<'_, '_>, at: usize) -> bool {
        at > 0 && v.punct(at - 1, b')')
            && v.opening(at - 1).is_some_and(|open| open > 0 && self.store_call(v, open - 1))
    }

    fn store_receiver(&self, v: &View<'_, '_>, dot: usize) -> bool {
        self.after_call(v, dot)
            || dot > 0 && v.path_ident(dot - 1).is_some()
                && (dot < 2 || !v.punct(dot - 2, b'.'))
                && (dot < 3 || !v.colons(dot - 3))
                && self.store_binding(v, dot - 1, true)
    }

    fn assigned_store_call(&self, v: &View<'_, '_>, i: usize) -> bool {
        let Some((mut name, _)) = path_end(v, i + 2) else { return false };
        while v.path_ident(name).is_some() {
            let dot = name + 1 + usize::from(v.punct(name + 1, b'?'));
            if !v.punct(dot, b'.') {
                break;
            }
            name = dot + 1;
        }
        self.store_call(v, name) && v.closing(name + 1).is_some_and(|end| {
            v.punct(end + 1, b';') || v.punct(end + 1, b'}') || end + 1 == v.len()
        })
    }

    fn err_miss(&self, v: &View<'_, '_>, i: usize, brace: Option<usize>) -> bool {
        if !v.punct(i + 1, b'(') {
            return false;
        }
        let Some(close) = v.closing(i + 1) else { return false };
        v.pair(close + 1, b'=', b'>') && miss(v, close + 3)
            && ((i + 2..close).any(|at| error_type(v, at))
                || close == i + 3 && v.path_ident(i + 2).is_some()
                    && brace.is_some_and(|open| self.store_source(v, open)))
    }

    fn store_binding(&self, v: &View<'_, '_>, use_at: usize, result: bool) -> bool {
        let Some(at) = self.declaration(v, use_at) else { return false };
        if v.punct(at + 1, b':') {
            return typed_store(v, at + 2, result);
        }
        result && v.punct(at + 1, b'=') && self.assigned_store_call(v, at)
    }

    fn store_source(&self, v: &View<'_, '_>, end: usize) -> bool {
        if let Some(last) = end.checked_sub(1).and_then(|at| v.match_receiver_end(at)) {
            return self.store_receiver(v, last + 1);
        }
        if self.after_call(v, end) {
            return true;
        }
        if end < 2 {
            return false;
        }
        if v.path_ident(end - 1).is_some() {
            return (v.is_ident(end - 2, "match") || v.punct(end - 2, b'='))
                && self.store_binding(v, end - 1, true);
        }
        false
    }

    fn store_context(&self, v: &View<'_, '_>, ignored: usize) -> bool {
        let Some(name) = v.path_ident(ignored + 2) else { return false };
        if error_type(v, ignored + 2) {
            return true;
        }
        let Some(&(block, _)) = self.scopes.last() else { return false };
        if self.last_use.get(name).is_some_and(|&at| at > block && at < ignored - 3) {
            return false;
        }
        // Bind the ignored argument to this arm's Err pattern or if-let. Never
        // borrow the type from an earlier statement or a sibling match arm.
        if block >= 3 && v.pair(block - 2, b'=', b'>') {
            if let Some(open) = v.opening(block - 3).filter(|&open| {
                open > 0 && v.path_ident(open - 1) == Some("Err") && v.path_ident(open + 1) == Some(name)
            }) {
                return (open + 2..block - 3).any(|i| error_type(v, i))
                    || self.scopes.iter().rev().nth(1).is_some_and(|&(body, _)| {
                        self.store_source(v, body)
                            || self.functions.last().is_some_and(|&(_, result)| result)
                                && ignored_read(v, body)
                    });
            }
        } else if block > 0 && (v.punct(block - 1, b')') || v.ident(block - 1).is_some()) {
            let mut at = block;
            while at > 0 {
                at -= 1;
                if matches!(v.kind(at), Some(K::P(b'{' | b'}' | b';'))) {
                    break;
                }
                if let Some(open) = v.opening(at) {
                    if open >= 2 && v.is_ident(open - 2, "let") && v.path_ident(open - 1) == Some("Err")
                        && v.path_ident(open + 1) == Some(name) && v.punct(at + 1, b'=')
                    {
                        return (open + 2..at).any(|i| error_type(v, i)) || self.store_source(v, block);
                    }
                    at = open;
                }
            }
        }
        self.store_binding(v, ignored + 2, false)
    }

    pub(crate) fn check_word(
        &mut self, v: &View<'u, '_>, i: usize, brace: Option<usize>, sink: &mut Sink<'_, '_>,
    ) using alloc: Alloc<'_> {
        self.advance(v, i);
        match v.path_ident(i) {
            Some("ok") => {
                if let Some((start, last)) = super::discarded_error::unary_result_call(v, i) {
                    if self.store_receiver(v, start) {
                        sink.report(v.span(start, last), 0);
                    }
                }
            }
            Some("_") if v.punct(i + 1, b'=') && self.assigned_store_call(v, i) => sink.report(v.span(i, i), 0),
            Some("_") if i >= 5 && v.punct(i - 1, b'|') && v.punct(i + 1, b'|')
                && miss(v, i + 2) => {
                let mut open = i - 2 - usize::from(v.is_ident(i - 2, "move"));
                if v.punct(open, b',') && v.is_ident(open - 1, "_") {
                    open -= 2;
                }
                if open >= 2 && v.is_ident(open - 1, "unwrap_or_else")
                    && super::lossy_map_err::handler_start(v, open - 1)
                        .is_some_and(|(operator, pipe)| pipe == i - 1 && self.store_receiver(v, operator))
                {
                    sink.report(v.span(i, i), 1);
                }
            }
            Some("_") if i > 0 && v.punct(i - 1, b'|') && v.punct(i + 1, b':') => {
                let Some((ty, _)) = path_end(v, i + 2) else { return };
                if error_type(v, ty) && v.punct(ty + 1, b'|') && miss(v, ty + 2) {
                    sink.report(v.span(i, ty), 1);
                }
            }
            Some("Err") if self.err_miss(v, i, brace) => sink.report(v.span(i, i), 1),
            Some("ignored") if i >= 3 && v.is_ident(i - 3, "error") && v.colons(i - 2)
                && v.punct(i + 1, b'(') => {
                let Some(close) = v.closing(i + 1) else { return };
                if v.punct(close + 1, b';') && miss(v, close + 2)
                    && self.store_context(v, i)
                {
                    sink.report(v.span(i, i), 1);
                }
            }
            Some(_) | None => {}
        }
    }
}

/// Require the whole value, not a prefix such as `None.ok_or(error)` or a block
/// that also records the failure. A semicolon is a value boundary only for return.
fn miss(v: &View<'_, '_>, mut i: usize) -> bool {
    let start = i;
    while v.punct(i, b'{') {
        i += 1;
    }
    let returns = v.is_ident(i, "return");
    i += usize::from(returns);
    let name = path_end(v, i).map_or(i, |(name, _)| name);
    let mut end = match v.ident(name) {
        Some("None" | "false") => name + 1,
        Some("Ok") if v.punct(name + 1, b'(') && v.is_ident(name + 2, "None") && v.punct(name + 3, b')') => name + 4,
        Some("default") if name >= i + 3 && v.is_ident(name - 3, "Default")
            && v.punct(name + 1, b'(') && v.punct(name + 2, b')') => name + 3,
        Some("new" | "new_in") if name >= i + 3 && matches!(v.ident(name - 3),
            Some("Vec" | "Map" | "Set" | "HashMap" | "HashSet" | "BTreeMap" | "BTreeSet" | "VecDeque"))
            && v.punct(name + 1, b'(') => {
            let Some(close) = v.closing(name + 1) else { return false };
            close + 1
        }
        Some("vec") if v.punct(name + 1, b'!') && v.punct(name + 2, b'[') && v.punct(name + 3, b']') => name + 4,
        None if v.punct(name, b'[') && v.punct(name + 1, b']') => name + 2,
        None if v.punct(name, b'&') && v.punct(name + 1, b'[') && v.punct(name + 2, b']') => name + 3,
        Some(_) | None => return false,
    };
    if returns {
        return matches!(v.kind(end), Some(K::P(b',' | b'}' | b')' | b';')));
    }
    // A block may itself be the receiver of a conversion such as { None }.ok_or(e).
    for open in (start..i).rev() {
        if v.closing(open) != Some(end) {
            return false;
        }
        end += 1;
    }
    if v.punct(end, b'}') {
        return !v.punct(end + 1, b'.') && !v.pair(end + 1, b'|', b'>');
    }
    matches!(v.kind(end), Some(K::P(b',' | b')'))) || start < i && v.ident(end).is_some()
}

/// Only the declared type of the particular binding supplies evidence. In
/// particular, a different parameter or the function's return type cannot
/// establish the type of an arbitrary ignored error.
fn typed_store(v: &View<'_, '_>, start: usize, result: bool) -> bool {
    let Some((ty, end)) = path_end(v, start) else { return false };
    if !result {
        return error_type(v, ty);
    }
    if !v.is_ident(ty, "Result") || !v.punct(ty + 1, b'<') || end < ty + 5 {
        return false;
    }
    let last = end - 2 - usize::from(v.punct(end - 2, b','));
    error_type(v, last)
}

/// Only use this weaker hint for an explicit ignored error, never a wildcard.
fn ignored_read(v: &View<'_, '_>, end: usize) -> bool {
    let Some(before) = end.checked_sub(1) else { return false };
    let receiver = v.match_receiver_end(before);
    let last = receiver.unwrap_or(before);
    let Some(open) = v.opening(last) else { return false };
    open > 0 && last == open + 1 && v.is_ident(open - 1, "read")
        && (open >= 2 && v.is_ident(open - 2, "match")
            || receiver.is_some() && v.pipe_input_start(last) == Some(open - 1))
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILE, found, kinds, none};
    use crate::tests::fixture_text;
    use crate::{Rule, Scope, TestBits};

    const R: Rule = Rule::SilentStoreErrorDrop;

    #[test]
    fn store_api_names_only_count_at_discard_sites() {
        for api in [
            "ensure_persisted", "snapshot_get", "snapshot_record",
            "open_lazy_snapshot_in", "get_pointed_code", "get_proved", "get_tagged", "get_pointed",
            "get_radix_record", "expansion_get", "from_lent", "from_lent_lazy",
        ] {
            let bad = fixture_text(format_args!("fn f() {{ provider.{api}(k).ok() }}"));
            let good = fixture_text(format_args!("fn f() {{ let x = provider.{api}(k)?; Ok(x) }}"));
            assert_eq!(kinds(R, &bad), ["discard"], "{api}");
            none(R, &[&good]);
        }
        for method in [
            "get", "read", "map", "put", "commit", "compact", "pointed", "point", "get_into",
            "get_hinted", "get_root",
        ] {
            let bad = fixture_text(format_args!("fn f() {{ let _ = cas.{method}(k); }}"));
            let good = fixture_text(format_args!("fn f() {{ let _ = other.{method}(k); }}"));
            assert_eq!(kinds(R, &bad), ["discard"], "{method}");
            none(R, &[&good]);
        }
    }

    #[test]
    fn result_discard_requires_the_actual_store_call() {
        assert_eq!(found(R, "fn f() { entry_of(codes, k).ok().flatten() }", FILE), [("discard", ".ok()")]);
        assert_eq!(found(R, "fn f() { let _ = lent.snapshot_in(a); }", FILE), [("discard", "_")]);
        for src in [
            "fn f() { let _ = self.codes.ensure_persisted(); }",
            "fn f() { _ = crate::store::snapshot_get(s, k); }",
            "fn f() { _ = store.put(k, v) }",
            "fn f() { snap.get(k).ok() }",
            "fn f() { let _ = snap?.get(k); }",
            "fn f() { SharedSnapshot::from_lent_lazy(lent).ok() }",
            "fn f() { let _ = store.commit(); }",
            "fn f() { r#store.get(k).ok() }",
            "fn f() { store.r#get(k).r#ok() }",
            "fn f() { let _ = r#snap.get(k); }",
            "fn f() { let x = store.get(k); x.ok() }",
            "fn f() { let x = store.get(k); let x = x.ok(); }",
            "fn f() { let x = store.get(k); xs.map(|x| x); x.ok() }",
            "fn f() { r#lent.r#snapshot_in(a).ok() }",
            "fn f() { let r#x = r#store.get(k); x.ok() }",
            "fn f(x: Result<T, StoreError>) { x.ok() }",
            "fn f() { { let store = HashMap::new(); } store.get(k).ok() }",
            "fn f() { { let snap = Map::new(); } let _ = snap.read(k); }",
            "fn f() { self.keyed.get_hinted(k, h).ok() }",
        ] {
            assert_eq!(kinds(R, src), ["discard"], "{src}");
        }
        none(R, &[
            "fn f() { let _ = manifest.entry_of(target.symbol); manifest.entry_of(k).ok(); }",
            "fn f() { let _ = arch.entry_of(self); arch.entry_of(self).ok(); }",
            "fn f() { let _ = entry_of(manifest, k); entry_of(target.symbol).ok(); }",
            "fn f() { let _ = self.recorder.snapshot_in(a); rec.snapshot_in(a).ok(); }",
            "fn f() { let _ = store.get(k)?; }",
            "fn f() { let _ = self.codes.ensure_persisted().map_err(E::Store)?; }",
            "fn f() { let _ = wrap(store.get(k)); }",
            "fn f() { convert(snapshot.get(k)?).ok() }",
            "fn f() { env.get(k).ok(); json.get(k).ok(); map.get(k).ok(); }",
            "fn f() { let _ = HashMap::get(m, k); let _ = tree.get(k); }",
            "fn f(store: &HashMap<K, V>) { let _ = store.get(k); }",
            "fn f(r#store: &HashMap<K, V>) { let _ = store.get(k); }",
            "fn f() { let x = store.get(k)?; x.ok() }",
            "fn f() { let x = store.get(k); self.x.ok(); other::x.ok() }",
            "fn f() { let x = store.get(k); let x = read(); x.ok() }",
            "fn f() { let snap = std::collections::BTreeMap::new(); snap.get(k).ok(); }",
            "fn f() { store.get(k).map_err(|err| E::Read(err)) }",
        ]);
    }

    #[test]
    fn postfix_store_results_keep_their_receiver() {
        for src in [
            "fn f() { store.get(k).match { Err(_) => None, Ok(x) => x } }",
            "fn f() { let r = store.get(k); r |> match { Err(_) => None, Ok(x) => x } }",
            "fn f() -> Result<Option<T>, StoreError> { read().match { Err(e) => { error::ignored(e, why); Ok(None) } } }",
            "fn f() { store.get(k) |> Result::unwrap_or_else(|_| None) }",
            "fn f() { store.get(k) |> Result::unwrap_or_else(_, move |_| None) }",
        ] {
            assert_eq!(kinds(R, src), ["miss"], "{src}");
        }
        assert_eq!(kinds(R, "fn f() { store.get(k) |> Result::ok }"), ["discard"]);
        none(R, &[
            "fn f() { map.get(k).match { Err(_) => None, Ok(x) => x } }",
            "fn f() { let r = store.get(k); self.r.match { Err(_) => None, Ok(x) => x } }",
            "fn f() { store.get(k) |> match { Err(e) => Err(e), Ok(x) => Ok(x) } }",
            "fn f() { store.get(k).match { Err(e) => { None } |> ok_or(e), Ok(x) => Ok(x) } }",
            "fn f() { store.get(k) |> other::ok }",
        ]);
    }

    #[test]
    fn only_misses_and_only_store_errors() {
        assert_eq!(found(R, "match store.get(k) { Err(_) => None }", FILE), [("miss", "Err")]);
        assert_eq!(found(R, "read().unwrap_or_else(|_: cas::StoreRefusal| false)", FILE),
            [("miss", "_: cas::StoreRefusal")]);
        assert_eq!(found(R, "fn f(e: SnapshotError) { bstd::error::ignored(e, why); Default::default() }", FILE),
            [("miss", "ignored")]);
        for src in [
            "fn f() { match store.read(k) { Err(_) => None, Ok(x) => x } }",
            "fn f() { match store.read(k) { Err(_e) => None, Ok(x) => x } }",
            "fn f() { match store.read(k) { r#Err(_) => None, Ok(x) => x } }",
            "fn f() { match store.read(k) { r#Err(r#type) => { error::ignored(r#type, why); None }, Ok(x) => x } }",
            "fn f() { match store.read(k) { Err(e) => return None, Ok(x) => x } }",
            "fn f() { store.get(k).unwrap_or_else(move |_| None) }",
            "fn f() { let x = store.get(k); x.unwrap_or_else(|_| None) }",
            "fn f() { let r = store.read(k); match r { Err(_) => None, Ok(x) => x } }",
            "fn f(r: Result<T, StoreError>) { match r { Err(_) => false, Ok(_) => true } }",
            "fn f() { open().unwrap_or_else(|e: StoreError| { bstd::error::ignored(e, why); None }) }",
            "fn f() { match snap.get(k) { Ok(x) => x, Err(_) => { return Default::default(); } } }",
            "fn f() { match open() { Err(SnapshotError::Bad { .. }) => Ok(None), _ => ok() } }",
            "fn f() { match open() { Err(_: StoreError) => false, _ => true } }",
            "fn f() { open().unwrap_or_else(|_: cas::StoreRefusal| Vec::new()) }",
            "fn f() { open().unwrap_or_else(|_: SnapshotError| { None }) }",
            "fn f(e: StoreError) { error::ignored(e, why); return None; }",
            "fn f(r: Result<T, StoreError>) { match r { Err(e) => { error::ignored(e, why); None } } }",
            "fn f() -> Result<Option<T>, StoreError> { match read() { Err(e) => { error::ignored(e, why); Ok(None) } } }",
            "fn f() { let r = snap.get(k); match r { Err(e) => { error::ignored(e, why); None } } }",
            "fn f() { match snap?.get(k) { Err(e) => { bstd::error::ignored(e, why); false } } }",
            "fn f() { match snapshot.get(k) { Err(error) => { error::ignored(error, why); None } } }",
            "fn f() { match read() { Err(e @ StoreError::Bad) => { error::ignored(e, why); vec![] } } }",
            "fn f() { if let Err(e) = stored.snapshot_record(k) { error::ignored(e, why); return Ok(None); } }",
        ] {
            assert_eq!(kinds(R, src), ["miss"], "{src}");
        }
        none(R, &[
            "fn f(e: Other, x: StoreError) { error::ignored(e, why); None }",
            "fn f() { unrelated.get(k).unwrap_or_else(|_| None) }",
            "fn f() { store.get(k).unwrap_or_else(|_| None.ok_or(e)) }",
            "fn f() { open().unwrap_or_else(|e: StoreError| { record(&e); bstd::error::ignored(e, why); None }) }",
            "fn f(e: StoreError) { open().unwrap_or_else(|e| { bstd::error::ignored(e, why); None }) }",
            "fn f() -> Result<T, StoreError> { match read(buf) { Err(_) => None, _ => x } }",
            "fn f() -> Result<T, StoreError> { match read() { Err(_) => None, _ => x } }",
            "fn f(e: StoreError) { { bstd::error::ignored(e, why); None }.ok_or(E) }",
            "fn f() { match snap.get(k) { Ok(x) => match x { Err(_) => None }, _ => x } }",
            "fn f(e: Other) { let r = store.get(k); error::ignored(e, why); false }",
            "fn f() { let r = store.get(k); match other { Err(e) => { error::ignored(e, why); None } } }",
            "fn f() { match snap.get(k) { Err(e) => { error::ignored(other, why); None } } }",
            "fn f() { match snap.get(k) { Err(_) => { None }.ok_or(E) } }",
            "fn f() { match store.get(k) { Err(e) => Err(E(e)), Ok(x) => x } }",
            "fn f() { match store.get(k) { Err(_) => None.ok_or(E), Ok(x) => x } }",
            "fn f() { match read(store.get(k)?) { Err(_) => None, Ok(x) => x } }",
            "fn f() { match read() { Err(e) => { error::ignored(e, why); false } } }",
            "fn f() { match snapshot.get(k) { Ok(x) => { if let Err(e) = decode(x) { error::ignored(e, why); return None; } }, _ => {} } }",
            "fn f() { let x = store.get(k)?; error::ignored(other, why); None }",
            "fn f() { match snap.get(k) { Err(e) => { record(e); None } } }",
            "fn f() { match snap.get(k) { Err(e) => { record(&e); error::ignored(e, why); None } } }",
            "fn f(e: SnapshotError) { error::ignored(e, why); return Err(other); }",
            "fn f() { open().map_err(|_: StoreError| E::Other) }",
            "fn a(e: StoreError) {} fn b(e: Other) { error::ignored(e, why); None }",
        ]);
    }

    #[test]
    fn test_scopes_are_exempt() {
        none(R, &[
            "#[test] fn t() { let _ = store.get(k); }",
            "#[cfg(test)] mod tests { fn t() { snap.get(k).ok(); } }",
        ]);
        assert!(found(R, "fn t() { store.get(k).ok(); }", Scope::file(TestBits::ANY, false, false)).is_empty());
    }
}
