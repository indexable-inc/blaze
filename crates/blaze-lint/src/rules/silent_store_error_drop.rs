//! Report direct store result discards and error paths that manufacture a cache miss.
//! Work from the discard back to its call, using the engine's delimiter table. A store
//! call nested inside some other operation is no evidence about that operation's result.

use super::{Kind, Module, Sink, View, find_fn_parts, func_scan::find_enclosing_block_close, path_end};
use crate::engine::K;
use crate::loop_tokens::is_map_or_set_type_name;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::SilentStoreErrorDrop,
    template: Template::SilentStoreErrorDrop,
    name: "silent-store-error-drop",
    lint: "silent_store_error_drop",
    version: 1,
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

fn store_handle(v: &View<'_, '_>, at: usize) -> bool {
    matches!(v.ident(at), Some("snap" | "snapshot" | "stored" | "codes" | "store" | "cas" | "keyed"))
        && !map_binding(v, at)
}

fn store_call(v: &View<'_, '_>, name: usize) -> bool {
    if !v.punct(name + 1, b'(') {
        return false;
    }
    match v.ident(name) {
        // Manifests also have entry_of and telemetry recorders have snapshot_in.
        // Require evidence on the receiver, namespace or free function argument.
        Some("entry_of" | "snapshot_in") => {
            if name >= 2 && v.punct(name - 1, b'.') {
                return store_handle(v, name - 2)
                    || v.is_ident(name, "snapshot_in") && v.is_ident(name - 2, "lent");
            }
            let arg = name + 2 + usize::from(v.punct(name + 2, b'&'));
            name >= 3 && v.colons(name - 2) && matches!(v.ident(name - 3), Some("store" | "cas" | "blaze_cas"))
                || store_handle(v, arg) || v.is_ident(name, "snapshot_in") && v.is_ident(arg, "lent")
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
            store_handle(v, recv)
        }
        _ => false,
    }
}

/// A variable named `store` may itself be an ordinary map. Check explicit
/// parameter types and local constructors only at a candidate discard site.
fn map_binding(v: &View<'_, '_>, recv: usize) -> bool {
    if recv > 0 && v.punct(recv - 1, b'.') {
        return false;
    }
    let name = v.str_at(recv);
    for at in (0..recv).rev() {
        if v.is_ident(at, "fn") {
            break;
        }
        if v.is_ident(at, name) && (v.punct(at + 1, b':') || v.punct(at + 1, b'=')) {
            let mut ty = at + 2;
            if v.punct(ty, b'&') {
                ty += 1;
                ty += usize::from(v.kind(ty) == Some(K::Life));
            }
            ty += usize::from(v.is_ident(ty, "mut"));
            while let Some(segment) = v.ident(ty) {
                if is_map_or_set_type_name(segment) {
                    return true;
                }
                if !v.colons(ty + 1) {
                    break;
                }
                ty += 3;
            }
            return false;
        }
    }
    false
}

/// Is the immediately preceding expression a call to one of the store APIs?
fn after_call(v: &View<'_, '_>, at: usize) -> bool {
    at > 0 && v.punct(at - 1, b')')
        && v.opening(at - 1).is_some_and(|open| open > 0 && store_call(v, open - 1))
}

fn assigned_store_call(v: &View<'_, '_>, i: usize) -> bool {
    let Some((mut name, _)) = path_end(v, i + 2) else { return false };
    while v.ident(name).is_some() {
        let dot = name + 1 + usize::from(v.punct(name + 1, b'?'));
        if !v.punct(dot, b'.') {
            break;
        }
        name = dot + 1;
    }
    store_call(v, name) && v.closing(name + 1).is_some_and(|end| {
        v.punct(end + 1, b';') || v.punct(end + 1, b'}') || end + 1 == v.len()
    })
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
        _ => return false,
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
        return !v.punct(end + 1, b'.');
    }
    matches!(v.kind(end), Some(K::P(b',' | b')'))) || start < i && v.ident(end).is_some()
}

fn store_match(v: &View<'_, '_>, arm: usize) -> bool {
    find_enclosing_block_close(v, arm).and_then(|close| v.opening(close))
        .is_some_and(|open| store_source(v, open))
}

fn err_miss(v: &View<'_, '_>, i: usize) -> bool {
    if !v.punct(i + 1, b'(') {
        return false;
    }
    let Some(close) = v.closing(i + 1) else { return false };
    v.pair(close + 1, b'=', b'>') && miss(v, close + 3)
        && ((i + 2..close).any(|at| error_type(v, at))
            || close == i + 3 && v.is_ident(i + 2, "_") && store_match(v, i))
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

fn store_binding(v: &View<'_, '_>, mut at: usize, name: &str, result: bool) -> bool {
    // Bounded: skip completed sibling scopes and stop at the owning function.
    while at > 0 {
        at -= 1;
        if let Some(open) = v.opening(at) {
            at = open;
            continue;
        }
        if v.is_ident(at, "fn") && v.path_ident(at + 1).is_some() {
            return find_fn_parts(v, at).is_some_and(|(params, close, _, _)| {
                (params + 1..close).any(|p| v.is_ident(p, name) && v.punct(p + 1, b':')
                    && typed_store(v, p + 2, result))
            });
        }
        if !v.is_ident(at, name) {
            continue;
        }
        if at > 0 && v.punct(at - 1, b'|') && v.punct(at + 1, b'|') {
            return false;
        }
        if v.punct(at + 1, b':') && !v.colons(at + 1) {
            return typed_store(v, at + 2, result);
        }
        if v.punct(at + 1, b'=') && !v.pair(at + 1, b'=', b'=') && !v.pair(at + 1, b'=', b'>') {
            return result && assigned_store_call(v, at);
        }
    }
    false
}

fn store_source(v: &View<'_, '_>, end: usize) -> bool {
    if after_call(v, end) {
        return true;
    }
    if end < 2 {
        return false;
    }
    if let Some(name) = v.ident(end - 1) {
        return (v.is_ident(end - 2, "match") || v.punct(end - 2, b'='))
            && store_binding(v, end - 1, name, true);
    }
    false
}

/// Only use this weaker hint for an explicit ignored error, never a wildcard.
fn ignored_read(v: &View<'_, '_>, end: usize) -> bool {
    if end == 0 {
        return false;
    }
    let Some(open) = v.opening(end - 1) else { return false };
    if open < 2 || end != open + 2 || !v.is_ident(open - 1, "read") || !v.is_ident(open - 2, "match") {
        return false;
    }
    (0..open).rev().find(|&at| v.is_ident(at, "fn") && v.path_ident(at + 1).is_some())
        .and_then(|at| find_fn_parts(v, at))
        .is_some_and(|(_, close, body, tail)| body < end && end < tail
            && v.pair(close + 1, b'-', b'>') && typed_store(v, close + 3, true))
}

fn store_context(v: &View<'_, '_>, ignored: usize) -> bool {
    let Some(name) = v.ident(ignored + 2) else { return false };
    if error_type(v, ignored + 2) {
        return true;
    }
    let Some(block) = find_enclosing_block_close(v, ignored).and_then(|end| v.opening(end)) else {
        return false;
    };
    // Bind the ignored argument to this arm's Err pattern or if-let. Never
    // borrow the type from an earlier statement or a sibling match arm.
    if block >= 3 && v.pair(block - 2, b'=', b'>') {
        if let Some(open) = v.opening(block - 3)
            && open > 0 && v.is_ident(open - 1, "Err") && v.is_ident(open + 1, name)
        {
            return (open + 2..block - 3).any(|i| error_type(v, i))
                || find_enclosing_block_close(v, open).and_then(|end| v.opening(end))
                    .is_some_and(|body| store_source(v, body) || ignored_read(v, body));
        }
    } else if block > 0 && (v.punct(block - 1, b')') || v.ident(block - 1).is_some()) {
        let mut at = block;
        while at > 0 {
            at -= 1;
            if matches!(v.kind(at), Some(K::P(b'{' | b'}' | b';'))) {
                break;
            }
            if let Some(open) = v.opening(at) {
                if open >= 2 && v.is_ident(open - 2, "let") && v.is_ident(open - 1, "Err")
                    && v.is_ident(open + 1, name) && v.punct(at + 1, b'=')
                {
                    return (open + 2..at).any(|i| error_type(v, i)) || store_source(v, block);
                }
                at = open;
            }
        }
    }
    store_binding(v, ignored, name, false)
}

fn already_used(v: &View<'_, '_>, ignored: usize) -> bool {
    let Some(name) = v.ident(ignored + 2) else { return false };
    let Some(open) = find_enclosing_block_close(v, ignored).and_then(|end| v.opening(end)) else { return false };
    (open + 1..ignored - 3).any(|at| v.is_ident(at, name) && !v.is_ident(at - 1, "let"))
}

pub(crate) fn check_word(v: &View<'_, '_>, i: usize, sink: &mut Sink<'_, '_>) {
    match v.ident(i) {
        Some("ok") if i > 0 && v.punct(i - 1, b'.') && v.punct(i + 1, b'(')
            && v.punct(i + 2, b')') && after_call(v, i - 1) => sink.report(v.span(i - 1, i + 2), 0),
        Some("_") if v.punct(i + 1, b'=') && assigned_store_call(v, i) => sink.report(v.span(i, i), 0),
        Some("_") if i > 0 && v.punct(i - 1, b'|') && v.punct(i + 1, b':') => {
            let Some((ty, _)) = path_end(v, i + 2) else { return };
            if error_type(v, ty) && v.punct(ty + 1, b'|') && miss(v, ty + 2) {
                sink.report(v.span(i, ty), 1);
            }
        }
        Some("Err") if err_miss(v, i) => sink.report(v.span(i, i), 1),
        Some("ignored") if i >= 3 && v.is_ident(i - 3, "error") && v.colons(i - 2)
            && v.punct(i + 1, b'(') => {
            if let Some(close) = v.closing(i + 1)
                && v.punct(close + 1, b';') && miss(v, close + 2)
                && !already_used(v, i)
                && store_context(v, i)
            {
                sink.report(v.span(i, i), 1);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use super::super::tests::{FILE, found, kinds, none};
    use crate::{Rule, Scope, TestBits};

    const R: Rule = Rule::SilentStoreErrorDrop;

    #[test]
    fn store_api_names_only_count_at_discard_sites() {
        for api in [
            "ensure_persisted", "snapshot_get", "snapshot_record",
            "open_lazy_snapshot_in", "get_pointed_code", "get_proved", "get_tagged", "get_pointed",
            "get_radix_record", "expansion_get", "from_lent", "from_lent_lazy",
        ] {
            let bad = format!("fn f() {{ provider.{api}(k).ok() }}");
            let good = format!("fn f() {{ let x = provider.{api}(k)?; Ok(x) }}");
            assert_eq!(kinds(R, &bad), ["discard"], "{api}");
            none(R, &[&good]);
        }
        for method in [
            "get", "read", "map", "put", "commit", "compact", "pointed", "point", "get_into",
            "get_hinted", "get_root",
        ] {
            let bad = format!("fn f() {{ let _ = cas.{method}(k); }}");
            let good = format!("fn f() {{ let _ = other.{method}(k); }}");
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
            "fn f() { let snap = std::collections::BTreeMap::new(); snap.get(k).ok(); }",
            "fn f() { store.get(k).map_err(|err| E::Read(err)) }",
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
