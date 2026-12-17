//! A wildcard binding discards the result of a known fallible call.

use super::{Kind, Module, View, discarded_error, path_end};
use crate::{Rule, Template, TestBits, engine::K};

pub(crate) const RULE: Module = Module {
    rule: Rule::IgnoredFallibleResult,
    template: Template::IgnoredFallibleResult,
    name: "ignored-fallible-result",
    lint: "ignored_fallible_result",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "ignored-fallible-result",
        message: "This binding discards a fallible call. Propagate the error with `?` or handle the result explicitly.",
    }],
};

/// The stream dispatches only on `let`. Jump argument groups so a nested
/// call says nothing about the enclosing operation's return value.
pub(super) fn check_at(v: &View<'_, '_>, i: usize) -> bool {
    if !v.is_ident(i + 1, "_") || !discarded_error::assigns(v, i + 2)
        || i > 0 && matches!(v.ident(i - 1), Some("if" | "while"))
        || i >= 2 && v.pair(i - 2, b'&', b'&')
    {
        return false;
    }
    let from = i + 3;
    discarded_error::statement_end(v, from).is_some_and(|end| fallible(v, from, end))
}

pub(super) fn fallible(v: &View<'_, '_>, mut at: usize, mut end: usize) -> bool {
    // Peel from the outside so `(tx.send(v)).await` retains the result,
    // but `wrap(tx.send(v)).await` never looks inside the argument list.
    while at < end {
        if v.punct(at, b'(') && v.closing(at) == Some(end - 1) {
            at += 1;
            end -= 1;
        } else if end - at >= 2 && v.punct(end - 2, b'.') && v.is_ident(end - 1, "await") {
            end -= 2;
        } else if v.punct(end - 1, b')') {
            let Some(open) = v.opening(end - 1) else { return false };
            if open < at + 2 || !v.punct(open - 2, b'.') || !preserves_result(v.path_ident(open - 1)) {
                break;
            }
            end = open - 2;
        } else {
            break;
        }
    }
    let start = at;
    let mut result = false;
    // Each turn consumes a path, a postfix operator or a whole token group.
    while at < end {
        match v.kind(at) {
            Some(K::P(b'(' | b'[' | b'{')) => {
                let Some(close) = v.closing(at) else { return false };
                result = false;
                at = close + 1;
            }
            Some(K::P(b'?')) => {
                result = false;
                at += 1;
            }
            Some(K::P(b'.')) if v.is_ident(at + 1, "await") => at += 2,
            Some(K::P(b'.')) if matches!(v.kind(at + 1), Some(K::Int | K::Float)) => {
                result = false;
                at += 2;
            }
            Some(K::Int | K::Float | K::Lit) if at == start => at += 1,
            Some(K::Ident | K::Raw | K::P(b'.' | b':')) => {
                let method = v.punct(at, b'.');
                if !method && (at != start || matches!(v.ident(at), Some("return" | "break" | "yield"))) {
                    return false;
                }
                let Some((name, open)) = path_end(v, at + usize::from(method)) else { return false };
                // In an expression, generic arguments require `::<`. The
                // shared path walker also accepts type paths such as T<U>.
                if v.punct(name + 1, b'<') {
                    return false;
                }
                let Some(word) = v.path_ident(name) else { return false };
                at = open;
                if !v.punct(open, b'(') {
                    result = false;
                    continue;
                }
                let Some(close) = v.closing(open) else { return false };
                let fs_call = name >= 3 && v.colons(name - 2) && v.is_ident(name - 3, "fs");
                result = word.starts_with("try_") || (method || fs_call) && (
                    matches!(word, "flush" | "rename" | "insert" | "push" | "reserve")
                    || word.starts_with("write") || word.starts_with("sync")
                    || word.starts_with("remove") || word.starts_with("send")
                    || matches!(word, "ok" | "err") && close == open + 1
                    || result && preserves_result(Some(word))
                );
                at = close + 1;
            }
            Some(K::P(_) | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other) | None => return false,
        }
    }
    at == end && result
}

fn preserves_result(name: Option<&str>) -> bool {
    matches!(name, Some("map" | "map_err" | "and_then" | "or_else"))
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILE, kinds, none};
    use crate::{Findings, Rule, RuleSet, Unit, lint};

    const R: Rule = Rule::IgnoredFallibleResult;

    #[test]
    fn direct_and_chained_calls() {
        for text in [
            "fn f() { let _ = crate::try_read::<Vec<u8>>(p); }",
            "fn f() { let _ = (file() . write_all (bytes)); }",
            "fn f() { let _ = x.flush(); }",
            "fn f() { let _ = x.sync_data(); }",
            "fn f() { let _ = x.rename(a, b); }",
            "fn f() { let _ = x.remove_file(a); }",
            "fn f() { let _ = std::fs::remove_file(a); }",
            "async fn f() { let _ = tx.send(v).await.map_err(E::from); }",
            "async fn f() { let _ = ((tx.send(v)).await).map_err(E::from); }",
            "fn f() { let _ = \"abc\".try_into(); }",
            "fn f() { let _ = pair.0.send(v); }",
            "fn f() { let _ = x.insert(k, v); }",
            "fn f() { let _ = x.push(v); }",
            "fn f() { let _ = x.reserve(n); }",
            "fn f() { let _ = get()?.next().ok(); }",
            "fn f() { let _ = r /* a */ . err ( ); }",
        ] {
            assert_eq!(kinds(R, text), ["ignored-fallible-result"], "{text}");
        }
    }

    #[test]
    fn specific_rule_owns_the_discard_when_both_run() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut out = Findings::new_in(alloc);
        let rules = RuleSet::only(&[R, Rule::DiscardedError]);
        let text = "fn f() { let _ = file.flush(); let _ = work().ok(); }";
        assert!(lint(&rules, &Unit { text, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert_eq!(out.list.len(), 2);
        assert!(out.list.iter().all(|finding| finding.template.rule() == R));
    }

    #[test]
    fn only_a_discarded_outer_call() {
        none(R, &[
            "fn f() { let _ = item; let _ = size(); let _ = ok(); }",
            "fn f() { let _ = log(tx.send(x)); let _ = x.flush().is_ok(); }",
            "fn f() { let _ = || tx.send(x); let _ = (tx.send(x),); }",
            "async fn f() { let _ = wrap(tx.send(v)).await; }",
            "fn f() { let _ = (x.flush()?).map_err(E::from); }",
            "fn f() { let _ = a == tx.send(x); let _ = a < tx.send(x); }",
            "fn f() { let _ = a < b && c > (tx).send(x); }",
            "fn f() { if let _ = read() {} tx.send(v); }",
            "fn f() { while let _ = read() { break; } tx.send(v); }",
            "fn f() { let _ = return tx.send(x); }",
            "fn f() { let _ = x.flush()?; let r = x.flush(); let _r = x.flush(); }",
            "fn f() { let _ = write!(out, text); let _ = try_send!(x); }",
            "#[test] fn f() { let _ = x.flush(); }",
            "#[cfg(test)] mod tests { fn f() { let _ = x.flush(); } }",
            "#[allow(blaze::ignored_fallible_result)] fn f() { let _ = x.flush(); }",
        ]);
    }
}
