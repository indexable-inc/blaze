//! Lossless byte offsets over a trivia-free token stream. Paired delimiters let
//! the item walker jump over expressions and token trees without expanding macros.
#![blaze::sans_io]

use crate::{features, proc::fnv1a_64, types::{Fields, Function, Names, Parsed}};
pub(crate) mod findings;
pub(crate) mod modules;

#[derive(Clone, Copy)]
struct Token<'a> {
    text: &'a str,
    start: usize,
    end: usize,
    line: usize,
    // Self for ordinary tokens and unmatched delimiters.
    mate: usize,
}

fn ident_start(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

fn ident(text: &str) -> bool {
    text.strip_prefix("r#")
        .unwrap_or(text)
        .chars()
        .next()
        .is_some_and(ident_start)
        && !text.contains(['"', '\''])
}

fn keyword(text: &str) -> bool {
    matches!(
        text,
        "as" | "async"
            | "await"
            | "break"
            | "const"
            | "continue"
            | "crate"
            | "dyn"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "fn"
            | "for"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "move"
            | "mut"
            | "pub"
            | "ref"
            | "return"
            | "self"
            | "Self"
            | "static"
            | "struct"
            | "super"
            | "trait"
            | "true"
            | "type"
            | "unsafe"
            | "use"
            | "where"
            | "while"
            | "yield"
            | "gen"
            | "try"
            | "union"
            | "using"
            | "with"
            | "region"
            | "machine"
            | "defer"
            | "_"
    )
}

fn word_end(s: &str) -> usize {
    s.char_indices()
        .find(|&(_, c)| !(c == '_' || c.is_alphanumeric() || ('\u{300}'..='\u{36f}').contains(&c)))
        .map_or(s.len(), |(i, _)| i)
}

fn literal_end(s: &str) -> Option<usize> {
    let b = s.as_bytes();
    let prefix = usize::from(s.starts_with(['b', 'c']));
    if b.get(prefix) == Some(&b'r') {
        let hashes = b
            .get(prefix + 1..)?
            .iter()
            .take_while(|&&x| x == b'#')
            .count();
        let open = prefix + hashes + 1;
        if b.get(open) == Some(&b'"') {
            let suffix = b.get(prefix + 1..open)?;
            for (i, _) in s.get(open + 1..)?.match_indices('"') {
                let after = open + 2 + i;
                if b.get(after..)?.starts_with(suffix) {
                    return Some(after + hashes);
                }
            }
            return Some(s.len());
        }
    }
    let quote = *b.get(prefix)?;
    if quote == b'\'' && prefix == 0 {
        // A lifetime (including a loop label) ends at the identifier.
        let raw = s.starts_with("'r#") && s[3..].chars().next().is_some_and(ident_start);
        let start = if raw { 3 } else { 1 };
        let len = start - 1 + word_end(&s[start..]);
        if len > 0 && b.get(1 + len) != Some(&b'\'') {
            return Some(1 + len);
        }
    } else if quote != b'"' && !(quote == b'\'' && s.starts_with('b')) {
        return None;
    }
    let mut i = prefix + 1;
    while i < b.len() {
        if b[i] == quote {
            return Some(i + 1);
        }
        i += if b[i] == b'\\' { 2 } else { 1 };
    }
    Some(s.len())
}

fn number_end(s: &str) -> usize {
    let b = s.as_bytes();
    if s.starts_with("0x") || s.starts_with("0b") || s.starts_with("0o") {
        return word_end(s);
    }
    let digits = |start: usize| {
        b[start..]
            .iter()
            .take_while(|&&c| c == b'_' || c.is_ascii_digit())
            .count()
    };
    let mut i = digits(0);
    if b.get(i) == Some(&b'.')
        && !s[i + 1..].starts_with('.')
        && !s[i + 1..].chars().next().is_some_and(ident_start)
    {
        i += 1;
        i += digits(i);
    }
    if matches!(b.get(i), Some(b'e' | b'E')) {
        i += 1;
        i += usize::from(matches!(b.get(i), Some(b'+' | b'-')));
        i += digits(i);
    }
    i + word_end(&s[i..])
}

fn lex(source: &str) -> Vec<Token<'_>> {
    let mut tokens: Vec<Token<'_>> = Vec::new();
    let mut stack: Vec<(usize, &str)> = Vec::new();
    let mut at = 0;
    let mut line = 1;
    while let Some(s) = source.get(at..) {
        let Some(c) = s.chars().next() else { break };
        let trivia = c.is_whitespace() || s.starts_with("//") || s.starts_with("/*");
        let len = if c.is_whitespace() {
            c.len_utf8()
        } else if s.starts_with("//") {
            s.find('\n').unwrap_or(s.len())
        } else if s.starts_with("/*") {
            let mut depth = 1usize;
            let mut i = 2;
            let b = s.as_bytes();
            while depth > 0 && i < b.len() {
                if b[i..].starts_with(b"/*") {
                    depth += 1;
                    i += 2;
                } else if b[i..].starts_with(b"*/") {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            i
        } else if let Some(len) = literal_end(s) {
            len
        } else if s.starts_with("r#") && s[2..].chars().next().is_some_and(ident_start) {
            2 + word_end(&s[2..])
        } else if ident_start(c) {
            word_end(s)
        } else if c.is_ascii_digit() && tokens.last().is_some_and(|t| t.text == ".") {
            // Tuple projections such as self.0.1 are not floating literals.
            s.bytes().take_while(u8::is_ascii_digit).count()
        } else if c.is_ascii_digit() {
            number_end(s)
        } else {
            [
                "..=", "<<=", ">>=", "->", "=>", "::", "+=", "-=", "*=", "/=", "%=", "&=", "|=",
                "^=", "==", "!=", "<=", ">=", "&&", "||", "..",
            ]
            .into_iter()
            .find(|op| s.starts_with(*op))
            .map_or(c.len_utf8(), str::len)
        };
        let Some(text) = s.get(..len) else { break };
        if !trivia {
            let index = tokens.len();
            let mut mate = index;
            if matches!(text, "(" | "[" | "{") {
                stack.push((index, text));
            } else if let Some(&(open, left)) = stack.last()
                && matches!((left, text), ("(", ")") | ("[", "]") | ("{", "}"))
            {
                stack.pop();
                tokens[open].mate = index;
                mate = open;
            }
            tokens.push(Token {
                text,
                start: at,
                end: at + len,
                line,
                mate,
            });
        }
        line += text.bytes().filter(|&x| x == b'\n').count();
        at += len;
    }
    tokens
}

fn at<'a>(tokens: &[Token<'a>], index: usize) -> &'a str {
    tokens.get(index).map_or("", |t| t.text)
}

// In a type, a single operator token may close multiple generic argument
// lists and still leave an assignment. Preserve the token for expression users.
fn generic_closers(text: &str) -> usize {
    match text {
        ">" | ">=" => 1,
        ">>" | ">>=" => 2,
        _operator => 0,
    }
}

// Search at the current level, skipping type arguments and delimited groups.
// Only enter this routine at a type/item boundary, never in comparisons.
fn seek(tokens: &[Token<'_>], mut i: usize, end: usize, stops: &[&str]) -> usize {
    let end = end.min(tokens.len());
    let mut angle = 0usize;
    while i < end {
        let t = tokens[i];
        if angle == 0 && stops.contains(&t.text) {
            break;
        }
        if t.text == "<" {
            angle += 1;
        } else if angle > 0 {
            let closers = generic_closers(t.text);
            if closers >= angle && t.text.ends_with('=') && stops.contains(&"=") {
                break;
            }
            angle = angle.saturating_sub(closers);
        }
        i = i.max(t.mate) + 1;
    }
    i.min(end)
}

fn parts(tokens: &[Token<'_>], open: usize, mut visit: impl FnMut(usize, &[Token<'_>])) {
    let end = tokens[open].mate;
    let mut i = open + 1;
    while i < end {
        let j = seek(tokens, i, end, &[","]);
        if j > i {
            visit(i, &tokens[i..j]);
        }
        i = j + 1;
    }
}

fn resource(parts: &[Token<'_>], hints: &[&str]) -> bool {
    parts.iter().any(|t| {
        let word = t.text.to_ascii_lowercase();
        hints.iter().any(|hint| word.contains(hint))
    })
}

fn classify(parts: &[Token<'_>], name: &str, locks: &mut Names, allocs: &mut Names) {
    if resource(parts, &["lock", "guard", "mutex", "semaphore"]) {
        locks.insert(name.to_owned());
    }
    if resource(parts, &["alloc", "bump", "arena", "frame"]) {
        allocs.insert(name.to_owned());
    }
}

fn binding<'a>(part: &[Token<'a>]) -> Option<&'a str> {
    let end = part
        .iter()
        .position(|t| t.text == ":")
        .unwrap_or(part.len());
    part[..end]
        .iter()
        .rev()
        .find(|t| ident(t.text))
        .map(|t| t.text)
}

fn record_fields(tokens: &[Token<'_>], open: usize, fields: &mut Fields) {
    parts(tokens, open, |offset, part| {
        let mut start = offset;
        let mut context = Context::default();
        attrs(tokens, &mut start, &mut context);
        if context.test || start >= offset + part.len() {
            return;
        }
        let part = &tokens[start..offset + part.len()];
        if let Some(field) = binding(part) {
            if part.last().is_some_and(|t| t.text == "bool") {
                fields.bools.insert(field.to_owned());
            }
            classify(part, field, &mut fields.locks, &mut fields.allocs);
        }
    });
}

#[derive(Clone, Default)]
struct Context {
    module: String,
    target: Option<String>,
    trait_name: Option<String>,
    test: bool,
}

struct Item {
    context: Context,
    start: usize,
    keyword: usize,
    params: usize,
    body: usize,
}

fn type_name(tokens: &[Token<'_>], start: usize, end: usize) -> Option<String> {
    // In impl<'a, T> path::Trait<T> for path::Type<'a> ignore the generic
    // declaration and type arguments, retaining the last path component.
    let mut depth = 0usize;
    let mut name = None;
    for t in tokens.get(start..end)? {
        if t.text == "<" {
            depth += 1;
        } else if t.text == ">" {
            depth = depth.saturating_sub(1);
        } else if depth == 0 && ident(t.text) && !matches!(t.text, "mut" | "const" | "dyn") {
            name = Some(t.text.to_owned());
        }
    }
    name
}

// Evaluate cfg with test=false. Unknown target/feature predicates may be
// true or false. Only exclude an item when the expression is certainly false.
fn cfg_value(tokens: &[Token<'_>], start: usize, end: usize, depth: usize) -> Option<bool> {
    if depth >= 64 || start >= end {
        return None;
    }
    let op = tokens.get(start)?.text;
    if start + 1 == end {
        return (op == "test").then_some(false);
    }
    if !matches!(op, "any" | "all" | "not")
        || at(tokens, start + 1) != "("
        || tokens.get(start + 1)?.mate != end - 1
    {
        return None;
    }
    let mut result = Some(op == "all");
    let mut i = start + 2;
    while i < end - 1 {
        let next = seek(tokens, i, end - 1, &[","]);
        let value = cfg_value(tokens, i, next, depth + 1);
        if op == "not" {
            return value.map(|v| !v);
        }
        if value == Some(op == "any") {
            return value;
        }
        if value.is_none() {
            result = None;
        }
        i = next + 1;
    }
    result
}

fn test_attr(tokens: &[Token<'_>], start: usize, end: usize) -> bool {
    if at(tokens, start) == "cfg" && at(tokens, start + 1) == "(" {
        let close = tokens[start + 1].mate;
        if close > start + 1 && close < end {
            let stop = close - usize::from(at(tokens, close - 1) == ",");
            return cfg_value(tokens, start + 2, stop, 0) == Some(false);
        }
    }
    let mut i = start;
    while i + 1 < end && at(tokens, i + 1) == "::" {
        i += 2;
    }
    i < end && at(tokens, i) == "test"
}

fn attrs(tokens: &[Token<'_>], i: &mut usize, context: &mut Context) {
    while at(tokens, *i) == "#" && at(tokens, *i + 1) == "[" {
        let end = tokens[*i + 1].mate;
        if end <= *i + 1 {
            break;
        }
        context.test |= test_attr(tokens, *i + 2, end);
        *i = end + 1;
    }
}

fn byte_string(s: &str) -> bool {
    s.starts_with("b\"") || s.starts_with("br\"") || s.starts_with("br#") && s.contains('"')
}

fn item_head(tokens: &[Token<'_>], mut i: usize) -> usize {
    if at(tokens, i) == "pub" {
        i += 1;
        if at(tokens, i) == "(" {
            i = tokens[i].mate + 1;
        }
    }
    while matches!(at(tokens, i), "unsafe" | "async" | "extern" | "default")
        || (at(tokens, i) == "const"
            && matches!(at(tokens, i + 1), "fn" | "unsafe" | "extern"))
    {
        if at(tokens, i) == "extern" && at(tokens, i + 1).starts_with('"') {
            i += 1;
        }
        i += 1;
    }
    i
}

fn items(tokens: &[Token<'_>], parsed: &mut Parsed, root: Context) -> Vec<Item> {
    let mut pending = vec![(0, tokens.len(), root)];
    let mut found = Vec::new();
    while let Some((mut i, end, mut parent)) = pending.pop() {
        while i < end {
            if at(tokens, i) == "#" && at(tokens, i + 1) == "!" && at(tokens, i + 2) == "[" {
                let close = tokens[i + 2].mate;
                if close > i + 2 {
                    parent.test |= test_attr(tokens, i + 3, close);
                    i = close + 1;
                    continue;
                }
            }
            // Avoid cloning enclosing module and impl names at each expression token.
            if !matches!(
                tokens[i].text,
                "#" | "pub"
                    | "async"
                    | "unsafe"
                    | "extern"
                    | "const"
                    | "default"
                    | "impl"
                    | "trait"
                    | "struct"
                    | "enum"
                    | "fn"
                    | "mod"
                    | "{"
            ) {
                i = tokens[i].mate.max(i) + 1;
                continue;
            }
            let start = i;
            let mut context = parent.clone();
            attrs(tokens, &mut i, &mut context);
            i = item_head(tokens, i);
            if i >= end {
                break;
            }
            let kind = at(tokens, i);
            let name = at(tokens, i + 1);
            if kind == "const" {
                let stop = seek(tokens, i + 1, end, &[";", "="]);
                if matches!(at(tokens, stop), "=" | ">=" | ">>=") && !context.test {
                    let value = stop + 1 + usize::from(at(tokens, stop + 1) == "*");
                    if byte_string(at(tokens, value)) {
                        parsed
                            .magics
                            .insert(name.to_owned(), at(tokens, value).to_owned());
                    }
                }
                i = stop + 1;
                continue;
            }
            if !matches!(kind, "impl" | "trait" | "struct" | "enum" | "mod" | "fn")
                || (kind != "impl" && !ident(name))
            {
                if kind == "{"
                    && tokens[i].mate > i
                    && (i == 0 || at(tokens, i - 1) != "!")
                    && (i < 3 || at(tokens, i - 3) != "macro_rules")
                {
                    pending.push((i + 1, tokens[i].mate, context));
                }
                i = i.max(tokens[i].mate) + 1;
                continue;
            }
            let params = if kind == "fn" {
                seek(tokens, i + 2, end, &["(", "{", ";"])
            } else {
                i
            };
            let body = seek(tokens, params, end, &["{", ";"]);
            if !context.test {
                if kind == "struct" {
                    parsed.structs.entry(name.to_owned()).or_default();
                } else if kind == "trait" {
                    parsed.traits.insert(name.to_owned());
                }
            }
            // Required trait methods and extern declarations have signatures
            // but no body. Use the semicolon as their empty body sentinel.
            if kind == "fn" && body < end && at(tokens, body) == ";" && at(tokens, params) == "(" {
                found.push(Item {
                    context,
                    start,
                    keyword: i,
                    params,
                    body,
                });
                i = body + 1;
                continue;
            }
            if body == end || at(tokens, body) != "{" || tokens[body].mate <= body {
                i = body + 1;
                continue;
            }
            let close = tokens[body].mate;
            if kind == "struct" && !context.test {
                let fields = parsed.structs.entry(name.to_owned()).or_default();
                record_fields(tokens, body, fields);
            } else if kind == "enum" && !context.test {
                let variants = parsed.enums.entry(name.to_owned()).or_default();
                parts(tokens, body, |offset, part| {
                    let mut start = offset;
                    let mut variant = Context::default();
                    attrs(tokens, &mut start, &mut variant);
                    let j = start - offset;
                    if !variant.test && ident(at(part, j)) {
                        variants.insert(at(part, j).to_owned());
                        if at(part, j + 1) == "{" {
                            let fields = parsed.structs.entry(name.to_owned()).or_default();
                            record_fields(tokens, offset + j + 1, fields);
                        }
                    }
                });
            } else if matches!(kind, "impl" | "trait" | "mod" | "fn") {
                if kind == "impl" {
                    let stop = seek(tokens, i + 1, body, &["where"]);
                    let split = seek(tokens, i + 1, stop, &["for"]);
                    context.trait_name = if split < stop {
                        type_name(tokens, i + 1, split)
                    } else {
                        None
                    };
                    context.target =
                        type_name(tokens, if split < stop { split + 1 } else { i + 1 }, stop);
                } else if kind == "trait" {
                    context.trait_name = Some(name.to_owned());
                    context.target = None;
                } else if kind == "mod" {
                    context.module.push_str("::");
                    context.module.push_str(name);
                    context.test |= matches!(name, "tests" | "test");
                } else {
                    found.push(Item {
                        context: context.clone(),
                        start,
                        keyword: i,
                        params,
                        body,
                    });
                    context.target = None;
                    context.trait_name = None;
                }
                pending.push((body + 1, close, context));
            }
            i = close + 1;
        }
    }
    found.sort_unstable_by_key(|item| item.start);
    found
}

fn node_kind<'a>(t: &'a str, prev: &str, next: &str) -> &'a str {
    if keyword(t) {
        t
    } else if ident(t) {
        if next == "!" {
            "Macro"
        } else if next == "(" {
            "Call"
        } else if prev == "." {
            "Field"
        } else if next == "::" {
            "Path"
        } else {
            "Name"
        }
    } else if t.starts_with('\'') && !t.ends_with('\'') {
        "Lifetime"
    } else if t.ends_with('\'') {
        "Char"
    } else if t.contains('"') {
        "String"
    } else if t.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        "Number"
    } else if t == "(" && ident(prev) && !keyword(prev) {
        "Arguments"
    } else if t == "[" && (ident(prev) || matches!(prev, "]" | ")")) {
        "Index"
    } else {
        t
    }
}

fn mix(left: u64, right: u64) -> u64 {
    (left ^ right).wrapping_mul(0x100000001b3)
}

// Reduce a completed child into its parent once. Exact hashes abstract
// identifiers, family hashes additionally abstract operators and literals.
fn structure(tokens: &[Token<'_>], body: usize, f: &mut Function) {
    let mut stack: Vec<(usize, u64, u64)> = Vec::new();
    let mut kinds = Vec::new();
    let mut words = features::stems(&f.name);
    for i in body..=tokens[body].mate {
        let token = tokens[i];
        let t = token.text;
        let prev = at(tokens, i.wrapping_sub(1));
        let next = at(tokens, i + 1);
        if ident(t) && !keyword(t) {
            words.extend(features::stems(t));
        }
        let kind = node_kind(t, prev, next);
        let key = fnv1a_64(kind.as_bytes());
        kinds.push(key);
        if token.mate > i {
            stack.push((i, key, key));
            continue;
        }
        let (exact, family) = if token.mate < i {
            let Some((open, a, b)) = stack.pop() else {
                continue;
            };
            let pair = (mix(a, key), mix(b, key));
            if i - open >= 6 {
                f.subtrees.push(pair);
            }
            pair
        } else if matches!(kind, "String" | "Number" | "Char" | "true" | "false") {
            (fnv1a_64(t.as_bytes()), fnv1a_64(b"Literal"))
        } else if matches!(
            kind,
            "==" | "!=" | "<" | ">" | "<=" | ">=" | "+" | "-" | "*" | "/" | "&&" | "||"
        ) {
            (key, fnv1a_64(b"Operator"))
        } else {
            (key, key)
        };
        if let Some((_, a, b)) = stack.last_mut() {
            *a = mix(*a, exact);
            *b = mix(*b, family);
        }
    }
    let grams: Vec<_> = kinds
        .windows(3)
        .map(|w| mix(mix(w[0], w[1]), w[2]))
        .collect();
    f.sketch = features::sketch(&grams, &words);
}

fn starts_with_upper(label: &str) -> bool {
    label
        .strip_prefix("r#")
        .unwrap_or(label)
        .chars()
        .next()
        .is_some_and(char::is_uppercase)
}

fn references(tokens: &[Token<'_>], body: usize, f: &mut Function, parsed: &Parsed) {
    let end = tokens[body].mate;
    // A reset later in the body cannot protect an earlier error exit.
    // Move each pending write at most once, even with many try operators.
    let mut pending = Names::new();
    let mut assignments = Vec::<(usize, &str)>::new();
    for i in body + 1..end {
        let name = at(tokens, i);
        while let Some(&(due, field)) = assignments.last()
            && due <= i
        {
            assignments.pop();
            pending.insert(field.to_owned());
        }
        if name == "?" || (name == "return" && !matches!(at(tokens, i + 1), "Ok" | "Some")) {
            f.unreset_exits.extend(std::mem::take(&mut pending));
        }
        if name == "=>" {
            // Scan backwards at arm level, jumping over destructuring groups.
            let mut start = i;
            while start > body + 1 {
                let prev = tokens[start - 1];
                if matches!(prev.text, "{" | "," | ";" | "=>") {
                    break;
                }
                // A previous arm's block `{ ... }` without a trailing comma ends
                // with `}`. Only jump over `{ ... }` when it is a struct/variant
                // pattern (`Path { .. }`), never a previous arm body.
                if prev.text == "}" {
                    let before_open = at(tokens, prev.mate.wrapping_sub(1));
                    let is_struct_pat = prev.mate > 0
                        && (before_open == ">"
                            || before_open == "Self"
                            || (ident(before_open)
                                && !keyword(before_open)
                                && starts_with_upper(before_open)));
                    if !is_struct_pat {
                        break;
                    }
                }
                start = prev.mate.min(start - 1);
            }
            let mut k = start;
            let mut depth = 0usize;
            while k < i {
                let text = tokens[k].text;
                if matches!(text, "(" | "[" | "{") {
                    depth += 1;
                    k += 1;
                    continue;
                }
                if matches!(text, ")" | "]" | "}") {
                    depth = depth.saturating_sub(1);
                    k += 1;
                    continue;
                }
                // Stop before a match guard (`pat if cond =>`).
                if depth == 0 && text == "if" {
                    break;
                }
                if ident(text) && k + 1 < i && tokens[k + 1].text == "::" {
                    let mut segs = vec![text];
                    let mut cur = k + 1;
                    while cur < i && tokens[cur].text == "::" {
                        if cur + 1 < i && tokens[cur + 1].text == "<" {
                            cur = seek(tokens, cur + 1, i, &["::", "(", "{", ",", "|", "if"]);
                            continue;
                        }
                        if cur + 1 < i && ident(tokens[cur + 1].text) {
                            segs.push(tokens[cur + 1].text);
                            cur += 2;
                        } else {
                            break;
                        }
                    }
                    if segs.len() >= 2 {
                        let raw = segs[segs.len() - 2];
                        let resolved = if raw == "Self" {
                            f.impl_target
                                .as_deref()
                                .filter(|t| !parsed.structs.contains_key(*t))
                        } else if matches!(raw, "crate" | "self" | "super") {
                            None
                        } else {
                            Some(raw)
                        };
                        if let Some(label) = resolved
                            && !matches!(
                                label,
                                "crate"
                                    | "self"
                                    | "Self"
                                    | "super"
                                    | "Option"
                                    | "Result"
                                    | "Ordering"
                                    | "ControlFlow"
                                    | "Poll"
                                    | "Cow"
                                    | "Bound"
                                    | "Entry"
                            )
                            && starts_with_upper(label)
                        {
                            f.matches.insert(label.to_owned());
                        }
                    }
                    k = cur;
                    continue;
                }
                k += 1;
            }
        }
        let field = i >= 2 && at(tokens, i - 2) == "self" && at(tokens, i - 1) == ".";
        let tuple_field = field && name.bytes().all(|c| c.is_ascii_digit());
        if !tuple_field && (!ident(name) || (keyword(name) && !field)) {
            continue;
        }
        let mut after = i + 1;
        if at(tokens, after) == "::" && at(tokens, after + 1) == "<" {
            after = seek(tokens, after + 1, end, &["(", ";", ",", "."]);
        }
        if at(tokens, after) == "(" {
            f.calls.insert(name.to_owned());
            continue;
        }
        if !field {
            continue;
        }
        let mut place = i - 2;
        let mut direct = true;
        let mut mutation = false;
        while after < end {
            if at(tokens, after) == ")" && tokens[after].mate + 1 == place {
                let before = at(tokens, place.wrapping_sub(2));
                if (ident(before) && !keyword(before)) || matches!(before, ")" | "]" | "!") {
                    break;
                }
                place -= 1;
                after += 1;
            } else if at(tokens, after) == "[" && tokens[after].mate > after {
                direct = false;
                after = tokens[after].mate + 1;
            } else if at(tokens, after) == "." {
                direct = false;
                let method = at(tokens, after + 1);
                let mut args = after + 2;
                if at(tokens, args) == "::" && at(tokens, args + 1) == "<" {
                    args = seek(tokens, args + 1, end, &["(", ";", ",", "."]);
                }
                if at(tokens, args) == "(" {
                    mutation = matches!(
                        method,
                        "push"
                            | "push_str"
                            | "push_front"
                            | "push_back"
                            | "pop_front"
                            | "pop_back"
                            | "swap_remove"
                            | "extend_from_slice"
                            | "copy_from_slice"
                            | "fill"
                            | "resize"
                            | "iter_mut"
                            | "as_mut_slice"
                            | "borrow_mut"
                            | "write_all"
                            | "store"
                            | "insert"
                            | "remove"
                            | "clear"
                            | "swap"
                            | "take"
                            | "replace"
                            | "set"
                            | "reset"
                            | "truncate"
                            | "extend"
                            | "drain"
                            | "pop"
                            | "write"
                            | "append"
                            | "commit"
                            | "abort"
                            | "retain"
                            | "sort"
                            | "get_mut"
                            | "as_mut"
                    );
                    break;
                }
                after += 2;
            } else {
                break;
            }
        }
        let borrowed = place >= 2
            && matches!(at(tokens, place - 2), "&" | "&&")
            && at(tokens, place - 1) == "mut";
        let op = at(tokens, after);
        let rhs = at(tokens, after + 1);
        if direct && op == "=" && matches!(rhs, "true" | "false") {
            f.bool_assignments.insert(name.to_owned());
        }
        let reset = (direct && op == "=" && matches!(rhs, "false" | "None" | "0"))
            || (mutation && matches!(rhs, "take" | "clear" | "reset" | "abort"));
        if reset {
            f.resets.insert(name.to_owned());
            pending.remove(name);
        }
        if op != "=" || !direct {
            f.reads.insert(name.to_owned());
        }
        if borrowed
            || mutation
            || matches!(
                op,
                "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "^=" | "&=" | "|=" | ">>=" | "<<="
            )
        {
            f.writes.insert(name.to_owned());
            if !reset && !mutation && !borrowed {
                // A try operator on the RHS can exit before this write happens.
                // Skip balanced groups so nested statements don't commit it.
                let mut due = after + 1;
                while due < end && !matches!(at(tokens, due), ";" | "," | ")" | "]" | "}") {
                    due = due.max(tokens[due].mate) + 1;
                }
                assignments.push((due, name));
            } else if !reset {
                pending.insert(name.to_owned());
            }
        }
    }
}

// The outer item walker can tag a test function, but a cfg-gated statement
// inside a production function must also disappear from its motifs and edges.
// Keep the original source span and rebuild delimiter indices only on a hit.
fn production_body<'a>(tokens: &[Token<'a>], body: usize) -> Option<Vec<Token<'a>>> {
    let end = tokens.get(body)?.mate;
    let mut ranges = Vec::new();
    let mut i = body + 1;
    while i < end {
        if tokens[i].text != "#" || at(tokens, i + 1) != "[" {
            i += 1;
            continue;
        }
        let start = i;
        let mut context = Context::default();
        attrs(tokens, &mut i, &mut context);
        if i == start {
            i += 1;
        } else if context.test {
            while i < end {
                let t = tokens[i];
                if t.mate < i {
                    break;
                }
                i = t.mate + 1;
                if matches!(t.text, ";" | "," | "{") {
                    break;
                }
            }
            ranges.push(start..i);
        }
    }
    if ranges.is_empty() {
        return None;
    }
    let mut kept = Vec::with_capacity(end.checked_sub(body)? + 1);
    let mut start = body;
    for range in ranges {
        kept.extend_from_slice(tokens.get(start..range.start)?);
        start = range.end;
    }
    kept.extend_from_slice(tokens.get(start..=end)?);
    let mut stack: Vec<usize> = Vec::new();
    for j in 0..kept.len() {
        kept[j].mate = j;
        if matches!(kept[j].text, "(" | "[" | "{") {
            stack.push(j);
        } else if matches!(kept[j].text, ")" | "]" | "}")
            && let Some(open) = stack.pop()
        {
            kept[j].mate = open;
            kept[open].mate = j;
        }
    }
    Some(kept)
}

fn function(source: &str, tokens: &[Token<'_>], item: Item, parsed: &Parsed) -> Option<Function> {
    let Item {
        context,
        start,
        keyword: head,
        params,
        body,
    } = item;
    let first = tokens.get(start)?;
    let last = tokens.get(tokens.get(body)?.mate)?;
    // Attribute arguments such as #[unsafe(no_mangle)] are not qualifiers.
    let mut qualifiers = start;
    while qualifiers + 1 < head && at(tokens, qualifiers) == "#" {
        qualifiers = tokens.get(qualifiers + 1)?.mate + 1;
    }
    let prefix = tokens.get(qualifiers..head)?;
    let filtered = production_body(tokens, body);
    let (active, open) = filtered.as_deref().map_or((tokens, body), |v| (v, 0));
    let end = active.get(open)?.mate;
    let mut f = Function {
        name: at(tokens, head + 1).to_owned(),
        module: context.module,
        impl_target: context.target,
        trait_name: context.trait_name,
        start: first.start,
        end: last.end,
        line_start: first.line,
        line_end: last.line,
        public: prefix.iter().any(|t| t.text == "pub"),
        is_unsafe: prefix.iter().any(|t| t.text == "unsafe"),
        is_async: prefix.iter().any(|t| t.text == "async"),
        test: context.test,
        code: source.get(first.start..last.end)?.to_owned(),
        params: Names::new(),
        allocs: Names::new(),
        locks: Names::new(),
        reads: Names::new(),
        writes: Names::new(),
        resets: Names::new(),
        unreset_exits: Names::new(),
        bool_assignments: Names::new(),
        matches: Names::new(),
        calls: Names::new(),
        identifiers: tokens
            .get(head + 2..body)?
            .iter()
            .chain(active.get(open..end)?)
            .filter(|t| ident(t.text) || byte_string(t.text))
            .map(|t| t.text.to_owned())
            .collect(),
        subtrees: Vec::new(),
        counts: [0; features::MOTIF_DIM],
        sketch: [0.0; features::SKETCH_DIM],
    };
    if at(tokens, params) == "(" {
        parts(tokens, params, |_, part| {
            if let Some(name) = binding(part) {
                f.params.insert(name.to_owned());
                classify(part, name, &mut f.locks, &mut f.allocs);
            }
        });
    }
    references(active, open, &mut f, parsed);
    structure(active, open, &mut f);
    let signature: Vec<_> = tokens.get(start..body)?.iter().map(|t| t.text).collect();
    let inner: Vec<_> = active
        .get((open + 1).min(end)..end)?
        .iter()
        .map(|t| t.text)
        .collect();
    let fields = f
        .impl_target
        .as_ref()
        .and_then(|target| parsed.structs.get(target));
    f.counts = features::analyze(&signature, &inner, &f, fields);
    Some(f)
}

pub fn parse(krate: &str, path: &str, source: &str) -> Parsed {
    parse_tokens(krate, path, source, lex(source))
}

pub(crate) fn scan_file(
    path: &str,
    source: &str,
) -> Result<(Vec<findings::SourceFinding>, modules::Modules), String> {
    let tokens = lex(source);
    Ok((findings::scan(path, source, &tokens)?, modules::declarations(path, &tokens)))
}

pub(crate) fn parse_for_audit(
    krate: &str,
    path: &str,
    source: &str,
) -> Result<(Parsed, Vec<findings::SourceFinding>, modules::Modules), String> {
    let tokens = lex(source);
    let rows = findings::scan(path, source, &tokens)?;
    let modules = modules::declarations(path, &tokens);
    Ok((parse_tokens(krate, path, source, tokens), rows, modules))
}

fn parse_tokens(krate: &str, path: &str, source: &str, tokens: Vec<Token<'_>>) -> Parsed {
    let mut parsed = Parsed {
        krate: krate.to_owned(),
        path: path.to_owned(),
        ..Parsed::default()
    };
    let name = path
        .rsplit('/')
        .next()
        .unwrap_or(path)
        .split('.')
        .next()
        .unwrap_or("");
    let mut module: Vec<_> = path
        .rsplit_once("src/")
        .map_or("", |(_, tail)| tail)
        .split('/')
        .filter(|p| !p.is_empty() && !p.contains('.'))
        .collect();
    if !matches!(name, "lib" | "mod" | "main" | "") {
        module.push(name);
    }
    let root = Context {
        module: if module.is_empty() {
            "crate".to_owned()
        } else {
            format!("crate::{}", module.join("::"))
        },
        test: path.split('/').any(|p| matches!(p, "tests" | "test"))
            || name.ends_with("_test")
            || name.ends_with("_tests")
            || matches!(name, "test" | "tests")
            || name.starts_with("test_"),
        ..Context::default()
    };
    for item in items(&tokens, &mut parsed, root) {
        if let Some(f) = function(source, &tokens, item, &parsed) {
            parsed.functions.push(f);
        }
    }
    parsed
}

#[cfg(test)]
mod tests {
    use super::{Names, features, node_kind, parse};

    #[test]
    fn error_exits_observe_only_completed_assignments() {
        let parsed = parse(
            "k",
            "src/lib.rs",
            r#"
            impl A {
                fn run(&mut self) -> Result<(), E> {
                    self.first = true;
                    self.second = load(inner()?)?;
                    if done() { return Ok(()); }
                    self.second = false;
                    save()?;
                    Ok(())
                }
            }
        "#,
        );
        let exits = &parsed.functions[0].unreset_exits;
        assert!(exits.contains("first"));
        assert!(!exits.contains("second"));
    }

    #[test]
    fn cfg_and_literal_boundaries() {
        let parsed = parse(
            "k",
            "src/lib.rs",
            r###"
            #[cfg(all(unix, test))] fn hidden() {}
            #[cfg(any(unix, test))] fn visible<'r#gen>(x: &'r#gen str) {
                /* a /* } */ fn ghost() {} */
                let _ = (br##"}"# fn ghost() {"##, b'\'', '"', r#"/*"#);
                // fn ghost() {}
            }
            #[cfg(not(test))] fn after() {}
        "###,
        );
        let names: Vec<_> = parsed
            .functions
            .iter()
            .filter(|f| !f.test)
            .map(|f| f.name.as_str())
            .collect();
        assert_eq!(names, ["visible", "after"]);
        assert_eq!(node_kind("'\"'", "", ""), "Char");
    }

    #[test]
    fn enum_match_labels_extract_enum_segment_and_skip_path_keywords() {
        let parsed = parse(
            "k",
            "src/lib.rs",
            r#"
            struct HelperStruct { x: u32 }
            enum Mode { Idle, Ready }
            impl Mode {
                fn check(&self, other: u32) {
                    match self {
                        Self::Idle => {
                            let _v = Vec::new();
                        }
                        crate::Mode::Ready if crate::guard::Other::Flag == other => {}
                    }
                    match other {
                        super::Phase::Open { a: _ } | self::Kind::A => {}
                        crate::sub::DeepEnum::Variant(Custom::<i32>::Some(_)) => {}
                        Option::Some(_) | Result::Ok(_) | crate::MAGIC | u32::MAX => {}
                    }
                }
            }
            impl HelperStruct {
                fn const_arm(&self, v: u32) {
                    match v {
                        Self::LIMIT => {}
                        _ => {}
                    }
                }
            }
            fn free_self(v: u32) {
                match v {
                    Self::Unknown => {}
                    _ => {}
                }
            }
        "#,
        );
        let check = parsed.functions.iter().find(|f| f.name == "check");
        let expected: Names = ["Mode", "Phase", "Kind", "DeepEnum", "Custom"]
            .into_iter()
            .map(str::to_owned)
            .collect();
        assert_eq!(check.map(|f| &f.matches), Some(&expected));
        let const_arm = parsed
            .functions
            .iter()
            .find(|f| f.name == "const_arm");
        assert!(const_arm.is_some_and(|f| f.matches.is_empty()));
        let free_self = parsed
            .functions
            .iter()
            .find(|f| f.name == "free_self");
        assert!(free_self.is_some_and(|f| f.matches.is_empty()));
    }

    #[test]
    fn field_effects() {
        let parsed = parse(
            "k",
            "src/lib.rs",
            r#"
            struct A { flag: bool, values: Vec<bool>, #[cfg(test)] hidden: bool }
            impl A {
                fn run(&mut self) {
                    (self.flag) = true;
                    self.values[0] = false;
                    self.text.push_str("x");
                    edit(&mut (self.other));
                    #[cfg(test)] { self.flag = false; fake()?; }
                    let _ = self.read == false;
                    save()?;
                }
            }
        "#,
        );
        let f = &parsed.functions[0];
        assert_eq!(parsed.structs["A"].bools.len(), 1);
        assert_eq!(f.counts[features::FLAG_TRY], 1);
        assert!(f.resets.is_empty());
        assert!(!f.calls.contains("fake"));
        assert!(f.writes.contains("text") && f.writes.contains("values"));
        assert!(f.writes.contains("other") && !f.writes.contains("read"));
    }
}
