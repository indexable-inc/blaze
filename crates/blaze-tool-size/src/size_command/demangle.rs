//! Bounded Rust path demangling for symbol reports.

use blaze_own::Alloc;
use blaze_own::cap::String;

use blaze_tool_rt::guarded::{Guarded, format_into, guard};

const MAX_MANGLED_BYTES: usize = 4096;
const MAX_PATH_DEPTH: usize = 64;

pub(super) fn demangle<'a>(name: &str, alloc: Alloc<'a>) -> Guarded<'a, String> {
    with alloc = alloc {
        let mut out = guard(String::new(), alloc);
        decode(name, &mut out.0);
        out
    }
}

fn decode(name: &str, out: &mut String) using alloc: Alloc<'_> {
    if name.len() <= MAX_MANGLED_BYTES {
        let spelling = if name.starts_with("__ZN") || name.starts_with("__R") {
            name.strip_prefix('_').unwrap_or(name)
        } else {
            name
        };
        let spelling = spelling.split_once(".llvm.").filter(|(_, suffix)| {
            !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_hexdigit() || byte == b'@')
        }).map_or(spelling, |(symbol, _)| symbol);
        let decoded = if let Some(path) = spelling.strip_prefix("_ZN").and_then(|s| s.strip_suffix('E')) {
            legacy(path, out)
        } else if let Some(path) = spelling.strip_prefix("_R") {
            v0(path, out)
        } else {
            None
        };
        if decoded.is_some() {
            return;
        }
    }
    out.truncate(0);
    out.push_str(name);
}

fn decimal(input: &mut &str) -> Option<usize> {
    let digits = input.bytes().take_while(u8::is_ascii_digit).count();
    if digits > 1 && input.starts_with('0') {
        return None;
    }
    if digits == 0 {
        return None;
    }
    take(input, digits)?.bytes().try_fold(0usize, |value, digit| {
        value.checked_mul(10)?.checked_add(usize::from(digit - b'0'))
    })
}

fn take<'s>(input: &mut &'s str, bytes: usize) -> Option<&'s str> {
    let source = *input;
    let left = source.get(..bytes)?;
    *input = source.get(bytes..)?;
    Some(left)
}

fn legacy(mut input: &str, out: &mut String) -> Option<()> using alloc: Alloc<'_> {
    let mut rust = false;
    while !input.is_empty() {
        let len = decimal(&mut input)?;
        let part = take(&mut input, len)?;
        if part.is_empty() {
            return None;
        }
        if input.is_empty()
            && part.strip_prefix('h').is_some_and(|hash| hash.len() == 16 && hash.bytes().all(|b| b.is_ascii_hexdigit()))
        {
            rust = true;
            break;
        }
        if !out.is_empty() {
            out.push_str("::");
        }
        rust |= legacy_part(part, out)?;
    }
    // Rust and Itanium C++ share the length-prefixed path syntax. A Rust
    // escape or the rustc hash distinguishes ordinary Rust legacy names.
    (rust && !out.is_empty()).then_some(())
}

fn legacy_part(part: &str, out: &mut String) -> Option<bool> using alloc: Alloc<'_> {
    let mut rest = part.strip_prefix('_').filter(|rest| rest.starts_with('$')).unwrap_or(part);
    let mut escaped = false;
    while let Some(first) = rest.chars().next() {
        if let Some(tail) = rest.strip_prefix("..") {
            out.push_str("::");
            rest = tail;
            escaped = true;
        } else if let Some(escape) = rest.strip_prefix('$') {
            let (code, tail) = escape.split_once('$')?;
            let value = match code {
                "LT" => '<',
                "GT" => '>',
                "C" => ',',
                "SP" => '@',
                "BP" => '*',
                "RF" => '&',
                "LP" => '(',
                "RP" => ')',
                _ => {
                    let hex = code.strip_prefix('u')?;
                    if hex.is_empty() || hex.len() > 6 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                        return None;
                    }
                    let Ok(value) = u32::from_str_radix(hex, 16) else { return None };
                    let c = char::from_u32(value)?;
                    if c.is_control() {
                        return None;
                    }
                    c
                }
            };
            out.push(value);
            rest = tail;
            escaped = true;
        } else {
            if !(first.is_ascii_alphanumeric() || matches!(first, '_' | '.')) {
                return None;
            }
            out.push(first);
            rest = rest.get(first.len_utf8()..)?;
        }
    }
    Some(escaped)
}

fn v0(full: &str, out: &mut String) -> Option<()> using alloc: Alloc<'_> {
    let mut input = full;
    v0_path(full, &mut input, out, MAX_PATH_DEPTH)?;
    if !input.is_empty() {
        // The optional instantiating crate follows the path without a
        // separator. Validate it without including it in the displayed name.
        let end = out.len();
        v0_path(full, &mut input, out, MAX_PATH_DEPTH)?;
        out.truncate(end);
    }
    input.is_empty().then_some(())
}

fn v0_path(full: &str, input: &mut &str, out: &mut String, depth: usize) -> Option<()> using alloc: Alloc<'_> {
    if depth == 0 {
        return None;
    }
    let start = full.len().checked_sub(input.len())?;
    match take(input, 1)? {
        "C" => {
            disambiguator(input)?;
            let (name, unicode) = identifier(input)?;
            if name.is_empty() {
                return None;
            }
            push_identifier(out, name, unicode)
        }
        "N" => {
            let namespace = take(input, 1)?.bytes().next()?;
            if !namespace.is_ascii_alphabetic() {
                return None;
            }
            v0_path(full, input, out, depth - 1)?;
            let index = disambiguator(input)?;
            let (name, unicode) = identifier(input)?;
            out.push_str("::");
            if namespace.is_ascii_lowercase() {
                if name.is_empty() {
                    return None;
                }
                return push_identifier(out, name, unicode);
            }
            out.push('{');
            match namespace {
                b'C' => out.push_str("closure"),
                b'S' => out.push_str("shim"),
                _ => out.push(char::from(namespace)),
            }
            if !name.is_empty() {
                out.push(':');
                push_identifier(out, name, unicode)?;
            }
            format_into(out, format_args!("#{index}}}"));
            Some(())
        }
        "B" => {
            let Ok(offset) = usize::try_from(base62(input)?) else { return None };
            // Keep absolute offsets but make the referring B unreachable,
            // even through a nested path that points back to an ancestor.
            let prefix = full.get(..start)?;
            let mut reference = prefix.get(offset..)?;
            v0_path(prefix, &mut reference, out, depth - 1)
        }
        _ => None,
    }
}

fn disambiguator(input: &mut &str) -> Option<u64> {
    let Some(rest) = input.strip_prefix('s') else { return Some(0) };
    *input = rest;
    base62(input)?.checked_add(1)
}

fn base62(input: &mut &str) -> Option<u64> {
    let (digits, tail) = input.split_once('_')?;
    let mut value = 0u64;
    for digit in digits.bytes() {
        let digit = match digit {
            b'0'..=b'9' => digit - b'0',
            b'a'..=b'z' => digit - b'a' + 10,
            b'A'..=b'Z' => digit - b'A' + 36,
            _ => return None,
        };
        value = value.checked_mul(62)?.checked_add(u64::from(digit))?;
    }
    *input = tail;
    value.checked_add(u64::from(!digits.is_empty()))
}

fn identifier<'s>(input: &mut &'s str) -> Option<(&'s str, bool)> {
    let unicode = if let Some(rest) = input.strip_prefix('u') {
        *input = rest;
        true
    } else {
        false
    };
    let len = decimal(input)?;
    if let Some(rest) = input.strip_prefix('_') {
        *input = rest;
    }
    let name = take(input, len)?;
    name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_').then_some((name, unicode))
}

fn push_identifier(out: &mut String, name: &str, unicode: bool) -> Option<()> using alloc: Alloc<'_> {
    if unicode {
        punycode(name, out)?;
    } else {
        out.push_str(name);
    }
    Some(())
}

/// RFC 3492 Bootstring with Rust v0's underscore delimiter. The fixed buffer
/// bounds both the width of the scratch space and the insertion work.
fn punycode(name: &str, out: &mut String) -> Option<()> using alloc: Alloc<'_> {
    let (basic, extended) = name.rsplit_once('_').unwrap_or(("", name));
    if extended.is_empty() {
        return None;
    }
    let mut chars = ['\0'; 256];
    let mut len = basic.len();
    for (slot, byte) in chars.get_mut(..len)?.iter_mut().zip(basic.bytes()) {
        *slot = char::from(byte);
    }
    let mut digits = extended.bytes().peekable();
    let (mut n, mut index, mut bias) = (128u32, 0u32, 72u32);
    while digits.peek().is_some() {
        if len == chars.len() {
            return None;
        }
        let previous = index;
        let mut weight = 1u32;
        let mut k = 36u32;
        loop {
            let digit = match digits.next()? {
                b @ b'a'..=b'z' => u32::from(b - b'a'),
                b @ b'0'..=b'9' => u32::from(b - b'0' + 26),
                _ => return None,
            };
            index = index.checked_add(digit.checked_mul(weight)?)?;
            let threshold = k.saturating_sub(bias).clamp(1, 26);
            if digit < threshold {
                break;
            }
            weight = weight.checked_mul(36 - threshold)?;
            k += 36;
        }
        let Ok(count) = u32::try_from(len + 1) else { return None };
        bias = adapt(index - previous, count, previous == 0);
        n = n.checked_add(index / count)?;
        index %= count;
        let Ok(at) = usize::try_from(index) else { return None };
        // The remainder is at most len, and the full-buffer check left one slot.
        chars.copy_within(at..len, at + 1);
        let ch = char::from_u32(n)?;
        if ch.is_control() {
            return None;
        }
        *chars.get_mut(at)? = ch;
        len += 1;
        index += 1;
    }
    for &c in chars.get(..len)? {
        out.push(c);
    }
    Some(())
}

fn adapt(delta: u32, count: u32, first: bool) -> u32 {
    // The widened arithmetic covers the intermediate addition for any u32.
    let mut delta = u64::from(delta) / if first { 700 } else { 2 };
    delta += delta / u64::from(count);
    let mut k = 0;
    while delta > 455 {
        delta /= 35;
        k += 36;
    }
    k + (36 * delta / (delta + 38)) as u32
}

#[cfg(test)]
mod tests {
    use blaze_own::Erased;
    use bstd::mem::{Frame, Tag};

    use super::*;

    #[test]
    fn legacy_paths_strip_the_hash_and_decode_rust_escapes() {
        let frame = Frame::with_reserve(1 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        assert_eq!(
            demangle("__ZN4demo12_$LT$T$GT$xx17h0123456789abcdefE", alloc).0.as_str(),
            "demo::<T>xx"
        );
        let escaped = "$SP$$BP$$RF$$C$$u20$$u7b$$u7d$$u27$foo..bar";
        let symbol = blaze_tool_rt::guarded::format_scratch(alloc, format_args!("_ZN{}{escaped}17h0123456789abcdefE", escaped.len()));
        assert_eq!(demangle(&symbol.0, alloc).0.as_str(), "@*&, {}'foo::bar");
    }

    #[test]
    fn v0_paths_handle_disambiguators_namespaces_and_rust_punycode() {
        let frame = Frame::with_reserve(1 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        assert_eq!(demangle("__RNvNtCs7_A4demo3mod4func", alloc).0.as_str(), "__RNvNtCs7_A4demo3mod4func");
        assert_eq!(demangle("__RNvNtCs7_4demo3mod4func", alloc).0.as_str(), "demo::mod::func");
        assert_eq!(demangle("_RNvC4demou9bcher_kva", alloc).0.as_str(), "demo::bücher");
        assert_eq!(demangle("_RNCNvC4demo4funcs_0", alloc).0.as_str(), "demo::func::{closure#1}");
        assert_eq!(demangle("_RNvC4demo4funcC3app", alloc).0.as_str(), "demo::func");
        assert_eq!(demangle("_RNvC4demo10_leading_42", alloc).0.as_str(), "demo::leading_42");
        assert_eq!(demangle("_RNvC4demo4funcB1_.llvm.ABC", alloc).0.as_str(), "demo::func");
    }

    #[test]
    fn unrelated_and_incomplete_symbols_keep_the_original_spelling() {
        let frame = Frame::with_reserve(1 << 20, Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        for spelling in [
            "_printf", "_ZN3foo3barE", "__ZN40aE", "_ZN1éE", "_RNvC4demo99x",
            "_RNvC4demou1z", "_RB_", "_RIC4demoE", "_RNvB_3foo", "_RC1é",
            "_ZN6$u+41$E", "_RC18446744073709551616a", "_RC2C2B1_",
        ] {
            assert_eq!(demangle(spelling, erased.handle()).0.as_str(), spelling);
        }
    }
}
