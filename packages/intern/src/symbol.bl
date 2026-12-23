//! Interned strings: symbols declared at compile time ([`symbols`]) and ones interned at
//! runtime, as `u32` IDs.
//!
//! A [`Symbol`] is an ID in the symbol table (`text`): `1..=STATIC` are the compiled-in texts of
//! [`symbols::TEXTS`] (the declared symbols, then each list's), every other one a text interned
//! at runtime. The table holds the compiled-in texts first, so interning a declared symbol's
//! text gives the declared symbol. A symbol is never freed while the process runs.

use core::{cmp::Ordering, fmt, num::NonZeroU32};

pub mod symbols;

pub use blaze_ids::names::order_key;

/// A compiled-in symbol's text and its order key, read by [`Symbol::cmp_order`] without the
/// table.
pub(crate) struct Text {
    key: u64,
    str: &'static str,
}

impl Text {
    pub(crate) const fn new(str: &'static str) -> Text {
        Text { key: order_key(str.as_bytes()), str }
    }
}

/// # Invariant
///
/// `id` names a compiled-in text or a published record. Callers with raw IDs must
/// validate them through [`Symbol::from_id`].
#[derive(PartialEq, Eq, Hash, Clone, Copy)]
pub struct Symbol {
    id: NonZeroU32,
}

impl fmt::Debug for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_str().fmt(f)
    }
}

const _: () = assert!(size_of::<Symbol>() == size_of::<u32>());
const _: () = assert!(size_of::<Option<Symbol>>() == size_of::<u32>());
const _: () = assert!(symbols::STATIC < usize::MAX >> (usize::BITS - u32::BITS));

/// The process's symbol table, every value of which is text. Only this module reaches it, so
/// every value in it is a compiled-in `&str` or a copy of a `&str` interned: reading one as a
/// `str` needs no check. That is what its one unsafe operation buys: [`Symbol::as_str`] costs a
/// range check and two loads, where checking the UTF-8 again would scan every byte of the name
/// each time.
#[expect(unsafe_code, reason = "the private table preserves UTF-8 across repeated reads")]
mod text {
    use std::sync::OnceLock;

    use super::{order_key, symbols};
    use crate::table::{Shape, Table};

    static TABLE: OnceLock<Table> = OnceLock::new();

    /// The symbol table's shape: the compiled-in texts first, every value text.
    fn shape() -> Shape {
        Shape {
            statics: u32::try_from(symbols::STATIC)
                .unwrap_or_else(|error| crate::space::capacity_exhausted(error)),
            static_bytes: |id| {
                let text = id.checked_sub(1).and_then(|i| symbols::TEXTS.get(crate::space::index(i)));
                match text {
                    Some(text) => text.str.as_bytes(),
                    None => crate::space::capacity_exhausted(format_args!("invalid static ID {id}")),
                }
            },
            key: order_key,
        }
    }

    #[inline]
    fn table() -> &'static Table {
        // Every compiled-in symbol `1..=STATIC` is resolved via `symbols::COMPILED` before
        // `text::intern`/`text::find` is ever called, and `get`/`bytes`/`key` short-circuit on
        // `id < first`, so we never need to pre-populate the overlay with static symbols.
        TABLE.get_or_init(|| Table::new_overlay_only(shape()))
    }

    pub(super) fn intern(s: &str) -> u32 {
        table().intern(s.as_bytes())
    }

    pub(super) fn find(s: &str) -> Option<u32> {
        TABLE.get()?.find(s.as_bytes())
    }

    /// Whether `id` names a symbol of this process.
    pub(super) fn names(id: u32) -> bool {
        TABLE.get().is_some_and(|table| table.get(id).is_some())
    }

    pub(super) fn key(id: u32) -> u64 {
        table().key(id)
    }

    /// The text of `id`, which a held symbol names.
    #[inline]
    pub(super) fn str(id: u32) -> &'static str {
        let bytes = table().bytes(id);
        // SAFETY: `bytes` rejects unknown IDs. Static entries come from `str`, and the
        // only writer, `intern`, copies a whole `str`. The ID slot's acquire load sees
        // the initialized bytes, which stay immutable for the life of the process.
        unsafe { core::str::from_utf8_unchecked(bytes) }
    }

    /// One past the highest ID made so far.
    #[cfg(test)]
    pub(super) fn end() -> u32 {
        table().end()
    }
}

impl Symbol {
    /// Compiled-in symbol `index` of [`symbols::TEXTS`].
    pub(crate) const fn from_index(index: usize) -> Symbol {
        if index < symbols::STATIC {
            // STATIC fits in u32 and index is zero-based.
            let [a, b, c, d, ..] = index.to_le_bytes();
            Symbol { id: NonZeroU32::MIN.saturating_add(u32::from_le_bytes([a, b, c, d])) }
        } else {
            panic!("invalid compiled-in symbol index")
        }
    }

    /// Names too large for a record are rejected before hashing or publication.
    #[inline]
    pub fn intern(s: &str) -> Self {
        if !crate::typed::fits_record(s.len()) {
            crate::space::capacity_exhausted("symbol exceeds the record length limit");
        }
        Self::intern_at(s, symbols::COMPILED.get(s))
    }

    /// [`Symbol::intern`] of `s` whose [`blaze_phf::name_hash`] is `hash`, from a caller that
    /// hashed it while its bytes were in registers. A compiled-in text ([`symbols::TEXTS`]: the
    /// declared symbols, the common names among them, each list's) is its fixed symbol from
    /// [`symbols::COMPILED`], one lookup under `hash` with no probe of the table and no hash
    /// of `s`. Any other is looked up in the table, which places values by SipHash under keys
    /// of its own, never by `name_hash`: that hash is fixed and inverts step by step, so a source
    /// could pick thousands of names with one (`crate::table`'s doc).
    /// Returns `None` for oversized names or a lookup miss with a stale hash.
    #[inline]
    pub fn intern_hashed(s: &str, hash: u64) -> Option<Self> {
        Some(Self::intern_at(s, Self::compiled_hashed(s, hash)?))
    }

    /// Outer None rejects invalid input. Some(None) permits an overlay lookup.
    #[inline]
    fn compiled_hashed(s: &str, hash: u64) -> Option<Option<usize>> {
        if !crate::typed::fits_record(s.len()) {
            return None;
        }
        let index = symbols::COMPILED.index_by_name_hash(hash, s.as_bytes());
        // Hits already compared the bytes. A false miss would give a compiled-in
        // name a second ID in the overlay, breaking pointer-free symbol equality.
        if index.is_none() && hash != blaze_phf::name_hash(s.as_bytes()) {
            return None;
        }
        Some(index)
    }

    #[inline]
    fn intern_at(s: &str, compiled: Option<usize>) -> Self {
        match compiled {
            Some(index) => Symbol::from_index(index),
            None => Symbol::from_held_id(text::intern(s)),
        }
    }

    /// The symbol of `s`, if one was interned.
    #[inline]
    pub fn find(s: &str) -> Option<Symbol> {
        if !crate::typed::fits_record(s.len()) {
            return None;
        }
        Self::find_at(s, symbols::COMPILED.get(s))
    }

    /// [`Symbol::find`] of `s` whose [`blaze_phf::name_hash`] is `hash`, as
    /// [`Symbol::intern_hashed`].
    #[inline]
    pub fn find_hashed(s: &str, hash: u64) -> Option<Symbol> {
        Self::find_at(s, Self::compiled_hashed(s, hash)?)
    }

    #[inline]
    fn find_at(s: &str, compiled: Option<usize>) -> Option<Symbol> {
        match compiled {
            Some(index) => Some(Symbol::from_index(index)),
            None => text::find(s).map(Symbol::from_held_id),
        }
    }

    /// The symbol's ID, which means this text in this process alone.
    #[inline]
    pub fn id(self) -> u32 {
        self.id.get()
    }

    /// The symbol of a stored ID, `None` when it names no symbol in this process.
    #[inline]
    pub fn from_id(id: u32) -> Option<Symbol> {
        let id = NonZeroU32::new(id)?;
        let known = crate::space::index(id.get()) <= symbols::STATIC || text::names(id.get());
        known.then_some(Symbol { id })
    }

    /// Only the private text table supplies these already published IDs.
    #[inline]
    fn from_held_id(id: u32) -> Symbol {
        let Some(id) = NonZeroU32::new(id) else { panic!("a symbol ID is never zero") };
        Symbol { id }
    }

    pub fn empty() -> Self {
        symbols::__empty
    }

    #[inline]
    pub fn as_str(&self) -> &'static str {
        if let Some(text) = self.text() {
            return text.str;
        }
        text::str(self.id())
    }

    /// The symbol's [`order_key`], stored beside it when it was interned.
    #[inline]
    pub fn order_key(&self) -> u64 {
        match self.text() {
            Some(text) => text.key,
            None => text::key(self.id()),
        }
    }

    /// The order of `self.as_str().cmp(other.as_str())`: the order keys first, the bytes only
    /// when they tie.
    #[inline]
    pub fn cmp_order(&self, other: &Symbol) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        match self.order_key().cmp(&other.order_key()) {
            Ordering::Equal => self.as_str().as_bytes().cmp(other.as_str().as_bytes()),
            Ordering::Less => Ordering::Less,
            Ordering::Greater => Ordering::Greater,
        }
    }

    /// The symbol's index in [`symbols::Declared`] when it is a declared one, from one compare;
    /// `None` for one interned at run time or of a list such as [`symbols::Integer`].
    /// Interning a declared symbol's text gives the declared symbol, so a name read from source
    /// has its index too.
    #[inline]
    pub fn declared_index(&self) -> Option<u16> {
        let index = crate::space::index(self.id()) - 1;
        if index >= symbols::DECLARED {
            return None;
        }
        Some(u16::try_from(index).unwrap_or_else(|error| crate::space::capacity_exhausted(error)))
    }

    /// The symbol's index in [`symbols::TEXTS`] when it is compiled in.
    #[inline]
    pub(crate) fn static_index(&self) -> Option<usize> {
        let index = crate::space::index(self.id()) - 1;
        (index < symbols::STATIC).then_some(index)
    }

    #[inline]
    fn text(&self) -> Option<&'static Text> {
        symbols::TEXTS.get(crate::space::index(self.id()) - 1)
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_str().fmt(f)
    }
}

/// A fixed set of declared symbols (lang items, builtin attributes, target features) as the
/// `u16` index of each in the set: a table by [`Symbol::declared_index`], built by `const fn`,
/// so recognizing a member is one compare and one load, with no hash and no string compared.
/// 2 bytes a declared symbol.
pub struct KnownNames {
    by_declared: [u16; symbols::DECLARED],
}

impl KnownNames {
    const NONE: u16 = u16::MAX;

    /// The set whose member `i` is `members[i]`. A symbol named twice is the first member
    /// that names it. Returns `None` if a position would reach the absent sentinel.
    pub const fn new(members: &[symbols::Declared]) -> Option<KnownNames> {
        if members.len() > 65_535 {
            return None;
        }
        let mut by_declared = [KnownNames::NONE; symbols::DECLARED];
        // Declared is dense from zero and generated together with DECLARED.
        // The length guard keeps every position below the sentinel.
        let mut remaining = members;
        while let [prefix @ .., last] = remaining {
            let [lo, hi, ..] = prefix.len().to_le_bytes();
            let (_, [slot, ..]) = by_declared.split_at_mut(last.ordinal()) else { return None };
            *slot = u16::from_le_bytes([lo, hi]);
            remaining = prefix;
        }
        Some(KnownNames { by_declared })
    }

    /// The index in the set of `symbol`, if it is a member.
    #[inline]
    pub fn get(&self, symbol: &Symbol) -> Option<u16> {
        let at = *self.by_declared.get(usize::from(symbol.declared_index()?))?;
        (at != KnownNames::NONE).then_some(at)
    }

    /// The index in the set of the declared symbol `declared`, if it is a member.
    pub const fn get_declared(&self, declared: symbols::Declared) -> Option<u16> {
        match self.by_declared.split_at(declared.ordinal()) {
            (_, [at, ..]) if *at != KnownNames::NONE => Some(*at),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sym;

    #[test]
    fn smoke_test() {
        let hello = Symbol::intern("hello");
        let world = Symbol::intern("world");
        let bang = Symbol::intern("!");
        let q = Symbol::intern("?");
        assert_eq!(Symbol::intern("!"), bang);
        assert_eq!(Symbol::intern("hello"), hello);
        assert!(usize::try_from(text::end()).unwrap() > symbols::STATIC + 1);
        assert_ne!(hello, world);
        assert_ne!(bang, q);
        let default = Symbol::intern("default");
        assert_eq!(
            "hello default world!",
            format!("{} {} {}{}", hello.as_str(), default.as_str(), world.as_str(), bang.as_str())
        );
        assert_eq!(format!("{hello:?} {world}"), "\"hello\" world");
    }

    #[test]
    fn round_trips() {
        for s in ["self", "Self", "", "fn", "0", "255", "256", "a new symbol", "ünïcödé", "x"] {
            assert_eq!(Symbol::intern(s).as_str(), s);
            assert_eq!(Symbol::intern(s), Symbol::intern(&s.to_owned()));
            assert_eq!(Symbol::find(s), Some(Symbol::intern(s)));
            assert_eq!(Symbol::from_id(Symbol::intern(s).id()), Some(Symbol::intern(s)));
        }
        let long = "y".repeat(1 << 20);
        assert_eq!(Symbol::intern(&long).as_str(), long);
        assert_eq!(Symbol::find("never interned anywhere"), None);
        assert_eq!(Symbol::from_id(0), None);
        assert_eq!(Symbol::from_id(u32::MAX - 1), None);
    }

    #[test]
    fn declared_symbols_are_interned() {
        assert_eq!(Symbol::intern("self"), sym::self_);
        assert_eq!(Symbol::intern("Self"), sym::Self_);
        assert_eq!(Symbol::intern("..."), sym::dotdotdot);
        assert_eq!(Symbol::intern(""), Symbol::empty());
        assert_eq!(Symbol::empty(), sym::__empty);
        assert_eq!(sym::self_.as_str(), "self");
        assert_ne!(sym::self_, sym::Self_);
        const DECLARED: Symbol = sym::self_;
        assert_eq!(DECLARED, Symbol::intern("self"));
    }

    #[test]
    fn declared_indices() {
        use crate::sym::Declared;
        let ordinal = |d: Declared| Some(u16::try_from(d.ordinal()).unwrap());
        assert_eq!(sym::self_.declared_index(), ordinal(Declared::self_));
        assert_eq!(Symbol::intern("self").declared_index(), ordinal(Declared::self_));
        assert_eq!(sym::Self_.declared_index(), ordinal(Declared::Self_));
        assert_eq!(Symbol::empty().declared_index(), ordinal(Declared::__empty));
        assert_eq!(Symbol::intern("not a declared symbol").declared_index(), None);
        assert_eq!(sym::Integer::get(3).declared_index(), None);
        assert_eq!(sym::RaGeneratedName::get(3).declared_index(), None);
        assert!(sym::DECLARED <= usize::from(u16::MAX));
    }

    /// No two declared symbols share a text, and none is a list's: interning each text gives
    /// its own declared symbol, which tables by declared index and compares with `sym::` rely
    /// on. A list's text gives its list symbol.
    #[test]
    fn every_compiled_in_text_interns_to_itself() {
        assert_eq!(symbols::TEXTS.len(), sym::STATIC);
        for (at, text) in symbols::TEXTS.iter().enumerate() {
            let symbol = Symbol::intern(text.str);
            assert_eq!(symbol, Symbol::from_index(at), "{:?}", text.str);
            let expected = (at < sym::DECLARED).then(|| u16::try_from(at).unwrap());
            assert_eq!(symbol.declared_index(), expected);
            assert_eq!(symbol.order_key(), order_key(text.str.as_bytes()));
        }
    }

    /// Every compiled-in text is its own index in `COMPILED`, by its bytes and by a hash
    /// handed over, so interning one never probes the table.
    #[test]
    fn every_compiled_in_text_is_found_without_the_table() {
        for (at, text) in symbols::TEXTS.iter().enumerate() {
            let bytes = text.str.as_bytes();
            assert_eq!(symbols::COMPILED.get(text.str), Some(at), "{:?}", text.str);
            assert_eq!(
                symbols::COMPILED.index_by_name_hash(blaze_phf::name_hash(bytes), bytes),
                Some(at)
            );
        }
        for other in ["selff", "Self_", "a new symbol", "ünïcödé", "256", "<ra@gennew>", "c_int "]
        {
            let bytes = other.as_bytes();
            assert_eq!(
                symbols::COMPILED.index_by_name_hash(blaze_phf::name_hash(bytes), bytes),
                None,
                "{other:?}"
            );
        }
    }

    /// The names the coordinator named, and the most frequent of `library/` and `tools/harness/`,
    /// are fixed symbols.
    #[test]
    fn common_names_are_compiled_in() {
        for name in
            ["self", "Some", "Ok", "new", "iter", "std", "None", "Err", "a", "T", "unwrap", "len"]
        {
            let symbol = Symbol::intern(name);
            assert!(symbol.static_index().is_some(), "{name} is not compiled in");
            assert!(symbol.declared_index().is_some(), "{name} is not declared");
        }
        assert_eq!(Symbol::intern("c_int"), sym::c_int);
        assert_eq!(Symbol::intern("__m128i"), sym::__m128i);
    }

    #[test]
    fn stale_hash_cannot_bypass_a_declared_symbol() {
        // A stale hash can still hit the right slot. Exercise a definite false miss.
        let stale = symbols::TEXTS
            .iter()
            .map(|text| blaze_phf::name_hash(text.str.as_bytes()))
            .find(|&hash| symbols::COMPILED.index_by_name_hash(hash, b"self").is_none())
            .expect("a hash that misses self");
        assert_eq!(Symbol::find_hashed("self", stale), None);
        assert_eq!(Symbol::intern_hashed("self", stale), None);
        assert_eq!(text::find("self"), None);
        assert_eq!(Symbol::intern("self"), sym::self_);
    }

    #[test]
    fn a_hash_handed_over_is_the_same_as_hashing() {
        let mut names: Vec<String> =
            symbols::TEXTS.iter().map(|text| text.str.to_owned()).collect();
        names.extend((0..500).map(|n| format!("hashed name {n}")));
        names.extend(["", "x_", "ünïcödé", "a much longer name than one word"].map(String::from));
        for name in &names {
            let hash = blaze_phf::name_hash(name.as_bytes());
            assert_eq!(Symbol::intern_hashed(name, hash), Some(Symbol::intern(name)), "{name:?}");
            assert_eq!(Symbol::find_hashed(name, hash), Symbol::find(name), "{name:?}");
            assert_eq!(Symbol::find_hashed(name, hash), Some(Symbol::intern(name)), "{name:?}");
        }
        assert_eq!(
            Symbol::find_hashed(
                "never interned by any test",
                blaze_phf::name_hash(b"never interned by any test")
            ),
            None
        );
    }

    #[test]
    fn known_names() {
        use crate::sym::Declared;
        static SET: Option<KnownNames> =
            KnownNames::new(&[Declared::fn_, Declared::self_, Declared::fn_]);
        let set = SET.as_ref().expect("three members fit");
        assert_eq!(set.get(&sym::fn_), Some(0));
        assert_eq!(set.get(&Symbol::intern("fn")), Some(0));
        assert_eq!(set.get(&sym::self_), Some(1));
        assert_eq!(set.get(&sym::Self_), None);
        assert_eq!(set.get(&Symbol::intern("a runtime name")), None);
        assert_eq!(set.get(&sym::Integer::get(0)), None);
        assert_eq!(set.get_declared(Declared::self_), Some(1));
        assert_eq!(set.get_declared(Declared::crate_), None);
        let mut members = vec![Declared::fn_; 65_534];
        members.push(Declared::self_);
        assert_eq!(KnownNames::new(&members).and_then(|s| s.get(&sym::self_)), Some(65_534));
        members.push(Declared::crate_);
        assert!(KnownNames::new(&members).is_none());
    }

    #[test]
    fn integers() {
        for n in [0usize, 1, 9, 10, 255, 256, 1_000, 123_456_789] {
            let declared = sym::Integer::get(n);
            assert_eq!(declared.as_str(), n.to_string());
            assert_eq!(declared, Symbol::intern(&n.to_string()));
            assert_eq!(sym::Integer::as_uint(&declared), Some(n));
            assert_eq!(sym::Integer::as_uint(&Symbol::intern(&n.to_string())), Some(n));
        }
        assert_eq!(sym::Integer::as_uint(&sym::self_), None);
        assert_eq!(sym::Integer::as_uint(&Symbol::intern("12a")), None);
        assert_eq!(sym::Integer::as_uint(&sym::RaGeneratedName::get(3)), None);
        assert_eq!(sym::RaGeneratedName::get(3).as_str(), "<ra@gennew>3");
        assert_eq!(sym::RaGeneratedName::get(300).as_str(), "<ra@gennew>300");
        assert_eq!(sym::RaGeneratedName::get(300), Symbol::intern("<ra@gennew>300"));
    }

    #[test]
    fn symbols_from_many_threads() {
        let seen: Vec<Vec<Symbol>> = std::thread::scope(|scope| {
            let workers: Vec<_> = (0..16u32)
                .map(|worker| {
                    scope.spawn(move || {
                        (0..10_000u32)
                            .map(|n| (n + worker * 613) % 10_000)
                            .map(|n| Symbol::intern(&format!("racing {n}")))
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            workers.into_iter().map(|it| it.join().unwrap()).collect()
        });
        for (worker, symbols) in seen.iter().enumerate() {
            for (i, &symbol) in symbols.iter().enumerate() {
                let n = (u32::try_from(i).unwrap() + u32::try_from(worker).unwrap() * 613) % 10_000;
                assert_eq!(symbol.as_str(), format!("racing {n}"));
                assert_eq!(symbol, seen[0][usize::try_from(n).unwrap()]);
            }
        }
    }

    #[test]
    fn order_keys() {
        assert_eq!(order_key(b""), 0);
        assert_eq!(order_key(b"a"), 0x61 << 56);
        assert_eq!(order_key(b"abcdefgh"), u64::from_be_bytes(*b"abcdefgh"));
        assert_eq!(order_key(b"abcdefghij"), u64::from_be_bytes(*b"abcdefgh"));
        assert_eq!(order_key(b"a\0"), order_key(b"a"));
        for s in ["", "a", "self", "a much longer runtime symbol", "ünïcödé"] {
            assert_eq!(Symbol::intern(s).order_key(), order_key(s.as_bytes()));
        }
        assert_eq!(sym::self_.order_key(), order_key(b"self"));
        assert_eq!(sym::Integer::get(42).order_key(), order_key(b"42"));
        assert_eq!(sym::RaGeneratedName::get(7).order_key(), order_key(b"<ra@gennew>7"));
    }

    fn check_order(names: &[&str]) {
        let symbols: Vec<Symbol> = names.iter().map(|s| Symbol::intern(s)).collect();
        for a in &symbols {
            for b in &symbols {
                assert_eq!(a.cmp_order(b), a.as_str().cmp(b.as_str()), "{a:?} against {b:?}");
            }
        }
        let mut by_key = symbols.clone();
        by_key.sort_by(Symbol::cmp_order);
        let mut by_str = symbols;
        by_str.sort_by(|a, b| a.as_str().cmp(b.as_str()));
        assert_eq!(by_key, by_str);
    }

    #[test]
    fn cmp_order_is_str_order() {
        check_order(&[
            "",
            "\0",
            "a",
            "a\0",
            "a\0b",
            "a\u{1}",
            "ab",
            "abcdefgh",
            "abcdefgh\0",
            "abcdefgha",
            "abcdefghb",
            "abcdefgi",
            "self",
            "Self",
            "_",
            "~",
            "\u{7f}",
            "ünïcödé",
            "ü",
            "0",
            "255",
            "256",
            "<ra@gennew>3",
            "<ra@gennew>30",
        ]);
    }

    #[test]
    fn cmp_order_matches_str_order_on_random_names() {
        let mut rng = blaze_ids::rng::SplitMix64::new(0x5eed_0f0d_e5);
        // Few letters and lengths around 8 so that many names share an order key.
        let alphabet = ['\0', 'a', 'b', 'é', '_'];
        let names: Vec<String> = (0..400)
            .map(|_| {
                let len = rng.index(13);
                (0..len).map(|_| alphabet[rng.index(alphabet.len())]).collect()
            })
            .collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        check_order(&names);
    }
}
