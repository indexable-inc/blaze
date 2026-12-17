//! BRF2 body run facts. Covered checker keys are borrowed directly from the input.
//! The caller supplies rule policy and assigns store or CAS types to the content IDs.
//!
//! ```text
//! payload        "BRF2" | form u16 = 5 | tag u8 | 0 u8 | errors u32 | rule u16 | 0 u16 | count u32 | count * key [16] | typed | body_ir | semantic_deps
//! tag            0 clean (errors 0, rule 0) | 1 errors (errors >= 1, rule: the first error's rule)
//!                | 2 untyped (errors 0, rule: the not-typed rule) | 3 typed (errors 0, rule: the
//!                borrow-not-checked rule)
//! key            a covered item's checker key, `blaze_typeck::ItemKey` as 16 big-endian bytes, as
//!                `work::body_payload` holds them; sorted, strictly ascending (one each)
//! typed          0 u8 (no typed record) | 1 u8, then the typed record's store key [32]
//! body_ir        0 u8 (no BZAIR01 record) | 1 u8, then the BZAIR01 record's CAS key [32]
//! semantic_deps  0 u8 (not checked / no BSD1 record) | 1 u8, then the BSD1 record's store key [32]
//! ```
//!
//! Little-endian numbers, every unused byte zero: the bytes are a function of (class, covered
//! set, typed key, body_ir key, semantic_deps key) alone (rule 25), so two builders of one answer
//! write equal bytes.

use blaze_ids::ContentId;

/// The payload's first four bytes: another form's are refused.
const MAGIC: [u8; 4] = *b"BRF2";

/// The form number after the magic.
/// Form 3: the typed record's key after the covered keys.
/// Form 4: the Stage A `BZAIR01` body IR CAS key after the typed record key.
/// Form 5: the content-addressed `BSD1` semantic-deps store key after the body IR key.
const FORM: u16 = 5;

const ABSENT: u8 = 0;
const PRESENT: u8 = 1;

/// A store key's bytes.
const STORE_KEY: usize = 32;

/// The head's bytes: everything before the keys.
const HEAD: usize = 20;

/// One covered key's bytes.
const KEY: usize = 16;

const CLEAN: u8 = 0;
const ERRORS: u8 = 1;
const UNTYPED: u8 = 2;
const TYPED: u8 = 3;

/// What a body's check came to, as `run` needs it: the only class a program may call into is
/// `Clean`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    /// Checked whole, no error.
    Clean,
    /// Checked, `errors` findings that are errors (at least one, by its type: a record saying
    /// none is refused by [`read`] as [`BodyFactsError::NoErrors`]); the rule of the first.
    Errors { errors: core::num::NonZeroU32, first: u16 },
    /// Types checked whole, no error; the borrow check refused or not run: the rule of the note
    /// that says so (`BORROWS_NOT_CHECKED`). Borrows never change what a body does.
    Typed { rule: u16 },
    /// Refused, panicked, or its types not checked to the end: the rule that says so
    /// (`TYPES_NOT_CHECKED`, or `NOT_RUN` for a refusal, a panic or a body no check ran).
    Untyped { rule: u16 },
}

/// The three optional content IDs refer to the typed record, BZAIR01 and BSD1 respectively.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BodyFactsRecord<'a> {
    pub class: Class,
    pub covers: &'a [[u8; KEY]],
    pub typed: Option<ContentId>,
    pub body_ir: Option<ContentId>,
    pub semantic_deps: Option<ContentId>,
}

/// Decode the covered items in checker order without allocating.
pub fn covered(keys: &[[u8; KEY]]) -> impl ExactSizeIterator<Item = blaze_typeck::ItemKey> + '_ {
    keys.iter().map(|key| blaze_typeck::ItemKey(u128::from_be_bytes(*key)))
}

/// Why bytes are not a facts record, or why a record cannot be written: each names what.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BodyFactsError {
    /// Shorter than the head.
    Short { len: usize },
    /// Another form's magic.
    Magic { found: [u8; 4] },
    /// Another form number.
    Form { found: u16 },
    /// A class tag that is unknown.
    Tag { tag: u8 },
    /// A field the class does not use is not zero.
    Fields { tag: u8 },
    /// An errors class whose error count is zero: no verdict (finding 13).
    NoErrors,
    /// A byte that must be zero is not, at this offset.
    Reserved { at: usize },
    /// The head's key count and the bytes disagree.
    Size { count: u32, len: usize },
    /// The keys are not sorted one each, at this key (the later of the two).
    Unsorted { at: usize },
    /// More keys than the count's 32 bits hold (a write).
    TooMany { count: usize },
    /// The mark after the covered keys is neither "no typed record" nor "its key follows".
    TypedMark { mark: u8 },
    /// The mark after the typed slot is neither "no BZAIR01 record" nor "its key follows".
    BodyIrMark { mark: u8 },
    /// The mark after the body-IR slot is neither "no BSD1 record" nor "its key follows".
    SemanticDepsMark { mark: u8 },
}

impl core::fmt::Display for BodyFactsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            BodyFactsError::Short { len } => write!(f, "a body's run facts of {len} bytes, shorter than their {HEAD}-byte head (engine_body_facts.rs `read`)"),
            BodyFactsError::Magic { found } => write!(f, "a body's run facts of form {found:?}, not {MAGIC:?} (engine_body_facts.rs `read`)"),
            BodyFactsError::Form { found } => write!(f, "a body's run facts of form number {found}, not {FORM} (engine_body_facts.rs `read`)"),
            BodyFactsError::Tag { tag } => write!(f, "a body's run facts of class tag {tag}, none of 0 (clean), 1 (errors), 2 (untyped), 3 (typed) (engine_body_facts.rs `read`)"),
            BodyFactsError::Fields { tag } => write!(f, "a body's run facts of class tag {tag} whose error count or rule is not what the class holds (engine_body_facts.rs `read`)"),
            BodyFactsError::NoErrors => f.write_str("a body's run facts of class tag 1 (errors) with an error count of zero (engine_body_facts.rs `read`)"),
            BodyFactsError::Reserved { at } => write!(f, "a body's run facts whose byte {at} is not zero (engine_body_facts.rs `read`)"),
            BodyFactsError::Size { count, len } => write!(f, "a body's run facts naming {count} covered keys in {len} bytes (engine_body_facts.rs `read`)"),
            BodyFactsError::Unsorted { at } => write!(f, "a body's run facts whose covered keys are not sorted one each at key {at} (engine_body_facts.rs)"),
            BodyFactsError::TooMany { count } => write!(f, "a body covering {count} items, more than a record's 32-bit count holds (engine_body_facts.rs `write`)"),
            BodyFactsError::TypedMark { mark } => write!(f, "a body's run facts whose typed-record mark is {mark}, neither {ABSENT} (none) nor {PRESENT} (its key follows) (engine_body_facts.rs `read`)"),
            BodyFactsError::BodyIrMark { mark } => write!(f, "a body's run facts whose BZAIR01 body-ir mark is {mark}, neither {ABSENT} (none) nor {PRESENT} (its key follows) (engine_body_facts.rs `read`)"),
            BodyFactsError::SemanticDepsMark { mark } => write!(f, "a body's run facts whose BSD1 semantic-deps mark is {mark}, neither {ABSENT} (none) nor {PRESENT} (its key follows) (engine_body_facts.rs `read`)"),
        }
    }
}

/// An unchecked type takes precedence over errors, then a skipped borrow check.
pub fn class_of(
    rules: impl IntoIterator<Item = u16>,
    is_untyped: impl Fn(u16) -> bool,
    borrows_not_checked: u16,
    is_error: impl Fn(u16) -> bool,
) -> Class {
    let mut errors = 0u32;
    let mut first = 0u16;
    let mut typed = false;
    for rule in rules {
        if is_untyped(rule) {
            return Class::Untyped { rule };
        }
        if rule == borrows_not_checked {
            typed = true;
        }
        if is_error(rule) {
            if errors == 0 {
                first = rule;
            }
            errors = errors.saturating_add(1);
        }
    }
    if let Some(errors) = core::num::NonZeroU32::new(errors) {
        Class::Errors { errors, first }
    } else if typed {
        Class::Typed { rule: borrows_not_checked }
    } else {
        Class::Clean
    }
}

fn validate_order(keys: &[[u8; KEY]]) -> Result<(), BodyFactsError> {
    for (previous, (at, current)) in keys.iter().zip(keys.iter().enumerate().skip(1)) {
        if previous >= current {
            return Err(BodyFactsError::Unsorted { at });
        }
    }
    Ok(())
}

fn slot(key: Option<&ContentId>) -> impl Iterator<Item = u8> + '_ {
    let (mark, bytes): (u8, &[u8]) = match key {
        Some(id) => (PRESENT, &id.0),
        None => (ABSENT, &[]),
    };
    core::iter::once(mark).chain(bytes.iter().copied())
}

/// Validate before appending anything. A single exact-length iterator lets the caller's
/// vector reserve once, regardless of its allocator.
pub fn write(record: BodyFactsRecord<'_>, into: &mut impl Extend<u8>) -> Result<(), BodyFactsError> {
    let BodyFactsRecord { class, covers, typed, body_ir, semantic_deps } = record;
    let count =
        u32::try_from(covers.len()).map_err(|_| BodyFactsError::TooMany { count: covers.len() })?;
    validate_order(covers)?;
    let (tag, errors, rule) = match class {
        Class::Clean => (CLEAN, 0, 0),
        Class::Errors { errors, first } => (ERRORS, errors.get(), first),
        Class::Untyped { rule } => (UNTYPED, 0, rule),
        Class::Typed { rule } => (TYPED, 0, rule),
    };
    into.extend(
        MAGIC.into_iter()
            .chain(FORM.to_le_bytes())
            .chain([tag, 0])
            .chain(errors.to_le_bytes())
            .chain(rule.to_le_bytes())
            .chain([0, 0])
            .chain(count.to_le_bytes())
            .chain(blaze_own::pod::as_bytes_slice(covers).iter().copied())
            .chain(slot(typed.as_ref()))
            .chain(slot(body_ir.as_ref()))
            .chain(slot(semantic_deps.as_ref())),
    );
    Ok(())
}

fn read_slot(
    bytes: &[u8],
    size: BodyFactsError,
    invalid: impl FnOnce(u8) -> BodyFactsError,
) -> Result<(Option<ContentId>, &[u8]), BodyFactsError> {
    match bytes.split_first().ok_or(size)? {
        (&ABSENT, tail) => Ok((None, tail)),
        (&PRESENT, rest) => {
            let key = rest.get(..STORE_KEY).ok_or(size)?.try_into().map_err(|_| size)?;
            Ok((Some(ContentId(key)), rest.get(STORE_KEY..).ok_or(size)?))
        }
        (&mark, _) => Err(invalid(mark)),
    }
}

/// `bytes` as a body's run facts, every length and order checked here, once (rule 74), the keys
/// read in place.
pub fn read(bytes: &[u8]) -> Result<BodyFactsRecord<'_>, BodyFactsError> {
    let short = BodyFactsError::Short { len: bytes.len() };
    let head: &[u8; HEAD] = bytes.get(..HEAD).ok_or(short)?.try_into().map_err(|_| short)?;
    let tail = bytes.get(HEAD..).ok_or(short)?;
    let magic = [head[0], head[1], head[2], head[3]];
    if magic != MAGIC {
        return Err(BodyFactsError::Magic { found: magic });
    }
    let form = u16::from_le_bytes([head[4], head[5]]);
    if form != FORM {
        return Err(BodyFactsError::Form { found: form });
    }
    for at in [7, 14, 15] {
        if head[at] != 0 {
            return Err(BodyFactsError::Reserved { at });
        }
    }
    let tag = head[6];
    let errors = u32::from_le_bytes([head[8], head[9], head[10], head[11]]);
    let rule = u16::from_le_bytes([head[12], head[13]]);
    let count = u32::from_le_bytes([head[16], head[17], head[18], head[19]]);
    let class = match tag {
        CLEAN if errors == 0 && rule == 0 => Class::Clean,
        ERRORS => Class::Errors {
            errors: core::num::NonZeroU32::new(errors).ok_or(BodyFactsError::NoErrors)?,
            first: rule,
        },
        UNTYPED if errors == 0 => Class::Untyped { rule },
        TYPED if errors == 0 => Class::Typed { rule },
        CLEAN | UNTYPED | TYPED => return Err(BodyFactsError::Fields { tag }),
        tag => return Err(BodyFactsError::Tag { tag }),
    };
    let size = BodyFactsError::Size { count, len: bytes.len() };
    let key_len = usize::try_from(count).map_err(|_| size)?.checked_mul(KEY).ok_or(size)?;
    let keys = tail.get(..key_len).ok_or(size)?;
    let after_keys = tail.get(key_len..).ok_or(size)?;
    let (typed, tail) = read_slot(after_keys, size, |mark| BodyFactsError::TypedMark { mark })?;
    let (body_ir, tail) = read_slot(tail, size, |mark| BodyFactsError::BodyIrMark { mark })?;
    let (semantic_deps, tail) = read_slot(tail, size, |mark| BodyFactsError::SemanticDepsMark { mark })?;
    if !tail.is_empty() {
        return Err(size);
    }
    let covers = blaze_own::pod::cast_slice::<u8, [u8; KEY]>(keys).map_err(|_| size)?;
    validate_order(covers)?;
    Ok(BodyFactsRecord { class, covers, typed, body_ir, semantic_deps })
}

#[cfg(test)]
mod tests {
    use super::{BodyFactsError, BodyFactsRecord, Class, ContentId, covered, read, write};
    use blaze_own::Vec;

    const KEYS: [[u8; 16]; 2] = [[1; 16], [2; 16]];
    const TYPED: ContentId = ContentId([7; 32]);

    fn record(class: Class, covers: &[[u8; 16]], typed: Option<ContentId>) -> BodyFactsRecord<'_> {
        BodyFactsRecord { class, covers, typed, body_ir: None, semantic_deps: None }
    }

    fn encoded(record: BodyFactsRecord<'_>) -> Result<Vec<u8, blaze_own::Alloc<'static>>, BodyFactsError> {
        let mut bytes = Vec::new_in(blaze_own::testing::heap().alloc());
        write(record, &mut bytes)?;
        Ok(bytes)
    }

    #[test]
    fn form5_error_header_and_empty_slots_match_wire_bytes() -> Result<(), BodyFactsError> {
        let errors = core::num::NonZeroU32::MIN.saturating_add(2);
        let facts = record(Class::Errors { errors, first: 0x1234 }, &[], None);
        let bytes = [
            b'B', b'R', b'F', b'2', 5, 0, 1, 0, 3, 0, 0, 0, 0x34, 0x12, 0, 0,
            0, 0, 0, 0, 0, 0, 0,
        ];
        assert_eq!(encoded(facts)?.as_slice(), &bytes);
        assert_eq!(read(&bytes), Ok(facts));
        Ok(())
    }

    #[test]
    fn classes_and_keys_round_trip_deterministically() -> Result<(), BodyFactsError> {
        let classes = [
            Class::Clean,
            Class::Errors { errors: core::num::NonZeroU32::MIN, first: 8 },
            Class::Untyped { rule: 10 },
            Class::Typed { rule: 9 },
        ];
        for class in classes {
            for covers in [&[][..], &KEYS[..1], &KEYS[..]] {
                let facts = record(class, covers, None);
                let bytes = encoded(facts)?;
                assert_eq!(read(&bytes), Ok(facts));
                assert_eq!(encoded(facts)?.as_slice(), bytes.as_slice());
                let typed = record(class, covers, Some(TYPED));
                let with_key = encoded(typed)?;
                assert_eq!(read(&with_key), Ok(typed));
                assert_ne!(with_key.as_slice(), bytes.as_slice());
                let keys = covered(read(&bytes)?.covers).map(|key| key.0);
                assert!(keys.eq(covers.iter().map(|key| u128::from_be_bytes(*key))));
            }
        }
        Ok(())
    }

    #[test]
    fn form5_body_ir_and_semantic_deps_round_trip_and_corruption_checks() -> Result<(), BodyFactsError> {
        let typed = record(Class::Clean, &KEYS, Some(TYPED));
        let raw = encoded(typed)?;
        let all = BodyFactsRecord {
            body_ir: Some(ContentId([9; 32])),
            semantic_deps: Some(ContentId([11; 32])),
            ..typed
        };
        let with_keys = encoded(all)?;
        assert_eq!(read(&with_keys), Ok(all));
        assert_ne!(raw.as_slice(), with_keys.as_slice());

        let mut bad_body_ir = raw.clone();
        let body_ir_pos = bad_body_ir.len() - 2;
        bad_body_ir[body_ir_pos] = 2;
        assert_eq!(read(&bad_body_ir), Err(BodyFactsError::BodyIrMark { mark: 2 }));

        let mut bad_sem = raw.clone();
        let sem_pos = bad_sem.len() - 1;
        bad_sem[sem_pos] = 2;
        assert_eq!(read(&bad_sem), Err(BodyFactsError::SemanticDepsMark { mark: 2 }));

        let mut old_form = raw;
        old_form[4..6].copy_from_slice(&4u16.to_le_bytes());
        assert_eq!(read(&old_form), Err(BodyFactsError::Form { found: 4 }));
        Ok(())
    }

    #[test]
    fn malformed_records_and_unsorted_writes_are_refused() -> Result<(), BodyFactsError> {
        let good = encoded(record(Class::Clean, &KEYS, None))?;
        assert_eq!(read(&good[..19]), Err(BodyFactsError::Short { len: 19 }), "shorter than its head");
        assert_eq!(read(&[]), Err(BodyFactsError::Short { len: 0 }), "empty");
        let edited = |at: usize, byte: u8| {
            let mut bytes = good.clone();
            bytes[at] = byte;
            bytes
        };
        assert_eq!(read(&edited(0, b'X')), Err(BodyFactsError::Magic { found: [b'X', b'R', b'F', b'2'] }), "another form's magic");
        assert_eq!(read(&edited(4, 1)), Err(BodyFactsError::Form { found: 1 }), "another form number");
        assert_eq!(read(&edited(6, 9)), Err(BodyFactsError::Tag { tag: 9 }), "a tag of no class");
        assert_eq!(read(&edited(8, 1)), Err(BodyFactsError::Fields { tag: 0 }), "a clean body with an error count");
        assert_eq!(read(&edited(7, 1)), Err(BodyFactsError::Reserved { at: 7 }), "a reserved byte set");
        assert_eq!(read(&edited(6, 1)), Err(BodyFactsError::NoErrors), "an error class with no error");
        assert_eq!(read(&good[..good.len() - 1]), Err(BodyFactsError::Size { count: 2, len: good.len() - 1 }), "a key cut short");
        let mut longer = good.clone();
        longer.push(0);
        assert_eq!(read(&longer), Err(BodyFactsError::Size { count: 2, len: good.len() + 1 }), "a byte past the keys");
        // The two keys swapped: not sorted. The two equal: not one each.
        let mut swapped = good.clone();
        let [first, second] = KEYS;
        swapped[20..36].copy_from_slice(&second);
        swapped[36..52].copy_from_slice(&first);
        assert_eq!(read(&swapped), Err(BodyFactsError::Unsorted { at: 1 }), "unsorted keys");
        let mut twice = good.clone();
        twice[36..52].copy_from_slice(&first);
        assert_eq!(read(&twice), Err(BodyFactsError::Unsorted { at: 1 }), "a key twice");
        // The typed mark: another value, and a typed key cut short or followed by a byte.
        assert_eq!(read(&edited(good.len() - 3, 2)), Err(BodyFactsError::TypedMark { mark: 2 }), "a typed mark of no meaning");
        let with_typed = encoded(record(Class::Clean, &KEYS, Some(TYPED)))?;
        assert_eq!(read(&with_typed[..with_typed.len() - 1]), Err(BodyFactsError::Size { count: 2, len: with_typed.len() - 1 }), "a typed key cut short");
        let mut past = with_typed.clone();
        past.push(0);
        assert_eq!(read(&past), Err(BodyFactsError::Size { count: 2, len: with_typed.len() + 1 }), "a byte past the typed key");

        // The writer refuses what the reader would, and writes nothing.
        let alloc = blaze_own::testing::heap().alloc();
        let mut out: blaze_own::Vec<u8, _> = blaze_own::Vec::new_in(alloc);
        assert_eq!(write(record(Class::Clean, &[second, first], Some(TYPED)), &mut out), Err(BodyFactsError::Unsorted { at: 1 }), "unsorted keys are not written");
        // An error class with no error cannot be written: its count is a `NonZeroU32` (finding 13).
        assert_eq!(out.len(), 0, "a refusal writes nothing");
        Ok(())
    }
}
