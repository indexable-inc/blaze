//! `BLAZE_LAUNCH_GRANTS` (docs/plan/design/run.md, "Every program runs in the child"): the
//! grants `blaze run`'s command line gave a hosted program, handed from the parent to the
//! launcher, which makes the program's host (bstd `Hosting`) in the child with them. The one home
//! of the variable's form: the parent writes it with [`format`], the launcher reads it with
//! [`parse`], and nothing else spells it.
//!
//! **The form.** Each grant is the host's `(kind, name)` pair (blaze-cli host_grants.rs
//! `host_grant`: the kind as bstd's guest names it on the wire, `Kind::name`, then the
//! parameter's name), written `<kind>=<name>`; the grants are joined by `,`, in the order the
//! command line gave them. No grant is the empty text. Each part is 1 to [`MOST_PART`] bytes of
//! ASCII letters, digits, `_` and `-` (every kind bstd names and every parameter name a
//! blaze-edition `main` takes today); there are at most [`MOST_GRANTS`] grants and the whole is
//! at most [`MOST_BYTES`] bytes. A pair given twice is refused: the list is a set the host asks
//! of, so a second copy means the parent is out of step.
//!
//! Both sides refuse what is not of the form with a [`GrantsError`] naming the grant (counted
//! from 1) and its part: [`format`] before a byte reaches the child, [`parse`] before the
//! program starts. Nothing is skipped or guessed (rule 3).

use core::fmt;

/// The variable's name.
pub const VAR: &str = "BLAZE_LAUNCH_GRANTS";
/// The most grants one run is given (rule 18).
pub const MOST_GRANTS: usize = 64;
/// The most bytes of one kind or one name.
pub const MOST_PART: usize = 64;
/// The most bytes of the whole value: every grant at its longest, with its `=` and `,`.
pub const MOST_BYTES: usize = MOST_GRANTS * (2 * MOST_PART + 2);

/// Which part of a grant a refusal names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    Kind,
    Name,
}

impl Part {
    fn word(self) -> &'static str {
        match self {
            Part::Kind => "kind",
            Part::Name => "name",
        }
    }
}

/// Why a grants value cannot be written or read. `nth` counts grants from 1.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GrantsError {
    /// More than [`MOST_GRANTS`] grants.
    TooMany { most: usize },
    /// The value is `len` bytes, more than [`MOST_BYTES`].
    TooLong { len: usize, most: usize },
    /// The `nth` grant has no `=` between its kind and its name.
    NoEquals { nth: usize },
    /// The `nth` grant's `part` is empty.
    Empty { nth: usize, part: Part },
    /// The `nth` grant's `part` is longer than [`MOST_PART`] bytes.
    PartTooLong { nth: usize, part: Part, len: usize },
    /// The `nth` grant's `part` holds byte `byte`, which is no ASCII letter, digit, `_` or `-`.
    Character { nth: usize, part: Part, byte: u8 },
    /// The `nth` grant is the same pair as the `first`.
    Twice { nth: usize, first: usize },
    /// The value is not UTF-8.
    NotText,
}

impl fmt::Display for GrantsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{VAR} (`<kind>=<name>` pairs joined by `,`): ")?;
        match *self {
            GrantsError::TooMany { most } => write!(f, "more than {most} grants"),
            GrantsError::TooLong { len, most } => write!(f, "{len} bytes, more than {most}"),
            GrantsError::NoEquals { nth } => write!(f, "grant {nth} has no `=` between its kind and its name"),
            GrantsError::Empty { nth, part } => write!(f, "grant {nth}'s {} is empty", part.word()),
            GrantsError::PartTooLong { nth, part, len } => {
                write!(f, "grant {nth}'s {} is {len} bytes, more than {MOST_PART}", part.word())
            }
            GrantsError::Character { nth, part, byte } => write!(
                f,
                "grant {nth}'s {} holds byte 0x{byte:02x}, which is no ASCII letter, digit, `_` or `-`",
                part.word()
            ),
            GrantsError::Twice { nth, first } => write!(f, "grant {nth} is the same pair as grant {first}"),
            GrantsError::NotText => f.write_str("the value is not UTF-8"),
        }
    }
}

impl core::error::Error for GrantsError {}

/// Whether `byte` may be in a kind or a name.
fn allowed(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-'
}

/// Checks one part of the `nth` grant.
fn check_part(nth: usize, part: Part, text: &[u8]) -> Result<(), GrantsError> {
    if text.is_empty() {
        return Err(GrantsError::Empty { nth, part });
    }
    if text.len() > MOST_PART {
        return Err(GrantsError::PartTooLong { nth, part, len: text.len() });
    }
    match text.iter().find(|&&byte| !allowed(byte)) {
        Some(&byte) => Err(GrantsError::Character { nth, part, byte }),
        None => Ok(()),
    }
}

/// A grants value read whole and checked: its pairs in the order given.
#[derive(Clone, Copy, Debug)]
pub struct Grants<'t> {
    text: &'t str,
    len: usize,
}

impl<'t> Grants<'t> {
    /// How many grants.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Each `(kind, name)`, in the order given.
    pub fn iter(&self) -> impl Iterator<Item = (&'t str, &'t str)> + '_ {
        // Parsing validated exactly one separator per pair.
        self.text.split(',').take(self.len).map_while(|pair| pair.split_once('='))
    }
}

/// Reads the launcher's `BLAZE_LAUNCH_GRANTS` value: the empty text is no grant; anything not of
/// the module's form is refused whole, naming the first grant that is not.
pub fn parse(value: &[u8]) -> Result<Grants<'_>, GrantsError> {
    if value.len() > MOST_BYTES {
        return Err(GrantsError::TooLong { len: value.len(), most: MOST_BYTES });
    }
    let Ok(text) = core::str::from_utf8(value) else { return Err(GrantsError::NotText) };
    let mut seen = [""; MOST_GRANTS];
    let mut len = 0;
    if !text.is_empty() {
        for (index, pair) in text.split(',').enumerate() {
            let nth = index + 1;
            if index >= MOST_GRANTS {
                return Err(GrantsError::TooMany { most: MOST_GRANTS });
            }
            let (kind, name) = pair.split_once('=').ok_or(GrantsError::NoEquals { nth })?;
            check_part(nth, Part::Kind, kind.as_bytes())?;
            check_part(nth, Part::Name, name.as_bytes())?;
            if let Some(first) = seen.iter().take(index).position(|&other| other == pair) {
                return Err(GrantsError::Twice { nth, first: first + 1 });
            }
            *seen.get_mut(index).ok_or(GrantsError::TooMany { most: MOST_GRANTS })? = pair;
            len = nth;
        }
    }
    Ok(Grants { text, len })
}

/// Writes `grants`, the host's `(kind, name)` pairs in the command line's order, as the value of
/// `BLAZE_LAUNCH_GRANTS`, into `out`: the text written, which [`parse`] reads back as the same
/// pairs. A pair not of the module's form is refused before anything is handed to the child.
pub fn format<'o>(grants: &[(&str, &str)], out: &'o mut [u8; MOST_BYTES]) -> Result<&'o str, GrantsError> {
    if grants.len() > MOST_GRANTS {
        return Err(GrantsError::TooMany { most: MOST_GRANTS });
    }
    let mut len = 0usize;
    for (index, &(kind, name)) in grants.iter().enumerate() {
        let nth = index + 1;
        check_part(nth, Part::Kind, kind.as_bytes())?;
        check_part(nth, Part::Name, name.as_bytes())?;
        if let Some(first) = grants.iter().take(index).position(|&seen| seen == (kind, name)) {
            return Err(GrantsError::Twice { nth, first: first + 1 });
        }
        let comma: &[u8] = if index == 0 { b"" } else { b"," };
        for bytes in [comma, kind.as_bytes(), b"=", name.as_bytes()] {
            // The grant and part limits bound the sum by MOST_BYTES.
            let end = len + bytes.len();
            let dst = out.get_mut(len..end).ok_or(GrantsError::TooLong { len: end, most: MOST_BYTES })?;
            dst.copy_from_slice(bytes);
            len = end;
        }
    }
    // Every byte written is a checked part's ASCII or a separator.
    let text = out.get(..len).ok_or(GrantsError::TooLong { len, most: MOST_BYTES })?;
    let Ok(value) = core::str::from_utf8(text) else { return Err(GrantsError::NotText) };
    Ok(value)
}
