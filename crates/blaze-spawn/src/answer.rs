//! `SpawnAnswer`: what the sandbox gave back for one request, as a canonical record (READINESS.md
//! 1a, S1; 1d's "outputs" row: files sorted by path, the read list sorted and once).

use core::cmp::Ordering;
use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::{Malformed, Put, RecordBytes, Take, guest_path_ok};

/// The answer record's layout word.
const LAYOUT: u64 = u64::from_le_bytes(*b"bzspawn1");

/// The digest's domain.
const DOMAIN: &str = "blaze v2 spawn answer 1";

/// How the program ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Status {
    Code(i32),
    Signal(u8),
}

/// One row of the read list: a file read (by content), a path looked for and absent, a folder
/// listed (by the digest of its sorted names).
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum Seen {
    Read { path: String, digest: ContentId },
    Miss { path: String },
    List { path: String, digest: ContentId },
}

impl Seen {
    pub(crate) fn with_path(&self, #[blaze::consumes] path: String) -> Self {
        match self {
            Self::Read { digest, .. } => Self::Read { path, digest: *digest },
            Self::Miss { .. } => Self::Miss { path },
            Self::List { digest, .. } => Self::List { path, digest: *digest },
        }
    }

    /// The guest path the row is about.
    pub fn path(&self) -> &str {
        match self {
            Seen::Read { path, .. } | Seen::Miss { path } | Seen::List { path, .. } => path.as_str(),
        }
    }

    /// The row's kind, its tag in the encoding and its second sort key.
    fn kind(&self) -> u8 {
        match self {
            Seen::Read { .. } => 1,
            Seen::Miss { .. } => 2,
            Seen::List { .. } => 3,
        }
    }

    fn order(&self, other: &Seen) -> Ordering {
        self.path().cmp(other.path()).then(self.kind().cmp(&other.kind()))
    }
}

impl fmt::Debug for Seen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read { path, digest } => f.debug_tuple("Read").field(&path.as_str()).field(digest).finish(),
            Self::Miss { path } => f.debug_tuple("Miss").field(&path.as_str()).finish(),
            Self::List { path, digest } => f.debug_tuple("List").field(&path.as_str()).field(digest).finish(),
        }
    }
}

impl DropWith<Alloc<'_>> for Seen {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::Read { path, .. } | Self::Miss { path } | Self::List { path, .. } => path.drop_with(alloc),
        }
    }
}

/// A file the program left in a writable folder: its bytes, or `None` when it removed it.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct Written {
    pub path: String,
    pub bytes: Option<Vec<u8>>,
}

impl fmt::Debug for Written {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Written").field("path", &self.path.as_str()).field("bytes", &self.bytes).finish()
    }
}

impl DropWith<Alloc<'_>> for Written {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.path.drop_with(alloc);
        if let Some(bytes) = self.bytes {
            bytes.drop_with(alloc);
        }
    }
}

/// The sandbox's answer to one request.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct SpawnAnswer {
    pub status: Status,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    /// Sorted by path, each path once.
    pub written: Vec<Written>,
    /// Sorted by (path, kind), each row once.
    pub seen: Vec<Seen>,
}

impl DropWith<Alloc<'_>> for SpawnAnswer {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.stdout.drop_with(alloc);
        self.stderr.drop_with(alloc);
        self.written.drop_with_alloc_elems(alloc);
        self.seen.drop_with_alloc_elems(alloc);
    }
}

/// Why an answer was not made. Each names the path it refused.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub enum AnswerError {
    /// Two written files have one path.
    WrittenTwice { path: String },
    /// Two read-list rows of one path and kind disagree (a file read as two contents).
    SeenTwice { path: String },
    /// A written file's path is not absolute, or holds `..` or a NUL.
    Path { path: String },
}

impl fmt::Display for AnswerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AnswerError::WrittenTwice { path } => {
                write!(f, "`{path}`: a spawn answer writes it twice (one result per path)", path = path.as_str())
            }
            AnswerError::SeenTwice { path } => {
                write!(f, "`{path}`: a spawn answer's read list gives two different results for it", path = path.as_str())
            }
            AnswerError::Path { path } => {
                write!(f, "`{path}`: a spawn answer's written file must be an absolute guest path without `..` or NUL", path = path.as_str())
            }
        }
    }
}

impl fmt::Debug for AnswerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl core::error::Error for AnswerError {}

impl DropWith<Alloc<'_>> for AnswerError {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::WrittenTwice { path } | Self::SeenTwice { path } | Self::Path { path } => path.drop_with(alloc),
        }
    }
}

fn strictly_sorted_written(written: &[Written]) -> bool {
    written.iter().zip(written.iter().skip(1)).all(|(a, b)| a.path < b.path)
}

fn strictly_sorted_seen(seen: &[Seen]) -> bool {
    seen.iter().zip(seen.iter().skip(1)).all(|(a, b)| a.order(b) == Ordering::Less)
}

impl SpawnAnswer {
    /// A canonical answer: `written` sorted by path (a path twice refused), `seen` sorted by
    /// (path, kind) with exact repeats removed (two rows of one path and kind that disagree
    /// refused).
    pub fn new(
        status: Status,
        #[blaze::consumes] stdout: Vec<u8>,
        #[blaze::consumes] stderr: Vec<u8>,
        #[blaze::consumes] written: Vec<Written>,
        #[blaze::consumes] seen: Vec<Seen>,
    ) -> Result<SpawnAnswer, AnswerError> using alloc: Alloc<'_> {
        let mut answer = LinearGuard::new(
            Self { status, stdout, stderr, written, seen },
            |value| value.drop_with(alloc),
        );
        let written = &mut answer.written;
        if let Some(file) = written.iter_mut().find(|file| !guest_path_ok(&file.path)) {
            let path = blaze_own::replace_linear(&mut file.path, String::new());
            return Err(AnswerError::Path { path });
        }
        written.sort_unstable_by(|a, b| a.path.cmp(&b.path));
        let mut files = written.iter_mut().peekable();
        while let Some(file) = files.next() {
            if files.peek().is_some_and(|next| file.path == next.path) {
                let path = blaze_own::replace_linear(&mut file.path, String::new());
                return Err(AnswerError::WrittenTwice { path });
            }
        }
        let seen = &mut answer.seen;
        seen.sort_unstable_by(|a, b| a.order(b));
        // Equal keys are adjacent. After removing exact repeats, any tie is a conflict.
        seen.dedup_with(|row| row.drop_with(alloc));
        let mut rows = seen.iter_mut().peekable();
        while let Some(row) = rows.next() {
            if rows.peek().is_some_and(|next| row.order(next) == Ordering::Equal) {
                let path = match row {
                    Seen::Read { path, .. } | Seen::Miss { path } | Seen::List { path, .. } => path,
                };
                return Err(AnswerError::SeenTwice { path: blaze_own::replace_linear(path, String::new()) });
            }
        }
        Ok(LinearGuard::dismiss(answer))
    }

    /// The one encoding: the layout word, then every field in declared order.
    pub fn encode(&self, out: &mut Vec<u8>) using alloc: Alloc<'_> {
        self.write_record(&mut (out, alloc));
    }

    pub(crate) fn write_record(&self, out: &mut impl RecordBytes) {
        Put::record(out, |put| {
            put.u64(LAYOUT);
            match self.status {
                Status::Code(code) => {
                    put.u8(1);
                    put.i32(code);
                }
                Status::Signal(signal) => {
                    put.u8(2);
                    put.u8(signal);
                }
            }
            put.bytes(&self.stdout, "stdout");
            put.bytes(&self.stderr, "stderr");
            put.count(self.written.len(), "written");
            for file in self.written.iter() {
                put.str(&file.path, "written");
                match &file.bytes {
                    None => put.u8(0),
                    Some(bytes) => {
                        put.u8(1);
                        put.bytes(bytes, "written");
                    }
                }
            }
            put.count(self.seen.len(), "seen");
            for row in self.seen.iter() {
                put.u8(row.kind());
                put.str(row.path(), "seen");
                match row {
                    Seen::Read { digest, .. } | Seen::List { digest, .. } => put.id(digest),
                    Seen::Miss { .. } => {}
                }
            }
        });
    }

    /// The answer in `bytes`, refused unless canonical.
    /// Each field is copied into the answer's allocator, so replay can release the input immediately.
    pub fn decode(bytes: &[u8]) -> Result<SpawnAnswer, Malformed> using alloc: Alloc<'_> {
        let mut take = Take::new(bytes);
        let layout = take.u64()?;
        if layout != LAYOUT {
            return Err(Malformed::Layout(layout));
        }
        let status = match take.u8()? {
            1 => Status::Code(take.i32()?),
            2 => Status::Signal(take.u8()?),
            0 | 3..=u8::MAX => return Err(Malformed::NotCanonical { field: "status" }),
        };
        let stdout = take.bytes()?;
        let stderr = take.bytes()?;
        let mut answer = LinearGuard::new(
            Self {
                status,
                stdout: Vec::new(),
                stderr: Vec::new(),
                written: Vec::new(),
                seen: Vec::new(),
            },
            |value| value.drop_with(alloc),
        );
        answer.stdout.try_extend_from_slice(stdout).map_err(Malformed::Allocation)?;
        answer.stderr.try_extend_from_slice(stderr).map_err(Malformed::Allocation)?;
        take.record_list(&mut answer.written, |take| with alloc = alloc {
            let path = take.str("written")?;
            let bytes = match take.u8()? {
                0 => None,
                1 => Some(take.bytes()?),
                2..=u8::MAX => return Err(Malformed::NotCanonical { field: "written" }),
            };
            let path = LinearGuard::new(
                String::try_from_str(path).map_err(Malformed::Allocation)?,
                |text| text.drop_with(alloc),
            );
            let bytes = match bytes {
                Some(data) => Some(Vec::try_from_slice(data).map_err(Malformed::Allocation)?),
                None => None,
            };
            Ok(Written { path: LinearGuard::dismiss(path), bytes })
        })?;
        take.record_list(&mut answer.seen, |take| with alloc = alloc {
            let kind = take.u8()?;
            let path = take.str("seen")?;
            match kind {
                1 => Ok(Seen::Read { digest: take.id()?, path: String::try_from_str(path).map_err(Malformed::Allocation)? }),
                2 => Ok(Seen::Miss { path: String::try_from_str(path).map_err(Malformed::Allocation)? }),
                3 => Ok(Seen::List { digest: take.id()?, path: String::try_from_str(path).map_err(Malformed::Allocation)? }),
                0 | 4..=u8::MAX => Err(Malformed::NotCanonical { field: "seen" }),
            }
        })?;
        take.end()?;
        if !strictly_sorted_written(&answer.written) {
            return Err(Malformed::Unsorted { field: "written" });
        }
        if !answer.written.iter().all(|file| guest_path_ok(&file.path)) {
            return Err(Malformed::NotCanonical { field: "written" });
        }
        if !strictly_sorted_seen(&answer.seen) {
            return Err(Malformed::Unsorted { field: "seen" });
        }
        Ok(LinearGuard::dismiss(answer))
    }

    /// The answer's digest: its encoding under the domain `"blaze v2 spawn answer 1"`.
    pub fn digest(&self, _alloc: Alloc<'_>) -> ContentId {
        let mut hash = Hasher::new(DOMAIN);
        self.write_record(&mut hash);
        hash.finish()
    }
}
