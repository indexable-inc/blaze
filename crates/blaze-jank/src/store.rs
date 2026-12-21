//! Verified local index and append-only feedback history.
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{self, Read as _, Seek as _, SeekFrom, Write as _},
    path::Path,
};

use crate::{
    features::{EMBED_DIM, MOTIF_DIM, MOTIF_NAMES},
    json::{Value, list, object, of, text, to_string},
    origin::Evidence,
    proc::{fnv1a_64, save_atomic_bytes, save_atomic_str},
    types::{
        DirEdge, DirEdgeKind, Index, InvariantSig, Rating, SheafDomain, SheafDomainKind,
        SheafMember, Slice, SliceKind,
    },
};

const MAGIC: &[u8; 8] = b"BZJK0003";
const CODE_MAGIC: &[u8; 8] = b"BZCD0001";
const HEADER_LEN: usize = 16;
const EVIDENCE_MAGIC: &[u8; 8] = b"BZEV0001";

// Counts, line numbers, list sizes, string lengths and edge endpoints use
// unsigned LEB128. Most motif counts and many string lengths fit in a byte.
fn number(out: &mut Vec<u8>, mut n: usize) {
    while n >= 128 {
        out.push(n.to_le_bytes()[0] | 128);
        n >>= 7;
    }
    out.push(n.to_le_bytes()[0]);
}

fn string(out: &mut Vec<u8>, s: &str) {
    number(out, s.len());
    out.extend_from_slice(s.as_bytes());
}

fn encode(index: &Index) -> Decoded<Vec<u8>> {
    let mut out = MAGIC.to_vec();
    out.extend_from_slice(&index.code_digest.to_le_bytes());
    out.extend_from_slice(&index.code_bytes_len.to_le_bytes());
    number(&mut out, index.slices.len());
    for s in &index.slices {
        out.push(match s.kind {
            SliceKind::Fn => 0,
            SliceKind::CoupledBundle => 1,
        });
        for value in [&s.id, &s.krate, &s.path, &s.module, &s.name] {
            string(&mut out, value);
        }
        number(
            &mut out,
            usize::try_from(s.code_offset).map_err(|_| "source offset overflow")?,
        );
        number(
            &mut out,
            usize::try_from(s.code_len).map_err(|_| "source length overflow")?,
        );
        number(
            &mut out,
            usize::try_from(s.code_lines).map_err(|_| "line count overflow")?,
        );
        number(&mut out, s.line_start);
        number(&mut out, s.line_end);
        number(&mut out, s.members.len());
        for member in &s.members {
            string(&mut out, member);
        }
        for &n in &s.counts {
            number(&mut out, usize::try_from(n).map_err(|_| "motif overflow")?);
        }
        for &v in &s.vector {
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
    number(&mut out, index.edges.len());
    for (a, b, kind) in &index.edges {
        number(&mut out, *a);
        number(&mut out, *b);
        string(&mut out, kind);
    }
    number(&mut out, index.seams.len());
    for &(a, b) in &index.seams {
        number(&mut out, a);
        number(&mut out, b);
    }
    number(&mut out, index.dir_edges.len());
    for edge in &index.dir_edges {
        number(&mut out, edge.src);
        number(&mut out, edge.dst);
        out.push(match edge.kind {
            DirEdgeKind::Call => 0,
            DirEdgeKind::WritesToRead => 1,
            DirEdgeKind::OwnsField => 2,
            DirEdgeKind::MatchesEnum => 3,
            DirEdgeKind::NearClone => 4,
        });
        out.extend_from_slice(&edge.weight.to_le_bytes());
    }
    number(&mut out, index.sheaf_domains.len());
    for domain in &index.sheaf_domains {
        out.push(match domain.kind {
            SheafDomainKind::Field => 0,
            SheafDomainKind::Enum => 1,
            SheafDomainKind::NearClone => 2,
        });
        string(&mut out, &domain.label);
        number(&mut out, domain.members.len());
        for member in &domain.members {
            number(&mut out, member.slice);
            out.push(member.sig.bits());
        }
    }
    let checksum = fnv1a_64(&out);
    out.extend_from_slice(&checksum.to_le_bytes());
    Ok(out)
}

pub fn save_index(dir: &Path, index: &Index, code_blob: &[u8]) -> Result<(), String> {
    if usize::try_from(index.code_bytes_len).ok() != Some(code_blob.len())
        || index.code_digest != fnv1a_64(code_blob)
    {
        return Err("source blob does not match index".into());
    }
    for slice in &index.slices {
        check_range(slice, index.code_bytes_len)?;
    }
    let bytes = encode(index)?;
    // Serialize publishers. Publish the index last. Readers spanning the two
    // atomic renames reject a mismatched generation by its header.
    fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    let guard = File::options()
        .create(true)
        .append(true)
        .open(dir.join("index.lock"))
        .map_err(|e| e.to_string())?;
    guard.lock().map_err(|e| e.to_string())?;
    crate::proc::save_atomic_parts(
        &dir.join("code.bin"),
        &[CODE_MAGIC, &index.code_digest.to_le_bytes(), code_blob],
    )?;
    save_atomic_bytes(&dir.join("index.bin"), &bytes)
}

pub struct CodeReader {
    file: File,
    len: u64,
}

impl CodeReader {
    pub fn open(dir: &Path, index: &Index) -> Result<Self, String> {
        let path = dir.join("code.bin");
        let err = |e: io::Error| format!("{}: {e}", path.display());
        let mut file = File::open(&path).map_err(err)?;
        let len = index.code_bytes_len;
        if len.checked_add(code_header_len()?) != Some(file.metadata().map_err(err)?.len()) {
            return Err("code.bin size mismatch, run index again".into());
        }
        let mut header = [0; HEADER_LEN];
        file.read_exact(&mut header).map_err(err)?;
        if &header[..8] != CODE_MAGIC || header[8..] != index.code_digest.to_le_bytes() {
            return Err("code.bin magic or digest mismatch, run index again".into());
        }
        Ok(Self { file, len })
    }

    pub fn read(&mut self, slice: &Slice) -> Result<String, String> {
        check_range(slice, self.len)?;
        let len = usize::try_from(slice.code_len).map_err(|_| "source length overflow")?;
        let offset = slice
            .code_offset
            .checked_add(code_header_len()?)
            .ok_or("source offset overflow")?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(len).map_err(|e| e.to_string())?;
        bytes.resize(len, 0);
        self.file
            .seek(SeekFrom::Start(offset))
            .and_then(|_| self.file.read_exact(&mut bytes))
            .map_err(|e| format!("code.bin: {e}"))?;
        String::from_utf8(bytes).map_err(|e| format!("code.bin: {e}"))
    }
}

fn code_header_len() -> Decoded<u64> {
    u64::try_from(HEADER_LEN).map_err(|_| "header length overflow")
}

pub(crate) fn source_text(blob: &[u8], offset: u64, len: u32) -> Decoded<&str> {
    let start = usize::try_from(offset).map_err(|_| "source offset overflow")?;
    let len = usize::try_from(len).map_err(|_| "source length overflow")?;
    let end = start.checked_add(len).ok_or("source range overflow")?;
    let bytes = blob
        .get(start..end)
        .ok_or("source range outside code.bin")?;
    std::str::from_utf8(bytes).map_err(|_| "invalid UTF-8 in source range")
}

fn check_range(slice: &Slice, len: u64) -> Decoded<()> {
    if slice.code_offset > len || u64::from(slice.code_len) > len - slice.code_offset {
        return Err("source range outside code.bin");
    }
    Ok(())
}

struct Reader<'a>(&'a [u8]);
type Decoded<T> = Result<T, &'static str>;

// Widen before squaring. Even finite f32 coordinates can overflow dot
// products, and very small nonzero coordinates can square to zero in f32.
fn validate_embedding(vector: &[f32; EMBED_DIM]) -> Decoded<()> {
    let squared = vector.iter().map(|&x| f64::from(x).powi(2)).sum::<f64>();
    // Allow for rounding over all coordinates during f32 normalization.
    let tolerance = crate::targets::count_score(EMBED_DIM) * f64::from(f32::EPSILON);
    if squared == 0.0 || (squared - 1.0).abs() <= tolerance {
        Ok(())
    } else {
        Err("expected a finite unit or zero embedding")
    }
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Decoded<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(n).ok_or("truncated payload")?;
        self.0 = rest;
        Ok(head)
    }

    fn byte(&mut self) -> Decoded<u8> {
        let (&first, rest) = self.0.split_first().ok_or("truncated payload")?;
        self.0 = rest;
        Ok(first)
    }

    fn fixed_u64(&mut self) -> Decoded<u64> {
        let bytes = self.take(8)?.try_into().map_err(|_| "invalid u64 field")?;
        Ok(u64::from_le_bytes(bytes))
    }

    fn number(&mut self) -> Decoded<usize> {
        let first = self.byte()?;
        if first < 128 {
            return Ok(usize::from(first));
        }
        let mut n = usize::from(first & 127);
        for shift in (7..usize::BITS).step_by(7) {
            let b = self.byte()?;
            let low = usize::from(b & 127);
            if low > usize::MAX >> shift {
                return Err("integer overflow");
            }
            n |= low << shift;
            if b < 128 {
                if low == 0 {
                    return Err("noncanonical integer");
                }
                return Ok(n);
            }
        }
        Err("unterminated integer")
    }

    fn string(&mut self) -> Decoded<String> {
        let len = self.number()?;
        std::str::from_utf8(self.take(len)?)
            .map(str::to_owned)
            .map_err(|_| "invalid UTF-8")
    }

    fn count(&mut self, min_item_bytes: usize) -> Decoded<usize> {
        let count = self.number()?;
        if count > self.0.len() / min_item_bytes {
            return Err("list exceeds remaining payload");
        }
        Ok(count)
    }

    fn pair(&mut self, size: usize) -> Decoded<(usize, usize)> {
        let pair = (self.number()?, self.number()?);
        if pair.0 >= size || pair.1 >= size {
            return Err("edge endpoint out of range");
        }
        Ok(pair)
    }

    fn directed_edge(&mut self, size: usize) -> Decoded<DirEdge> {
        let (src, dst) = self.pair(size)?;
        let kind = match self.byte()? {
            0 => DirEdgeKind::Call,
            1 => DirEdgeKind::WritesToRead,
            2 => DirEdgeKind::OwnsField,
            3 => DirEdgeKind::MatchesEnum,
            4 => DirEdgeKind::NearClone,
            5..=255 => return Err("unknown directed edge kind"),
        };
        let weight = f32::from_le_bytes(self.take(4)?.try_into().map_err(|_| "invalid weight")?);
        if !weight.is_finite() || weight <= 0.0 {
            return Err("expected finite positive edge weight");
        }
        Ok(DirEdge {
            src,
            dst,
            kind,
            weight,
        })
    }

    fn domain(&mut self, size: usize) -> Decoded<SheafDomain> {
        let kind = match self.byte()? {
            0 => SheafDomainKind::Field,
            1 => SheafDomainKind::Enum,
            2 => SheafDomainKind::NearClone,
            3..=255 => return Err("unknown sheaf domain kind"),
        };
        let label = self.string()?;
        let count = self.count(2)?;
        if count < 2 || count > size {
            return Err("invalid shared domain size");
        }
        let mut members = Vec::new();
        let mut seen = BTreeSet::new();
        for _ in 0..count {
            let slice = self.number()?;
            if slice >= size || !seen.insert(slice) {
                return Err("invalid sheaf member");
            }
            let bits = self.byte()?;
            if bits & 0xf0 != 0 {
                return Err("invalid invariant signature");
            }
            let sig = InvariantSig {
                writes_flag: bits & 1 != 0,
                resets_on_err: bits & 2 != 0,
                holds_lock: bits & 4 != 0,
                exhaustive_enum_arms: bits & 8 != 0,
            };
            members.push(SheafMember { slice, sig });
        }
        Ok(SheafDomain {
            kind,
            label,
            members,
        })
    }

    fn slice(&mut self) -> Decoded<Slice> {
        let kind = match self.byte()? {
            0 => SliceKind::Fn,
            1 => SliceKind::CoupledBundle,
            2..=255 => return Err("unknown slice kind"),
        };
        let id = self.string()?;
        let krate = self.string()?;
        let path = self.string()?;
        let module = self.string()?;
        let name = self.string()?;
        let code_offset = u64::try_from(self.number()?).map_err(|_| "source offset overflow")?;
        let code_len = u32::try_from(self.number()?).map_err(|_| "source length overflow")?;
        let code_lines = u32::try_from(self.number()?).map_err(|_| "line count overflow")?;
        if code_lines > code_len {
            return Err("invalid source line count");
        }
        let line_start = self.number()?;
        let line_end = self.number()?;
        if line_start == 0 || line_end < line_start {
            return Err("invalid line range");
        }
        let mut members = Vec::new();
        for _ in 0..self.count(1)? {
            members.push(self.string()?);
        }
        let mut counts = [0; MOTIF_DIM];
        for count in &mut counts {
            *count = u32::try_from(self.number()?).map_err(|_| "motif overflow")?;
        }
        let raw = self.take(EMBED_DIM * 4)?;
        let mut vector = [0.0; EMBED_DIM];
        for (v, chunk) in vector.iter_mut().zip(raw.chunks_exact(4)) {
            *v = f32::from_le_bytes(chunk.try_into().map_err(|_| "invalid coordinate")?);
        }
        validate_embedding(&vector)?;
        Ok(Slice {
            id,
            kind,
            krate,
            path,
            module,
            name,
            line_start,
            line_end,
            code_offset,
            code_len,
            code_lines,
            members,
            counts,
            vector,
        })
    }
}

fn decode_with_digest(bytes: &[u8]) -> Decoded<(Index, u64)> {
    if bytes.len() < MAGIC.len() + 8 {
        return Err("truncated header or checksum");
    }
    let (data, checksum) = bytes.split_at(bytes.len() - 8);
    if !data.starts_with(MAGIC) {
        return Err("wrong magic or version");
    }
    let digest = fnv1a_64(data);
    if checksum != digest.to_le_bytes().as_slice() {
        return Err("checksum mismatch");
    }
    let mut reader = Reader(&data[MAGIC.len()..]);
    let mut index = Index {
        code_digest: reader.fixed_u64()?,
        code_bytes_len: reader.fixed_u64()?,
        ..Index::default()
    };
    // Never reserve based on an untrusted list count.
    let size = reader.count(12 + MOTIF_DIM + EMBED_DIM * 4)?;
    for _ in 0..size {
        let slice = reader.slice()?;
        check_range(&slice, index.code_bytes_len)?;
        index.slices.push(slice);
    }
    for _ in 0..reader.count(3)? {
        let (a, b) = reader.pair(size)?;
        index.edges.push((a, b, reader.string()?));
    }
    for _ in 0..reader.count(2)? {
        index.seams.push(reader.pair(size)?);
    }
    for _ in 0..reader.count(7)? {
        index.dir_edges.push(reader.directed_edge(size)?);
    }
    // Kind, label length, member count and at least two (slice, bits) pairs.
    for _ in 0..reader.count(7)? {
        index.sheaf_domains.push(reader.domain(size)?);
    }
    if !reader.0.is_empty() {
        return Err("trailing bytes");
    }
    Ok((index, digest))
}

#[cfg(test)]
fn decode(bytes: &[u8]) -> Decoded<Index> {
    decode_with_digest(bytes).map(|(index, _)| index)
}

pub fn load_index_with_digest(dir: &Path) -> Result<(Index, u64), String> {
    let path = dir.join("index.bin");
    let bytes = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    decode_with_digest(&bytes).map_err(|e| format!("{}: {e}, run index again", path.display()))
}

pub fn load_index(dir: &Path) -> Result<Index, String> {
    load_index_with_digest(dir).map(|(index, _)| index)
}

fn encode_evidence(index_digest: u64, ledger_digest: u64, ev: &Evidence) -> Decoded<Vec<u8>> {
    let len = ev.mass.len();
    let size = len
        .checked_mul(9)
        .and_then(|n| n.checked_add(40))
        .ok_or("evidence size overflow")?;
    let count = u64::try_from(len).map_err(|_| "evidence count overflow")?;
    let mut out = Vec::new();
    out.try_reserve_exact(size)
        .map_err(|_| "evidence too large")?;
    out.extend_from_slice(EVIDENCE_MAGIC);
    out.extend_from_slice(&index_digest.to_le_bytes());
    out.extend_from_slice(&ledger_digest.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    for (&m, &r) in ev.mass.iter().zip(&ev.risky) {
        out.extend_from_slice(&m.to_le_bytes());
        out.push(u8::from(r));
    }
    let checksum = fnv1a_64(&out);
    out.extend_from_slice(&checksum.to_le_bytes());
    Ok(out)
}

fn decode_evidence(
    bytes: &[u8],
    index_digest: u64,
    ledger_digest: u64,
    expected_len: usize,
) -> Option<Evidence> {
    let header_len: usize = 8 + 8 + 8 + 8;
    let total_len = header_len
        .checked_add(expected_len.checked_mul(9)?)?
        .checked_add(8)?;
    if bytes.len() != total_len {
        return None;
    }
    let (data, checksum) = bytes.split_at(bytes.len() - 8);
    if !data.starts_with(EVIDENCE_MAGIC) || checksum != fnv1a_64(data).to_le_bytes().as_slice() {
        return None;
    }
    let mut reader = Reader(data.get(EVIDENCE_MAGIC.len()..)?);
    if reader.fixed_u64().ok()? != index_digest
        || reader.fixed_u64().ok()? != ledger_digest
        || reader.fixed_u64().ok()? != u64::try_from(expected_len).ok()?
    {
        return None;
    }
    let mut mass = Vec::with_capacity(expected_len);
    let mut risky = Vec::with_capacity(expected_len);
    // compute_evidence adds at most one label, half a posterior point
    // and a quarter of log(1 + fixes). Reject impossible cached values
    // before a downstream sum over many slices can overflow.
    let max_mass = 1.5 + 0.25 * f64::from(usize::BITS) * std::f64::consts::LN_2;
    for _ in 0..expected_len {
        let m = f64::from_bits(reader.fixed_u64().ok()?);
        let r = reader.byte().ok()?;
        if !(0.0..=max_mass).contains(&m) || r > 1 {
            return None;
        }
        mass.push(m);
        risky.push(r == 1);
    }
    Some(Evidence { mass, risky })
}

pub fn load_evidence(
    dir: &Path,
    index_digest: u64,
    ledger_digest: u64,
    expected_len: usize,
) -> Option<Evidence> {
    let bytes = fs::read(dir.join("evidence.bin")).ok()?;
    decode_evidence(&bytes, index_digest, ledger_digest, expected_len)
}

pub fn save_evidence(
    dir: &Path,
    index_digest: u64,
    ledger_digest: u64,
    ev: &Evidence,
) -> Result<(), String> {
    if ev.mass.len() != ev.risky.len() {
        return Err("evidence length mismatch".into());
    }
    save_atomic_bytes(
        &dir.join("evidence.bin"),
        &encode_evidence(index_digest, ledger_digest, ev)?,
    )
}

fn escape(value: &str) -> String {
    value
        .replace('\\', "\\\\")
        .replace('\t', "\\t")
        .replace('\n', "\\n")
        .replace('\r', "\\r")
}

fn unescape(value: &str) -> Decoded<String> {
    let mut out = String::with_capacity(value.len());
    let mut chars = value.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
        } else {
            let escaped = chars.next().ok_or("missing escape")?;
            out.push(match escaped {
                't' => '\t',
                'n' => '\n',
                'r' => '\r',
                '\\' => '\\',
                _invalid => return Err("bad escape"),
            });
        }
    }
    Ok(out)
}

fn verdict(bug: bool) -> &'static str {
    if bug { "bug" } else { "not_bug" }
}

fn tab_line(r: &Rating) -> String {
    let mut line = [
        escape(&r.id),
        verdict(r.bug).to_owned(),
        escape(&r.class),
        escape(&r.note),
        escape(&r.source),
        escape(&r.time),
    ]
    .join("\t");
    line.push('\t');
    const DIGITS: &[u8] = b"0123456789abcdef";
    for v in &r.vector {
        for byte in v.to_bits().to_be_bytes() {
            line.push(char::from(DIGITS[usize::from(byte >> 4)]));
            line.push(char::from(DIGITS[usize::from(byte & 15)]));
        }
    }
    line.push('\n');
    line
}

fn rating(line: &str) -> Decoded<Rating> {
    let mut fields = line.split('\t');
    let mut next = || fields.next().ok_or("missing column");
    let id = unescape(next()?)?;
    let label = next()?;
    if label != "bug" && label != "not_bug" {
        return Err("invalid verdict");
    }
    let class = unescape(next()?)?;
    let note = unescape(next()?)?;
    let source = unescape(next()?)?;
    let time = unescape(next()?)?;
    let hex = next()?;
    if fields.next().is_some()
        || hex.len() != EMBED_DIM * 8
        || !hex.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return Err("bad vector column");
    }
    let mut vector = [0.0; EMBED_DIM];
    for (i, value) in vector.iter_mut().enumerate() {
        let word = &hex[i * 8..i * 8 + 8];
        let bits = u32::from_str_radix(word, 16).map_err(|_| "invalid hex")?;
        *value = f32::from_bits(bits);
    }
    validate_embedding(&vector)?;
    Ok(Rating {
        id,
        bug: label == "bug",
        class,
        note,
        source,
        time,
        vector,
    })
}

fn message(role: &str, content: &str) -> Value {
    object([("role", text(role)), ("content", text(content))])
}

fn example(s: &Slice, r: &Rating, code: &str) -> String {
    let system = message(
        "system",
        "Review Rust or Blaze code. Return JSON with verdict (bug or not_bug), class and reason.",
    );
    let user = message(
        "user",
        &format!("{}:{}-{}\n{}", s.path, s.line_start, s.line_end, code),
    );
    let answer = |bug, class: &str, note: &str| {
        let response = object([
            ("verdict", text(verdict(bug))),
            ("class", text(class)),
            ("reason", text(note)),
        ]);
        message("assistant", &to_string(&response))
    };
    let chosen = answer(r.bug, &r.class, &r.note);
    // DPO contrasts the label with its explicit opposite. The rejected
    // response is synthetic; never attribute it to the reviewer.
    let rejected = answer(!r.bug, "", "");
    let motifs = MOTIF_NAMES
        .iter()
        .zip(&s.counts)
        .filter(|(_, n)| **n > 0)
        .map(|(&name, n)| (name, of(n)));
    let metadata = object([
        ("slice_id", text(&r.id)),
        ("crate", text(&s.krate)),
        ("path", text(&s.path)),
        ("module", text(&s.module)),
        ("name", text(&s.name)),
        ("line_start", of(&s.line_start)),
        ("line_end", of(&s.line_end)),
        ("members", list(s.members.iter().map(|id| text(id)))),
        ("motifs", object(motifs)),
        ("verdict", text(verdict(r.bug))),
        ("class", text(&r.class)),
        ("source", text(&r.source)),
        ("time", text(&r.time)),
        ("synthetic_rejection", Value::Bool(true)),
    ]);
    to_string(&object([
        (
            "messages",
            list([system.clone(), user.clone(), chosen.clone()]),
        ),
        ("prompt", list([system, user])),
        ("chosen", list([chosen])),
        ("rejected", list([rejected])),
        ("metadata", metadata),
    ]))
}

const LOGS: [&str; 2] = ["ledger.tab", "dataset.jsonl"];
const PENDING: &str = "feedback.pending";

// Keep a pair of append offsets until both logs are synced. After an
// interrupted batch the next reader or writer first rolls both logs back.
fn lock(dir: &Path) -> io::Result<File> {
    fs::create_dir_all(dir)?;
    let file = File::options()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .open(dir.join("feedback.lock"))?;
    file.lock()?;
    let pending = dir.join(PENDING);
    if pending.try_exists()? {
        let offsets = fs::read_to_string(&pending)?;
        let lengths = offsets
            .split_whitespace()
            .map(str::parse::<u64>)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        if lengths.len() != LOGS.len() {
            return Err(io::Error::other("invalid feedback recovery record"));
        }
        let mut logs = Vec::new();
        for (name, len) in LOGS.into_iter().zip(lengths) {
            let log = File::options().write(true).open(dir.join(name))?;
            if log.metadata()?.len() < len {
                return Err(io::Error::other("feedback history truncated"));
            }
            logs.push((log, len));
        }
        for (log, len) in logs {
            log.set_len(len)?;
            log.sync_all()?;
        }
        fs::remove_file(pending)?;
        #[cfg(unix)]
        File::open(dir)?.sync_all()?;
    }
    Ok(file)
}

fn current(dir: &Path) -> Result<Vec<Rating>, String> {
    let path = dir.join(LOGS[0]);
    let content = match fs::read_to_string(&path) {
        Ok(s) => s,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    if !content.is_empty() && !content.ends_with('\n') {
        return Err("truncated ledger.tab".into());
    }
    // Later manual corrections supersede older ratings in the learning set.
    let mut latest = BTreeMap::new();
    for (i, line) in content.lines().enumerate() {
        let row = rating(line).map_err(|e| format!("ledger.tab line {}: {e}", i + 1))?;
        latest.insert(row.id.clone(), row);
    }
    Ok(latest.into_values().collect())
}

pub fn ledger_fingerprint(dir: &Path) -> Result<u64, String> {
    let _guard = lock(dir).map_err(|e| format!("opening feedback: {e}"))?;
    let path = dir.join(LOGS[0]);
    let bytes = match fs::read(&path) {
        Ok(b) => b,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(0),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let mut hash = fnv1a_64(b"BZLD0001");
    hash ^= u64::try_from(bytes.len()).map_err(|_| "ledger size overflow")?;
    hash = hash.wrapping_mul(0x0100_0000_01b3);
    hash ^= fnv1a_64(&bytes);
    hash = hash.wrapping_mul(0x0100_0000_01b3);
    Ok(hash | 1)
}

pub fn ledger(dir: &Path) -> Result<Vec<Rating>, String> {
    let _guard = lock(dir).map_err(|e| format!("opening feedback: {e}"))?;
    current(dir)
}

// Git examples carry old-side source at ingestion. Manual ratings only
// append to the ledger until export. Per-ID counts preserve corrections
// and make repeated exports idempotent even across index revisions.
pub fn export_dataset(dir: &Path, index: &Index) -> Result<(usize, usize), String> {
    let _guard = lock(dir).map_err(|e| format!("opening feedback: {e}"))?;
    let read = |name: &str| match fs::read_to_string(dir.join(name)) {
        Ok(s) if s.is_empty() || s.ends_with('\n') => Ok(s),
        Ok(_) => Err(format!("truncated {name}")),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(String::new()),
        Err(e) => Err(format!("{name}: {e}")),
    };
    let mut data = read(LOGS[1])?;
    let mut existing = BTreeMap::new();
    for line in data.lines() {
        let value = crate::json::parse(line)?;
        let id = value
            .get("metadata")
            .and_then(|m| m.get("slice_id"))
            .and_then(Value::as_str)
            .ok_or("missing dataset slice_id")?;
        *existing.entry(id.to_owned()).or_insert(0usize) += 1;
    }
    let mut reader = CodeReader::open(dir, index)?;
    let slices: BTreeMap<_, _> = index.slices.iter().map(|s| (s.id.as_str(), s)).collect();
    let mut written = 0usize;
    let mut skipped = 0usize;
    for line in read(LOGS[0])?.lines() {
        let row = rating(line)?;
        if let Some(count) = existing.get_mut(&row.id) {
            if *count > 0 {
                *count -= 1;
                continue;
            }
        }
        let Some(slice) = slices.get(row.id.as_str()) else {
            skipped += 1;
            continue;
        };
        data.push_str(&example(slice, &row, &reader.read(slice)?));
        data.push('\n');
        written += 1;
    }
    if written > 0 {
        save_atomic_str(&dir.join(LOGS[1]), &data)?;
    }
    Ok((written, skipped))
}

pub fn record(dir: &Path, rows: &[(&Slice, &Rating, Option<&str>)]) -> Result<usize, String> {
    let err = |e: io::Error| format!("writing feedback in {}: {e}", dir.display());
    let _guard = lock(dir).map_err(err)?;
    let mut seen: BTreeSet<_> = current(dir)?.into_iter().map(|r| r.id).collect();
    let mut fresh = Vec::new();
    for &(slice, row, code) in rows {
        if !seen.insert(row.id.clone()) && row.source.starts_with("git:") {
            continue;
        }
        fresh.push((slice, row, code));
    }
    if fresh.is_empty() {
        return Ok(0);
    }
    let open = |name: &str| {
        File::options()
            .create(true)
            .read(true)
            .append(true)
            .open(dir.join(name))
    };
    let mut tab = open(LOGS[0]).map_err(err)?;
    let mut dataset = open(LOGS[1]).map_err(err)?;
    let tab_len = tab.metadata().map_err(err)?.len();
    let dataset_len = dataset.metadata().map_err(err)?.len();
    if tab_len == 0 && dataset_len != 0 {
        return Err("ledger.tab and dataset.jsonl disagree on empty history".into());
    }
    // Never concatenate the next JSON value onto a partial record.
    if dataset_len != 0 {
        dataset.seek(SeekFrom::End(-1)).map_err(err)?;
        let mut last = [0];
        dataset.read_exact(&mut last).map_err(err)?;
        if last != [b'\n'] {
            return Err("truncated dataset.jsonl".into());
        }
    }
    let pending = dir.join(PENDING);
    let offsets = format!("{tab_len} {dataset_len}\n");
    save_atomic_str(&pending, &offsets)?;
    // Persist the journal rename before any writes, and its removal before
    // acknowledging the batch. Syncing the file alone misses both operations.
    #[cfg(unix)]
    let directory = File::open(dir).map_err(err)?;
    #[cfg(unix)]
    directory.sync_all().map_err(err)?;
    for &(slice, row, code) in &fresh {
        tab.write_all(tab_line(row).as_bytes()).map_err(err)?;
        if let Some(code) = code {
            writeln!(dataset, "{}", example(slice, row, code)).map_err(err)?;
        }
    }
    tab.sync_all().map_err(err)?;
    dataset.sync_all().map_err(err)?;
    fs::remove_file(pending).map_err(err)?;
    #[cfg(unix)]
    directory.sync_all().map_err(err)?;
    Ok(fresh.len())
}

#[cfg(test)]
mod tests {
    use super::{
        Decoded, DirEdge, DirEdgeKind, EMBED_DIM, Evidence, Index, InvariantSig, MAGIC, MOTIF_DIM,
        Rating, Reader, SheafDomain, SheafDomainKind, SheafMember, Slice, SliceKind, decode,
        decode_evidence, encode, encode_evidence, example, fnv1a_64, number, rating, source_text,
        tab_line, validate_embedding,
    };

    #[test]
    fn integer_boundaries() -> Decoded<()> {
        for n in [0, 127, 128, 16383, 16384, usize::MAX] {
            let mut bytes = Vec::new();
            number(&mut bytes, n);
            let mut reader = Reader(&bytes);
            assert_eq!(reader.number()?, n);
            assert!(reader.0.is_empty());
        }
        assert!(Reader(&[128]).number().is_err());
        assert!(Reader(&[128, 0]).number().is_err());
        assert!(Reader(&[255; 10]).number().is_err());
        Ok(())
    }

    #[test]
    fn directed_record_boundaries() {
        assert!(Reader(&[0, 0, 5, 0, 0, 128, 63]).directed_edge(1).is_err());
        assert!(Reader(&[1, 0, 0, 0, 0, 128, 63]).directed_edge(1).is_err());
        assert!(Reader(&[0, 0, 0, 0, 0, 128]).directed_edge(1).is_err());
        assert!(Reader(&[3, 0, 2, 0, 0, 1, 0]).domain(2).is_err());
        assert!(Reader(&[0, 0, 1, 0, 0]).domain(2).is_err());
        assert!(Reader(&[0, 0, 2, 0, 0, 0, 1]).domain(2).is_err());
        assert!(Reader(&[0, 0, 2, 0, 0, 1]).domain(2).is_err());
    }

    #[test]
    fn invalid_source_ranges_and_truncated_headers_are_errors() -> Decoded<()> {
        let blob = "αβ".as_bytes();
        assert_eq!(source_text(blob, 2, 2)?, "β");
        assert!(source_text(blob, 1, 2).is_err());
        assert!(source_text(blob, 4, 1).is_err());
        assert!(source_text(blob, u64::MAX, u32::MAX).is_err());
        for n in 0..16 {
            let mut bytes = MAGIC.to_vec();
            bytes.resize(MAGIC.len() + n, 0);
            let digest = fnv1a_64(&bytes);
            bytes.extend_from_slice(&digest.to_le_bytes());
            assert!(matches!(decode(&bytes), Err("truncated payload")));
        }
        assert!(decode_evidence(&[], 0, 0, usize::MAX).is_none());
        let impossible = Evidence {
            mass: vec![f64::MAX],
            risky: vec![true],
        };
        let bytes = encode_evidence(1, 2, &impossible)?;
        assert!(decode_evidence(&bytes, 1, 2, 1).is_none());
        Ok(())
    }

    #[test]
    fn evidence_cache_round_trips_and_invalidates_on_digest_or_corruption() -> Decoded<()> {
        let ev = Evidence {
            mass: vec![0.0, 1.25, 0.42],
            risky: vec![false, true, false],
        };
        let mut bytes = encode_evidence(0x1111, 0x2222, &ev)?;
        let decoded = decode_evidence(&bytes, 0x1111, 0x2222, 3).ok_or("valid cache")?;
        assert_eq!(decoded.mass, ev.mass);
        assert_eq!(decoded.risky, ev.risky);
        assert!(decode_evidence(&bytes, 0x1112, 0x2222, 3).is_none());
        assert!(decode_evidence(&bytes, 0x1111, 0x2223, 3).is_none());
        assert!(decode_evidence(&bytes, 0x1111, 0x2222, 2).is_none());
        let last = bytes.len() - 1;
        bytes[last] ^= 1;
        assert!(decode_evidence(&bytes, 0x1111, 0x2222, 3).is_none());
        Ok(())
    }

    #[test]
    fn index_and_feedback_round_trip() -> Decoded<()> {
        let tricky = "λ\t\r\n\\n\"\\";
        let mut row = Rating {
            id: tricky.into(),
            bug: true,
            class: tricky.into(),
            note: tricky.into(),
            source: tricky.into(),
            time: tricky.into(),
            vector: [0.0; EMBED_DIM],
        };
        validate_embedding(&row.vector)?;
        row.vector[0] = -1.0;
        let mut index = Index {
            code_bytes_len: u64::try_from(tricky.len()).map_err(|_| "size")?,
            slices: vec![Slice {
                id: row.id.clone(),
                kind: SliceKind::Fn,
                krate: "a".into(),
                path: "a.rs".into(),
                module: String::new(),
                name: "sample".into(),
                line_start: 1,
                line_end: 128,
                code_offset: 0,
                code_len: u32::try_from(tricky.len()).map_err(|_| "length")?,
                code_lines: u32::try_from(tricky.lines().count()).map_err(|_| "lines")?,
                members: Vec::new(),
                counts: [u32::MAX; MOTIF_DIM],
                vector: row.vector,
            }],
            ..Index::default()
        };
        let bytes = encode(&index)?;
        // Four zero list counts and the checksum follow the vector.
        let at = bytes.len() - 12 - EMBED_DIM * 4;
        assert_eq!(&bytes[at..at + 4], &(-1.0f32).to_le_bytes());
        let loaded = decode(&bytes)?;
        assert_eq!(loaded.slices[0].vector, row.vector);
        assert_eq!(encode(&loaded)?, bytes);
        let line = tab_line(&row);
        assert_eq!(line.lines().count(), 1);
        assert_eq!(tab_line(&rating(line.trim_end())?), line);
        let data = example(&loaded.slices[0], &row, tricky);
        assert_eq!(data.lines().count(), 1);
        assert!(crate::json::parse(&data).is_ok());

        for offset in [1, u64::MAX] {
            index.slices[0].code_offset = offset;
            assert!(matches!(
                decode(&encode(&index)?),
                Err("source range outside code.bin")
            ));
        }
        index.slices[0].code_offset = 0;
        index.seams.push((0, 1));
        assert!(decode(&encode(&index)?).is_err());
        index.seams.clear();
        let mut second = index.slices[0].clone();
        second.id = "second".into();
        index.slices.push(second);
        index.dir_edges.push(DirEdge {
            src: 1,
            dst: 0,
            kind: DirEdgeKind::WritesToRead,
            weight: 1.5,
        });
        let sig = InvariantSig {
            writes_flag: true,
            resets_on_err: false,
            holds_lock: false,
            exhaustive_enum_arms: true,
        };
        index.sheaf_domains.push(SheafDomain {
            kind: SheafDomainKind::Field,
            label: tricky.into(),
            members: vec![
                SheafMember { slice: 0, sig },
                SheafMember {
                    slice: 1,
                    sig: InvariantSig {
                        resets_on_err: true,
                        holds_lock: true,
                        ..sig
                    },
                },
            ],
        });
        let mut bytes = encode(&index)?;
        let loaded = decode(&bytes)?;
        assert_eq!(loaded.dir_edges, index.dir_edges);
        assert_eq!(loaded.sheaf_domains, index.sheaf_domains);
        assert_eq!(encode(&loaded)?, bytes);
        let checksum_start = bytes.len() - 8;
        bytes[checksum_start - 1] |= 0x10;
        assert!(matches!(decode(&bytes), Err("checksum mismatch")));
        let checksum = fnv1a_64(&bytes[..checksum_start]);
        bytes[checksum_start..].copy_from_slice(&checksum.to_le_bytes());
        assert!(matches!(decode(&bytes), Err("invalid invariant signature")));
        index.sheaf_domains[0].members[1].slice = 2;
        assert!(decode(&encode(&index)?).is_err());
        index.sheaf_domains.clear();
        index.dir_edges[0].dst = 2;
        assert!(decode(&encode(&index)?).is_err());
        index.dir_edges[0].dst = 0;
        for weight in [0.0, -1.0, f32::NAN, f32::INFINITY] {
            index.dir_edges[0].weight = weight;
            assert!(decode(&encode(&index)?).is_err());
        }
        index.dir_edges.clear();
        for invalid in [f32::MAX, f32::NAN, f32::INFINITY, f32::MIN_POSITIVE] {
            row.vector[0] = invalid;
            index.slices[0].vector = row.vector;
            assert!(decode(&encode(&index)?).is_err());
            assert!(rating(tab_line(&row).trim_end()).is_err());
        }
        Ok(())
    }
}
