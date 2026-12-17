//! A large JSON corpus through serde_json and simd-json and back: generated records into
//! typed structs, and every `.json` file under the directories named, as untyped values.

use std::{collections::BTreeMap, path::Path};

use serde::{Deserialize, Serialize};
use serde_json::Value;

type Fallible<T> = Result<T, Box<dyn std::error::Error>>;

#[derive(Serialize, Deserialize, PartialEq, Debug, Clone)]
struct Record {
    id: u64,
    name: String,
    tags: Vec<String>,
    score: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    parent: Option<u64>,
    kind: Kind,
    attributes: BTreeMap<String, Attribute>,
    #[serde(rename = "nested-points")]
    points: Vec<(i32, i32)>,
}

#[derive(Serialize, Deserialize, PartialEq, Debug, Clone)]
#[serde(tag = "type", rename_all = "snake_case")]
enum Kind {
    Plain,
    Weighted { weight: f32 },
    Linked { to: Vec<u64>, label: Option<String> },
}

#[derive(Serialize, Deserialize, PartialEq, Debug, Clone)]
#[serde(untagged)]
enum Attribute {
    Flag(bool),
    Count(i64),
    Ratio(f64),
    Text(String),
    Many(Vec<Attribute>),
}

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let [a, b, c, d, ..] = self.0.to_be_bytes();
        u32::from_be_bytes([a, b, c, d]) >> 1
    }

    fn word(&mut self) -> Fallible<String> {
        const PARTS: &[&str] = &["ka", "to", "\u{e9}", "mi", "\"q\"", "ru", "\\n", "\u{1f980}", "zo", "\t"];
        let mut word = String::new();
        for _ in 0..2 + self.next() % 4 {
            let index = usize::try_from(self.next())? % PARTS.len();
            word.push_str(PARTS.get(index).copied().ok_or("missing word part")?);
        }
        Ok(word)
    }

    fn attribute(&mut self, depth: u32) -> Fallible<Attribute> {
        Ok(match self.next() % if depth > 2 { 4 } else { 5 } {
            0 => Attribute::Flag(self.next() % 2 == 0),
            1 => Attribute::Count(i64::from(self.next()) - (1 << 30)),
            2 => Attribute::Ratio(f64::from(self.next()) / 1024.0 + 0.5),
            3 => Attribute::Text(self.word()?),
            _ => Attribute::Many((0..self.next() % 4).map(|_| self.attribute(depth + 1)).collect::<Fallible<_>>()?),
        })
    }

    fn record(&mut self, id: u64) -> Fallible<Record> {
        let kind = match self.next() % 3 {
            0 => Kind::Plain,
            1 => {
                // Both halves are exact in f32, so only the addition rounds the integer.
                let [a, b, c, d] = self.next().to_be_bytes();
                let value = f32::from(u16::from_be_bytes([a, b])) * 65_536.0 + f32::from(u16::from_be_bytes([c, d]));
                Kind::Weighted { weight: value / 7.0 }
            }
            _ => Kind::Linked {
                to: (0..self.next() % 5).map(|_| u64::from(self.next()) % (id + 1)).collect(),
                label: (self.next() % 2 == 0).then(|| self.word()).transpose()?,
            },
        };
        Ok(Record {
            id,
            name: self.word()?,
            tags: (0..self.next() % 6).map(|_| self.word()).collect::<Fallible<_>>()?,
            score: f64::from(self.next()) / 3.0,
            parent: (self.next() % 3 != 0).then(|| u64::from(self.next()) % (id + 1)),
            kind,
            attributes: (0..self.next() % 5)
                .map(|_| Ok((self.word()?, self.attribute(0)?)))
                .collect::<Fallible<_>>()?,
            points: (0..self.next() % 4)
                .map(|_| Ok((i32::try_from(self.next())?, -i32::try_from(self.next())?)))
                .collect::<Fallible<_>>()?,
        })
    }
}

fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf29ce484222325, |hash, &byte| (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3))
}

/// The records through both parsers and both printers; every form must agree.
fn generated(count: u64) -> Fallible<()> {
    let mut lcg = Lcg(42);
    let records: Vec<Record> = (0..count).map(|id| lcg.record(id)).collect::<Fallible<_>>()?;
    let compact = serde_json::to_vec(&records)?;
    let pretty = serde_json::to_vec_pretty(&records)?;
    println!("generated {} records, {} bytes compact {:x}, {} pretty {:x}", count, compact.len(), fnv(&compact), pretty.len(), fnv(&pretty));
    let back: Vec<Record> = serde_json::from_slice(&pretty)?;
    println!("serde_json typed round trip: {}", back == records);
    let mut scratch = compact.clone();
    let simd: Vec<Record> = simd_json::serde::from_slice(&mut scratch)?;
    println!("simd-json typed round trip: {}", simd == records);
    let again = simd_json::serde::to_vec(&simd)?;
    let reread: Vec<Record> = serde_json::from_slice(&again)?;
    println!("simd-json printed {} bytes {:x}, read back equal: {}", again.len(), fnv(&again), reread == records);
    let value: Value = serde_json::from_slice(&compact)?;
    let total = value
        .as_array()
        .ok_or("expected records array")?
        .iter()
        .map(|it| it.get("score").and_then(Value::as_f64).ok_or("missing numeric score"))
        .sum::<Result<f64, _>>()?;
    println!("scores {total:.3}");
    Ok(())
}

// The corpus is best effort. Only readable files contribute bytes or malformed JSON.
fn json_files(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            json_files(&path, out);
        } else if path.extension().is_some_and(|it| it == "json") {
            out.push(path);
        }
    }
}

/// Every JSON file under `dir` as a value of each library: what one prints the other reads.
fn corpus(dir: &Path) -> Fallible<()> {
    let mut files = Vec::new();
    json_files(dir, &mut files);
    files.sort();
    let (mut bytes, mut hash, mut nodes, mut bad) = (0usize, 0u64, 0usize, 0usize);
    for path in &files {
        let Ok(text) = std::fs::read(path) else { continue };
        bytes += text.len();
        let Ok(value) = serde_json::from_slice::<Value>(&text) else {
            bad += 1;
            continue;
        };
        let mut scratch = text.clone();
        let owned = simd_json::to_owned_value(&mut scratch)?;
        let printed = simd_json::to_vec(&owned)?;
        let back: Value = serde_json::from_slice(&printed)?;
        if back != value {
            return Err(format!("JSON round trip changed {}", path.display()).into());
        }
        nodes += count(&value);
        hash ^= fnv(&serde_json::to_vec(&value)?).rotate_left(u32::try_from(nodes % 64)?);
    }
    println!("corpus {}: {} files, {bytes} bytes, {nodes} nodes, {bad} not JSON, {hash:x}", dir.display(), files.len());
    Ok(())
}

fn count(value: &Value) -> usize {
    match value {
        Value::Array(items) => 1 + items.iter().map(count).sum::<usize>(),
        Value::Object(fields) => 1 + fields.values().map(count).sum::<usize>(),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => 1,
    }
}

fn main() -> Fallible<()> {
    let mut args = std::env::args().skip(1);
    let records = args.next().and_then(|it| it.parse().ok()).unwrap_or(20_000);
    generated(records)?;
    for dir in args {
        corpus(Path::new(&dir))?;
    }
    for broken in ["{\"a\": [1, 2,, 3]}", "[1e999999]", "\"\\ud800\"", "{\"a\":1 \"b\":2}"] {
        let serde = serde_json::from_str::<Value>(broken).map_err(|e| e.to_string());
        let simd = simd_json::to_owned_value(&mut broken.as_bytes().to_vec()).is_ok();
        println!("{broken:?}: serde_json {serde:?}, simd-json ok {simd}");
    }
    Ok(())
}
