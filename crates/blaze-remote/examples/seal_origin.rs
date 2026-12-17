//! Seals a checkout's local records into an origin folder (remote-read.md, "Measured"): every
//! file under `<checkout>/.blaze/records/` (named by its key's 64 hex digits) goes into plain
//! segments targeting 4 MiB of payload (a larger record goes alone), and
//! `blaze_remote::read::publish` lays out their index pages,
//! summaries, the manifest and a head signed by the seed's key. The objects are written to
//! `<origin>`, which must not exist yet. Prints the public key to pass as `--origin-key`.
//!
//! `seal_origin <checkout> <origin> <seed: 64 hex digits>`. A tool run by hand and in the
//! measurement, standing in for CI's writer: only CI and the remote workers write a shared origin.
//!
//! Driver: a program's entry. `main` takes the process's heap once ([`Heap::process`]) and
//! everything it keeps is in that heap's named handle. `std` is named, by path, for what only
//! the host gives: the arguments (`std::env::args`, whose texts are std's), the files read and
//! written (`std::fs`, `std::path`), and the exit. The segment buffers are std vectors over the
//! named handle because blaze-cas's `seal_segment` writes into one.

#![feature(allocator_api)]
#![forbid(unsafe_code)]

use std::io::Read as _;
use std::path::Path;

use blaze_cas::plain::{Namespace, seal_segment};
use blaze_ids::ContentId;
use blaze_keyed::{exec::RecordRef, kind::Tag};
use blaze_own::{Alloc, Heap, Vec};
use blaze_remote::Signer;
use blaze_remote::read::publish;

/// The tag records of blaze-cli's file store are sealed under: one kind, as that store has.
const TAG: Tag = Tag(1);
const SEGMENT_MOST: usize = 4 << 20;
const PAGE_ENTRIES: u32 = 64;

/// The whole of the file at `path`, read into `alloc`.
fn read_whole<'a>(path: &Path, alloc: Alloc<'a>) -> Result<Vec<u8, Alloc<'a>>, String> {
    let context = |error: std::io::Error| format!("{}: {error}", path.display());
    let mut file = std::fs::File::open(path).map_err(context)?;
    let len = usize::try_from(file.metadata().map_err(context)?.len())
        .map_err(|error| format!("{}: record length: {error}", path.display()))?;
    let mut bytes = Vec::try_with_capacity_in(len, alloc)
        .map_err(|error| format!("{}: allocating {len} bytes: {error:?}", path.display()))?;
    bytes.resize(len, 0u8);
    file.read_exact(&mut bytes[..]).map_err(context)?;
    if file.read(&mut [0u8]).map_err(context)? != 0 {
        return Err(format!("{}: record grew while reading", path.display()));
    }
    Ok(bytes)
}

fn main() -> Result<(), String> {
    let heap = Heap::process();
    let alloc = heap.alloc();
    let mut args = std::env::args();
    let _program = args.next();
    let (Some(checkout), Some(origin), Some(seed), None) = (args.next(), args.next(), args.next(), args.next()) else {
        eprintln!("usage: seal_origin <checkout> <origin> <seed: 64 hex digits>");
        std::process::exit(2);
    };
    let signer = Signer::from_hex("the seed", &seed).unwrap_or_else(|error| {
        eprintln!("seal_origin: {error}");
        std::process::exit(2);
    });
    let records_dir = Path::new(&checkout).join(blaze_paths::checkout::RECORDS);
    let mut records: Vec<(ContentId, Vec<u8, Alloc<'_>>), Alloc<'_>> = Vec::new_in(alloc);
    let directory_error = |error: std::io::Error| format!("{}: {error}", records_dir.display());
    let listing = std::fs::read_dir(&records_dir).map_err(directory_error)?;
    for entry in listing {
        let entry = entry.map_err(directory_error)?;
        let path = entry.path();
        let key = blaze_hex::decode_array::<32>(entry.file_name().as_encoded_bytes())
            .map_err(|error| format!("{}: expected 64 hex digits: {error:?}", path.display()))?;
        records.push((ContentId(key), read_whole(&path, alloc)?));
    }
    // Hex case variants can name the same key. Sealing would silently keep only one.
    records.sort_unstable_by_key(|(key, _)| *key);
    for pair in records.windows(2) {
        if pair[0].0 == pair[1].0 {
            return Err(format!("{}: duplicate record key {}", records_dir.display(), pair[0].0));
        }
    }
    let mut segments: Vec<std::vec::Vec<u8, Alloc<'_>>, Alloc<'_>> = Vec::new_in(alloc);
    let mut from = 0;
    while from < records.len() {
        let mut to = from + 1;
        let mut size = records[from].1.len();
        while to < records.len() && size <= SEGMENT_MOST && records[to].1.len() <= SEGMENT_MOST - size {
            size += records[to].1.len();
            to += 1;
        }
        let mut refs: Vec<(RecordRef, &[u8]), Alloc<'_>> = Vec::with_capacity_in(to - from, alloc);
        for (key, bytes) in records[from..to].iter() {
            refs.push((RecordRef { tag: TAG, key: *key }, &bytes[..]));
        }
        let mut out = std::vec::Vec::new_in(alloc);
        seal_segment(Namespace::PUBLIC, &refs, &mut out)
            .map_err(|error| format!("sealing records {from}..{to}: {error}"))?;
        segments.push(out);
        from = to;
    }
    let mut refs: Vec<&[u8], Alloc<'_>> = Vec::with_capacity_in(segments.len(), alloc);
    for segment in segments.iter() {
        refs.push(segment.as_slice());
    }
    let objects = publish(Namespace::PUBLIC, 1, &signer, &refs, PAGE_ENTRIES, alloc)
        .map_err(|error| format!("seal_origin: {error}"))?;
    std::fs::create_dir(&origin).map_err(|error| format!("{origin}: {error} (the origin folder must not exist yet)"))?;
    let mut total = 0;
    for object in objects.iter() {
        let path = Path::new(&origin).join(object.object.name().as_str());
        std::fs::write(&path, object.bytes.as_slice()).map_err(|error| format!("{}: {error}", path.display()))?;
        total += object.bytes.len();
    }
    let record_bytes: usize = records.iter().map(|(_, b)| b.len()).sum();
    println!("sealed {} records ({record_bytes} bytes) into {} segments, {} objects, {total} bytes", records.len(), segments.len(), objects.len());
    println!("origin key: {}", blaze_hex::Hex(&signer.public().0));
    Ok(())
}
