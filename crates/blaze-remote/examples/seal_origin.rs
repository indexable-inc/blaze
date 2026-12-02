//! Seals a checkout's local records into an origin folder (remote-read.md, "Measured"): every
//! file under `<checkout>/.blaze/records/` (named by its key's 64 hex digits) goes into plain
//! segments of at most 4 MiB, and `blaze_remote::read::publish` lays out their index pages,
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
fn read_whole<'a>(path: &Path, alloc: Alloc<'a>) -> Vec<u8, Alloc<'a>> {
    let mut file = std::fs::File::open(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    let len = file.metadata().unwrap_or_else(|error| panic!("{}: {error}", path.display())).len() as usize;
    let mut bytes = Vec::with_capacity_in(len, alloc);
    bytes.resize(len, 0u8);
    file.read_exact(&mut bytes[..]).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    bytes
}

fn main() {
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
    let listing = std::fs::read_dir(&records_dir).unwrap_or_else(|error| panic!("{}: {error}", records_dir.display()));
    for entry in listing {
        let path = entry.expect("a directory entry").path();
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        let Ok(key) = blaze_hex::decode_array::<32>(name.as_bytes()) else {
            panic!("{}: not a record's name (64 hex digits)", path.display())
        };
        records.push((ContentId(key), read_whole(&path, alloc)));
    }
    // Keys are file names, so distinct: an unstable sort is exact.
    records.sort_unstable_by_key(|(key, _)| *key);
    let mut segments: Vec<std::vec::Vec<u8, Alloc<'_>>, Alloc<'_>> = Vec::new_in(alloc);
    let mut from = 0;
    while from < records.len() {
        let mut to = from;
        let mut size = 0;
        while to < records.len() && (to == from || size + records[to].1.len() <= SEGMENT_MOST) {
            size += records[to].1.len();
            to += 1;
        }
        let mut refs: Vec<(RecordRef, &[u8]), Alloc<'_>> = Vec::with_capacity_in(to - from, alloc);
        for (key, bytes) in records[from..to].iter() {
            refs.push((RecordRef { tag: TAG, key: *key }, &bytes[..]));
        }
        let mut out = std::vec::Vec::new_in(alloc);
        seal_segment(Namespace::PUBLIC, &refs, &mut out).expect("a segment of records read whole");
        segments.push(out);
        from = to;
    }
    let mut refs: Vec<&[u8], Alloc<'_>> = Vec::with_capacity_in(segments.len(), alloc);
    for segment in segments.iter() {
        refs.push(segment.as_slice());
    }
    let objects = publish(Namespace::PUBLIC, 1, &signer, &refs, PAGE_ENTRIES, alloc).unwrap_or_else(|error| {
        eprintln!("seal_origin: {error}");
        std::process::exit(1);
    });
    std::fs::create_dir(&origin).unwrap_or_else(|error| panic!("{origin}: {error} (the origin folder must not exist yet)"));
    let mut total = 0;
    for object in objects.iter() {
        let path = Path::new(&origin).join(object.object.name().as_str());
        std::fs::write(&path, object.bytes.as_slice()).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        total += object.bytes.len();
    }
    let record_bytes: usize = records.iter().map(|(_, b)| b.len()).sum();
    println!("sealed {} records ({record_bytes} bytes) into {} segments, {} objects, {total} bytes", records.len(), segments.len(), objects.len());
    println!("origin key: {}", blaze_hex::Hex(&signer.public().0));
}
