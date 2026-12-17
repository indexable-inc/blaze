//! A native input's archive: each trust check refuses its planted fault, and an honest archive
//! makes a record whose tree is the pin's. Each test flips by the one byte or field it plants.

use blaze_manifest::native::{Archive, TreePin};
use blaze_own::{Alloc, String, Vec};
use blaze_tar::{Make, Writer};

use super::{Format, Limits, NativeError, record_in, url_in, verify};
use crate::pack::PackView;
use crate::unpack::UnpackError;

const TOP: &str = "dist_1.0_macosarm64";

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// A tar of `entries` (path, bytes; a `None` body is a folder), gzipped.
fn tar_gz(entries: &[(&str, Option<&[u8]>)], link: Option<(&str, &str)>) -> std::vec::Vec<u8> {
    let tar = tar_of(entries, link);
    let mut gz = Vec::new_in(alloc());
    blaze_deflate::gzip(tar.as_slice(), blaze_deflate::Level::Fast, alloc(), &mut gz).expect("gzip");
    gz.as_slice().to_vec()
}

/// A tar of `entries`, as bzip2 (the test encoder; level 1, so a tar over 100k is two blocks).
fn tar_bz2(entries: &[(&str, Option<&[u8]>)]) -> std::vec::Vec<u8> {
    let tar = tar_of(entries, None);
    let opts = blaze_bzip2::testing::EncodeOpts { level: 1, tables: 4, seed: 7, fault: blaze_bzip2::testing::Fault::None };
    blaze_bzip2::testing::encode_in(tar.as_slice(), opts, alloc()).expect("bzip2").as_slice().to_vec()
}

fn tar_of(entries: &[(&str, Option<&[u8]>)], link: Option<(&str, &str)>) -> Vec<u8, Alloc<'static>> {
    let mut tar = Vec::new_in(alloc());
    let mut w = Writer::new();
    for (path, body) in entries {
        match body {
            None => w.entry(path, Make::Dir, &[], &mut tar).expect("a folder"),
            Some(bytes) => w.entry(path, Make::File { exec: false }, bytes, &mut tar).expect("a file"),
        }
    }
    if let Some((path, target)) = link {
        w.entry(path, Make::Symlink { target }, &[], &mut tar).expect("a link");
    }
    w.finish(&mut tar).expect("the end");
    tar
}

fn honest() -> std::vec::Vec<u8> {
    let include = std::format!("{TOP}/include/cef.h");
    tar_gz(&[(TOP, None), (&include, Some(b"#define CEF 1\n"))], None)
}

fn pin_of(bytes: &[u8], tree: TreePin) -> Archive<'static> {
    named_pin("dist.tar.gz", bytes, tree)
}

fn named_pin(name: &str, bytes: &[u8], tree: TreePin) -> Archive<'static> {
    Archive {
        name: String::from_str_in(name, alloc()),
        size: u64::try_from(bytes.len()).expect("fixture size"),
        sha256: blaze_sha256::digest(bytes),
        top: Some(String::from_str_in(TOP, alloc())),
        tree,
    }
}

fn record(bytes: &[u8], pin: &Archive<'_>) -> Result<std::vec::Vec<u8>, NativeError> {
    let verified = verify(bytes, pin, &Limits::REAL)?;
    let (out, _made) = record_in(verified, pin, &Limits::REAL, Vec::new_in(alloc()), alloc())?;
    Ok(out.as_slice().to_vec())
}

#[test]
fn an_honest_archive_says_its_tree_then_makes_the_pinned_record() {
    let bytes = honest();
    let got = match record(&bytes, &pin_of(&bytes, TreePin::Pending)) {
        Err(NativeError::TreePending { got }) => got,
        other => panic!("a PENDING tree is refused, naming the digest: {:?}", other.map(|r| r.len())),
    };
    let made = record(&bytes, &pin_of(&bytes, TreePin::Blake3(got))).expect("the pinned tree");
    let view = PackView::open(&made).expect("a record");
    assert_eq!(view.tree().0, got);
    assert_eq!(view.source(), &blaze_sha256::digest(&bytes), "the record's source is the archive's SHA-256");
    let file = view.read("include/cef.h", alloc()).expect("read").expect("the top folder is stripped");
    assert_eq!(file.bytes.as_slice(), b"#define CEF 1\n");
    let mut wrong = got;
    wrong[0] ^= 1;
    assert!(matches!(record(&bytes, &pin_of(&bytes, TreePin::Blake3(wrong))), Err(NativeError::Tree { .. })));
}

#[test]
fn a_digest_mismatch_is_refused_before_anything_is_unpacked() {
    let bytes = honest();
    let pin = pin_of(&bytes, TreePin::Pending);
    let mut tampered = bytes.clone();
    let last = tampered.len() - 9;
    tampered[last] ^= 0xff;
    // `record_in` takes only a `Verified`, which only `verify` makes: a refused digest leaves
    // no way to reach the builder, so no file of the archive is written anywhere.
    assert!(matches!(verify(&tampered, &pin, &Limits::REAL), Err(NativeError::Digest { .. })));
    assert!(verify(&bytes, &pin, &Limits::REAL).is_ok(), "the control: the untampered bytes pass");
}

#[test]
fn an_over_size_archive_is_refused_before_its_digest_is_read() {
    let bytes = honest();
    let mut pin = pin_of(&bytes, TreePin::Pending);
    // The pin itself past the limit: refused before anything is fetched.
    pin.size = Limits::REAL.most_archive + 1;
    assert!(matches!(verify(&bytes, &pin, &Limits::REAL), Err(NativeError::TooBig { .. })));
    // Bytes longer than pinned, with the digest of those very bytes: the size refuses them.
    let mut longer = bytes.clone();
    longer.push(0);
    let mut pin = pin_of(&bytes, TreePin::Pending);
    pin.sha256 = blaze_sha256::digest(&longer);
    assert!(matches!(verify(&longer, &pin, &Limits::REAL), Err(NativeError::Size { .. })));
}

#[test]
fn an_escaping_entry_is_refused() {
    // An entry outside the pinned top folder.
    let outside = tar_gz(&[(TOP, None), ("elsewhere/evil.h", Some(b"x"))], None);
    let got = record(&outside, &pin_of(&outside, TreePin::Pending));
    assert!(matches!(got, Err(NativeError::Unpack(UnpackError::Outside { .. }))), "{got:?}");
    // A link out of the archive.
    let link = std::format!("{TOP}/escape");
    let linked = tar_gz(&[(TOP, None)], Some((&link, "../../../etc/passwd")));
    let got = record(&linked, &pin_of(&linked, TreePin::Pending));
    assert!(matches!(got, Err(NativeError::Unpack(UnpackError::Tar(_) | UnpackError::Outside { .. }))), "{got:?}");
    // A parent step that stays inside the stripped tree reaches the tree check.
    let link = std::format!("{TOP}/bin/tool");
    let file = std::format!("{TOP}/lib/tool");
    let bytes = tar_gz(&[(TOP, None), (&file, Some(b"x"))], Some((&link, "../lib/tool")));
    assert!(matches!(record(&bytes, &pin_of(&bytes, TreePin::Pending)), Err(NativeError::TreePending { .. })));
}

#[test]
fn a_tar_bz2_makes_the_same_tree_as_the_same_tar_gzipped() {
    // Over level 1's 100k block, so the tar crosses a block (and a piece) boundary.
    let big: std::vec::Vec<u8> = (0..150_000u32).map(|i| {
        let [high, ..] = i.wrapping_mul(2_654_435_761).to_be_bytes();
        high
    }).collect();
    let include = std::format!("{TOP}/include/cef.h");
    let lib = std::format!("{TOP}/lib/libcef.bin");
    let entries: [(&str, Option<&[u8]>); 3] = [(TOP, None), (&include, Some(b"#define CEF 1\n")), (&lib, Some(&big))];
    let gz = tar_gz(&entries, None);
    let tree = match record(&gz, &pin_of(&gz, TreePin::Pending)) {
        Err(NativeError::TreePending { got }) => got,
        other => panic!("the gzip tar's tree: {:?}", other.map(|r| r.len())),
    };
    let bz2 = tar_bz2(&entries);
    let made = record(&bz2, &named_pin("dist.tar.bz2", &bz2, TreePin::Blake3(tree))).expect("the gzip tar's tree pins the bzip2 tar");
    let view = PackView::open(&made).expect("a record");
    assert_eq!(view.tree().0, tree);
    let file = view.read("lib/libcef.bin", alloc()).expect("read").expect("the file");
    assert_eq!(file.bytes.as_slice(), &big[..]);
    // A flipped byte inside the stream (past the header, the digest pinned to the flipped
    // bytes so `verify` passes): the decoder refuses it, typed.
    let mut flipped = bz2.clone();
    let mid = flipped.len() / 2;
    flipped[mid] ^= 0x20;
    let got = record(&flipped, &named_pin("dist.tar.bz2", &flipped, TreePin::Blake3(tree)));
    assert!(matches!(got, Err(NativeError::Bzip2(_))), "{:?}", got.map(|r| r.len()));
    // Control: a valid multi-block bzip2 stream whose tar has an escaping entry still surfaces
    // the unpack error after verifying the in-progress bzip2 block's CRC.
    let escaping = tar_bz2(&[(TOP, None), ("elsewhere/evil.h", Some(b"x")), (&lib, Some(&big))]);
    let got = record(&escaping, &named_pin("dist.tar.bz2", &escaping, TreePin::Pending));
    assert!(matches!(got, Err(NativeError::Unpack(UnpackError::Outside { .. }))), "{:?}", got.map(|r| r.len()));
}

#[test]
fn a_format_without_a_decoder_is_refused_naming_the_piece() {
    assert_eq!(Format::of("cef_minimal.tar.bz2").ok(), Some(Format::TarBz2));
    assert!(matches!(Format::of("llvm.tar.xz"), Err(NativeError::NoDecoder { format: "xz", .. })));
    assert!(matches!(Format::of("x.zip"), Err(NativeError::UnknownFormat)));
    assert_eq!(Format::of("x.tar.zst").ok(), Some(Format::TarZst));
}

#[test]
fn the_url_percent_encodes_the_name() {
    let url = url_in("https://cef-builds.spotifycdn.com/", "cef_binary_156.0.15+gcf671c0_minimal.tar.bz2", alloc()).expect("room");
    assert_eq!(url.as_str(), "https://cef-builds.spotifycdn.com/cef_binary_156.0.15%2Bgcf671c0_minimal.tar.bz2");
}
