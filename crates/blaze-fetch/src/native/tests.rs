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
    let mut gz = Vec::new_in(alloc());
    blaze_deflate::gzip(tar.as_slice(), blaze_deflate::Level::Fast, alloc(), &mut gz).expect("gzip");
    gz.as_slice().to_vec()
}

fn honest() -> std::vec::Vec<u8> {
    let include = std::format!("{TOP}/include/cef.h");
    tar_gz(&[(TOP, None), (&include, Some(b"#define CEF 1\n"))], None)
}

fn pin_of(bytes: &[u8], tree: TreePin) -> Archive<'static> {
    Archive {
        name: String::from_str_in("dist.tar.gz", alloc()),
        size: bytes.len() as u64,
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
    // The control: the same archive without the planted entry reaches the tree check.
    let bytes = honest();
    assert!(matches!(record(&bytes, &pin_of(&bytes, TreePin::Pending)), Err(NativeError::TreePending { .. })));
}

#[test]
fn a_format_without_a_decoder_is_refused_naming_the_piece() {
    assert!(matches!(Format::of("cef_minimal.tar.bz2"), Err(NativeError::NoDecoder { format: "bzip2", .. })));
    assert!(matches!(Format::of("llvm.tar.xz"), Err(NativeError::NoDecoder { format: "xz", .. })));
    assert!(matches!(Format::of("x.zip"), Err(NativeError::UnknownFormat)));
    assert_eq!(Format::of("x.tar.zst").ok(), Some(Format::TarZst));
}

#[test]
fn the_url_percent_encodes_the_name() {
    let url = url_in("https://cef-builds.spotifycdn.com/", "cef_binary_156.0.15+gcf671c0_minimal.tar.bz2", alloc()).expect("room");
    assert_eq!(url.as_str(), "https://cef-builds.spotifycdn.com/cef_binary_156.0.15%2Bgcf671c0_minimal.tar.bz2");
}
