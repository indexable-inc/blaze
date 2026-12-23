//! Ordinary Rust callers can share one heap and a bounded frame across packages.

use blaze_base64 as base64;
use blaze_data::{Int, Map, Value};
use blaze_deflate as compress;
use blaze_digest as digest;
use blaze_glob_dir as glob;
use blaze_iter as iter;
use blaze_json as json;
use blaze_own::{
    Vec as OwnVec,
    bridge::{STD_HEAP, into_std_string},
    cap::{String as CapString, Vec as CapVec},
};
use blaze_runtime::mem::{self, scratch_frame};
use blaze_tab as tab;
use blaze_toml as toml;

#[test]
fn std_heap_and_scratch_frame_across_packages() {
    // 1. `json`: strict RFC 8259 parse + canonical sorted-key emit
    let raw_json = br#"{"z": [1, 2, 3], "a": {"ok": true, "name": "blaze"}}"#;
    let parsed = json::read_in(raw_json, json::Limits::SHIPPED, STD_HEAP)
        .expect("json::read_in");
    let canonical = into_std_string(
        json::to_string_in(&parsed, json::WriteOptions::COMPACT, STD_HEAP)
            .expect("json::to_string_in"),
    );
    assert_eq!(canonical, r#"{"a":{"name":"blaze","ok":true},"z":[1,2,3]}"#);

    // 2. `toml`: TOML 1.1 parse with transient branded scope
    let manifest = "[package]\nname = \"demo\"\nversion = \"1.2.3\"\n";
    let pkg_name = toml::Document::with_parsed(manifest, toml::Limits::SHIPPED, STD_HEAP, |doc| {
        let pkg = doc.root().get("package").expect("package table");
        std::string::String::from(pkg.get("name").and_then(|v| v.as_str()).expect("name"))
    })
    .expect("toml parse");
    assert_eq!(pkg_name, "demo");

    // 3. `glob`: include/exclude GlobSet matching
    let set = glob::GlobSet::new(&["src/**/*.rs", "!src/generated/**"], STD_HEAP)
        .expect("glob::GlobSet");
    assert!(set.is_match("src/bridge.rs"));
    assert!(set.is_match("src/net/http.rs"));
    assert!(!set.is_match("src/generated/out.rs"));

    // 4. `compress`: gzip round-trip
    let payload = b"blaze zero-duplication std-bridge payload repeated repeated repeated!";
    let mut gz = OwnVec::new_in(STD_HEAP);
    compress::gzip(payload, compress::Level::Default, STD_HEAP, &mut gz)
        .expect("compress::gzip");
    let mut inflated = OwnVec::new_in(STD_HEAP);
    let inflate_limits = compress::Limits { most_out: 4096, most_ratio: 100, most_header: 1024 };
    compress::gunzip(&gz, inflate_limits, STD_HEAP, &mut inflated)
        .expect("compress::gunzip");
    assert_eq!(inflated.as_slice(), payload);

    // 5. `base64`: canonical RFC 4648 encode + decode
    let encoded = into_std_string(base64::STANDARD.encode_in(payload, STD_HEAP));
    let decoded = base64::STANDARD.decode_in(encoded.as_bytes(), STD_HEAP).expect("base64 decode");
    assert_eq!(decoded.as_slice(), payload);

    // 6. `digest`: BLAKE3 + SHA-256 + HMAC-SHA256 + constant-time verify
    let b3 = digest::blake3(payload);
    let s256 = digest::sha256(payload);
    assert_eq!(b3.len(), digest::BLAKE3_LEN);
    assert_eq!(s256.len(), digest::SHA256_LEN);
    let tag = digest::hmac_sha256(b"secret-key", payload);
    let mut mac = digest::HmacSha256::new(b"secret-key");
    mac.update(payload);
    assert!(mac.verify(&tag));

    // 7. `tab`: erased `Alloc<'_>` battery via `STD_HEAP.alloc()`
    let alloc = STD_HEAP.alloc();
    let mut row = Map::new_in(alloc);
    row.insert(
        blaze_own::String::from_str_in("crate", alloc),
        Value::Text(blaze_own::String::from_str_in("blaze-std", alloc)),
    );
    row.insert(
        blaze_own::String::from_str_in("count", alloc),
        Value::Int(Int::from_u64(7)),
    );
    let mut rows = OwnVec::new_in(alloc);
    rows.push(Value::Map(row));
    let doc = Value::List(rows);
    let rendered = into_std_string(tab::write_pretty(&doc, alloc).expect("tab::write"));
    let reparsed =
        tab::read(rendered.as_bytes(), tab::Limits::SHIPPED, alloc).expect("tab::read");
    assert_eq!(reparsed, doc);

    // 8. `iter::zip_exact`: single upfront length check, zero silent truncation
    let left = std::vec![1u32, 2, 3];
    let right = std::vec![10u32, 20, 30];
    let sums: std::vec::Vec<u32> = iter::zip_exact(&left, &right).map(|(a, b)| a + b).collect();
    assert_eq!(sums, std::vec![11, 22, 33]);
    assert!(iter::try_zip_exact(&left, &right[..2]).is_err());

    // 9. `scratch_frame`: bounded bump `Frame` + unified `using alloc` `cap::Vec` / `cap::String` / `mem::Bytes`
    let frame = scratch_frame(64 * 1024).expect("scratch_frame");
    with alloc = mem::Alloc::of(&frame) {
        let mut fv: CapVec<u32> = CapVec::new();
        fv.push(1);
        fv.push(2);
        assert_eq!(fv.as_slice(), &[1, 2]);
        fv.drop_in_bump();
        let mut fs = CapString::new();
        fs.push_str("bump-hello");
        assert_eq!(fs.as_str(), "bump-hello");
        fs.drop_in_bump();
    }
    let mut bytes = mem::Bytes::new_in(&frame, "std-bridge-scratch");
    bytes.try_extend(b"ok").expect("bytes extend");
    assert_eq!(bytes.as_slice(), b"ok");
}
