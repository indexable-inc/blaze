use super::*;

#[test]
fn dispatch_syntax_survives_the_record() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = ZirFile::parse("
            trait Measure {
                fn required(&self) -> i64;
                fn defaulted(&self) -> i64 { self.required() }
            }
            struct Value(i64);
            impl Measure for Value {
                fn required(&self) -> i64 { self.0 }
            }
            fn fixture(x: i64) -> i64 {
                let borrow = |y| x + y;
                let own = move |y| x - y;
                borrow(own(1))
            }
        ").expect("dispatch syntax parses");
        let bytes = blaze_format::to_bytes(&file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).expect("dispatch record reopens");
        assert!(view == file.view());
        let mut closures = view.tags.iter().zip(view.flags).filter_map(|(&tag, &flags)| {
            (tag == ZirTag::Closure as u8).then_some(flags & inst_flags::MOVE)
        });
        assert_eq!(closures.next(), Some(0));
        assert_eq!(closures.next(), Some(inst_flags::MOVE));
        assert_eq!(closures.next(), None);
        for tag in [ZirTag::TraitSig, ZirTag::ImplHead, ZirTag::Receiver, ZirTag::MethodCall] {
            assert!(view.tags.contains(&(tag as u8)), "{tag:?}");
        }
        file.drop_with(alloc);
    }
}

#[test]
fn record_view_borrows_the_encoded_columns() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = ZirFile::parse("const fn increment(n: i64) -> i64 { n + 1 }")
            .expect("valid source");
        let bytes = blaze_format::to_bytes(&file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).expect("valid BZZIR01 record");
        assert_eq!(view.item_name_text(0), "increment");
        assert_eq!(view.item_sig_hash, &*file.item_sig_hash);
        assert!(bytes.as_ptr_range().contains(&view.tags.as_ptr()));
        assert!(bytes.as_ptr_range().contains(&view.strings.as_ptr()));
        file.drop_with(alloc);
    }
}

#[test]
fn parse_errors_own_their_messages() {
    let alloc = blaze_own::testing::heap().alloc();
    let error = with alloc = alloc { ZirFile::parse("fn broken(") };
    assert!(matches!(&error, Err(ParseError::Syntax { .. })));
    error.drop_with(alloc);
    let error = with alloc = alloc { ZirFile::parse("fn broken() { \"unterminated }") };
    assert!(matches!(&error, Err(ParseError::Syntax { .. })));
    error.drop_with(alloc);
}

#[test]
fn outlines_lower_bodies_without_changing_parent_columns() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = lower_file(b"fn value(x: i64) -> i64 { x + 1 }", Edition::CURRENT, Extensions::NONE)
            .expect("valid outline");
        assert_eq!(file.item_count(), 1);
        assert_eq!(file.item_name_text(0), "value");
        assert_ne!(file.item_flags[0] & item_flags::LAZY_BODY, 0);
        let tags = file.tags.as_ptr();
        let hash = file.item_body_hash[0];
        let body = file.lower_body(ItemIdx(0)).expect("lower body");
        assert!(body.file.tags.contains(&(ZirTag::Binary as u8)));
        assert_eq!(file.tags.as_ptr(), tags);
        assert_eq!(file.item_body_hash[0], hash);
        body.drop_with(alloc);
        file.drop_with(alloc);
    }
}

#[test]
fn sibling_hashes_ignore_trivia_and_unrelated_items() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let a = ZirFile::parse("fn value(x: i64) -> i64 { x + 1 }").expect("first source");
        let b = ZirFile::parse("fn other() {}\nfn value ( x : i64 ) -> i64 { /* comment */ x + 1 }")
            .expect("second source");
        assert_eq!(a.item_sig_hash[0], b.item_sig_hash[1]);
        assert_eq!(a.item_body_hash[0], b.item_body_hash[1]);
        assert_eq!(a.item_disambig[0], b.item_disambig[1]);
        a.drop_with(alloc);
        b.drop_with(alloc);
    }
}

#[test]
fn item_attributes_are_structured_and_borrowed_after_round_trip() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = ZirFile::parse(r#"
            #[repr(C, align(0x20), packed(2))]
            #[blaze::linear]
            struct Packet { #[blaze::capability] value: u64 }
            #[repr(transparent)] struct Handle(u64);
            #[repr(u16)] enum Tag { First, Last }
            #[repr(soa, wire)] struct Columns { value: u32 }
            #[blaze::pure] #[blaze::noalloc] fn value() -> i64 { 7 }
        "#).expect("attribute source");
        let bytes = blaze_format::to_bytes(&file, blaze_format::Own(alloc));
        let view = ZirView::read(&bytes).expect("metadata record");
        assert!(bytes.as_ptr_range().contains(&view.item_metadata.as_ptr().cast::<u8>()));
        assert!(view == file.view());
        for item in 0..file.item_count() {
            assert_eq!(view.item_metadata(item), file.item_metadata(item));
            let metadata = view.item_metadata(item);
            match view.item_name_text(item) {
                "Packet" => {
                    assert_eq!(metadata.repr, ReprMetadata { flags: repr_flags::C, align: 32, packed: 2 });
                    assert_eq!(metadata.blaze, blaze_flags::LINEAR);
                }
                "Handle" => assert_eq!(metadata.repr.flags, repr_flags::TRANSPARENT),
                "Tag" => assert_eq!(metadata.repr.flags, repr_flags::U16),
                "Columns" => assert_eq!(metadata.repr.flags, repr_flags::SOA | repr_flags::WIRE),
                "value" if file.item_kind[item] == ItemKind::Fn as u8 => {
                    assert_eq!(metadata.blaze, blaze_flags::PURE | blaze_flags::NOALLOC);
                    let inst = file.item_sig_range[item].start as usize;
                    assert_ne!(file.flags[inst] & inst_flags::PURE, 0);
                }
                "value" if file.item_parent[item] == 0 => {
                    assert_eq!(metadata.blaze, blaze_flags::CAPABILITY);
                    assert_eq!(metadata.repr, ReprMetadata::default());
                }
                _ => assert_eq!(metadata, ItemMetadata::default()),
            }
            assert_eq!(file.item_flags[item] & item_flags::HAS_NON_INERT_ATTR, 0);
        }
        file.drop_with(alloc);
    }
}

#[test]
fn metadata_does_not_read_nested_or_conditional_attributes() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = ZirFile::parse(r#"
            #[cfg_attr(any(), repr(C), blaze::pure)]
            #[doc = "repr(transparent) blaze::linear"]
            struct Outer { #[repr(align(8))] value: u32 }
            fn outer() { #[blaze::pure] fn inner() {} }
            #[foreign::pure] fn foreign() {}
            #[repr::custom] struct Foreign;
            #[blaze::future(payload = "exact spelling")]
            struct Future;
        "#).expect("nested attributes");
        for item in 0..file.item_count() {
            let metadata = file.item_metadata(item);
            match file.item_name_text(item) {
                "value" => assert_eq!(metadata.repr.align, 8),
                "inner" => assert_eq!(metadata.blaze, blaze_flags::PURE),
                "Future" => assert_eq!(metadata.blaze, blaze_flags::OTHER),
                _ => assert_eq!(metadata, ItemMetadata::default()),
            }
        }
        assert!(file.tags.contains(&(ZirTag::CfgGate as u8)));
        assert_eq!(file.tags.iter().filter(|&&t| t == ZirTag::MacroCall as u8).count(), 2);
        let view = file.view();
        let future = file.tags.iter().enumerate().find(|&(i, &t)|
            t == ZirTag::Attr as u8 && file.inst_tokens[i].as_range().any(|token|
                view.raw_token_text(token) == "future")).expect("future attribute row").0;
        let span = view.file_span(ZirInst(future as u32));
        assert_eq!(&file.strings[span.lo as usize..span.hi as usize],
            b"#[blaze::future(payload = \"exact spelling\")]");
        file.drop_with(alloc);
    }
}

#[test]
fn repr_hints_retain_unknown_and_conflicting_syntax() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let file = ZirFile::parse(r#"
            #[repr(Rust, simd, i8, i16, i32, i64, i128, isize,
                   u8, u16, u32, u64, u128, usize)] struct Hints;
            #[repr(packed)] struct Packed;
            #[repr(align(0b1_000), align(0o20))] struct Conflict;
            #[repr(custom(C, align(64)), packed(3), align(4294967296))] struct Unknown;
        "#).expect("unevaluated repr syntax");
        assert_eq!(file.item_metadata(0).repr.flags,
            repr_flags::RUST | repr_flags::SIMD | repr_flags::I8 | repr_flags::I16 |
            repr_flags::I32 | repr_flags::I64 | repr_flags::I128 | repr_flags::ISIZE |
            repr_flags::U8 | repr_flags::U16 | repr_flags::U32 | repr_flags::U64 |
            repr_flags::U128 | repr_flags::USIZE);
        assert_eq!(file.item_metadata(1).repr.packed, 1);
        assert_eq!(file.item_metadata(2).repr,
            ReprMetadata { flags: repr_flags::OTHER, align: 16, packed: 0 });
        assert_eq!(file.item_metadata(3).repr,
            ReprMetadata { flags: repr_flags::OTHER, align: 0, packed: 0 });
        file.view().validate().expect("unknown syntax remains a valid ZIR record");
        file.drop_with(alloc);
    }
}

#[test]
fn metadata_and_digests_are_invariant_under_trivia_siblings_and_outlining() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let source = b"#[repr(C, align(16))] #[blaze::linear] struct S(u64); #[blaze::pure] fn value() -> i64 { 7 }";
        let eager = ZirFile::parse(core::str::from_utf8(source).unwrap()).expect("eager");
        let outline = lower_file(source, Edition::CURRENT, Extensions::NONE).expect("outline");
        assert_eq!(&*eager.item_metadata, &*outline.item_metadata);
        assert_eq!(&*eager.item_sig_hash, &*outline.item_sig_hash);
        assert_eq!(&*eager.item_body_hash, &*outline.item_body_hash);
        let shifted = ZirFile::parse("fn unrelated() {}\n#[repr ( C , align (16) )] /* comment */ #[blaze :: linear] struct S (u64); #[blaze :: pure] fn value () -> i64 { /* comment */ 7 }")
            .expect("shifted");
        for item in 0..eager.item_count() {
            assert_eq!(eager.item_metadata(item), shifted.item_metadata(item + 1));
            assert_eq!(eager.item_sig_hash[item], shifted.item_sig_hash[item + 1]);
            assert_eq!(eager.item_body_hash[item], shifted.item_body_hash[item + 1]);
        }
        let changed = ZirFile::parse("#[blaze::linear] struct S(u64); #[blaze::noalloc] fn value() -> i64 { 7 }")
            .expect("changed attribute");
        let function = eager.item_count() - 1;
        assert_ne!(eager.item_sig_hash[function], changed.item_sig_hash[function]);
        assert_eq!(eager.item_body_hash[function], changed.item_body_hash[function]);
        eager.drop_with(alloc);
        outline.drop_with(alloc);
        shifted.drop_with(alloc);
        changed.drop_with(alloc);
    }
}

#[test]
fn records_refuse_invalid_metadata_columns_and_values() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut file = ZirFile::parse("struct S;").expect("source");
        let invalid = [
            ItemMetadata { repr: ReprMetadata { flags: !repr_flags::ALL, align: 0, packed: 0 }, blaze: 0 },
            ItemMetadata { repr: ReprMetadata::default(), blaze: !blaze_flags::ALL },
            ItemMetadata { repr: ReprMetadata { flags: 0, align: 3, packed: 0 }, blaze: 0 },
            ItemMetadata { repr: ReprMetadata { flags: 0, align: 0, packed: 3 }, blaze: 0 },
        ];
        for metadata in invalid {
            file.item_metadata[0] = metadata;
            let bytes = blaze_format::to_bytes(&file, blaze_format::Own(alloc));
            assert!(matches!(ZirView::read(&bytes), Err(ZirRecordError::Invalid(_))));
        }
        file.item_metadata.clear();
        let bytes = blaze_format::to_bytes(&file, blaze_format::Own(alloc));
        assert!(matches!(ZirView::read(&bytes), Err(ZirRecordError::Invalid("unequal item columns"))));
        file.drop_with(alloc);
    }
}

/// Keep the ZIR corpus gate independent of AIR admission and its dependencies.
/// Every real source must retain its metadata and normalized hashes after both
/// publication and an unrelated source edit.
fn corpus_records_and_digests(name: &str, min_files: usize) {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let cwd = std::env::current_dir().expect("working directory");
        let root = cwd.ancestors()
            .find(|path| path.join("crates/blaze-zir/Cargo.toml").is_file())
            .expect("locate corpus workspace");
        let mut pending = std::vec![root.join("crates").join(name)];
        let mut paths = std::vec::Vec::new();
        while let Some(directory) = pending.pop() {
            for entry in std::fs::read_dir(&directory).expect("corpus directory") {
                let entry = entry.expect("corpus entry");
                let kind = entry.file_type().expect("corpus entry kind");
                if kind.is_dir() {
                    pending.push(entry.path());
                } else if kind.is_file() && entry.path().extension().is_some_and(|ext| ext == "rs") {
                    paths.push(entry.path());
                }
            }
        }
        paths.sort();
        assert!(paths.len() >= min_files, "{name}: expected at least {min_files} sources, got {}", paths.len());
        for path in &paths {
            let source = std::fs::read_to_string(path).expect("corpus source");
            let file = ZirFile::parse(&source).unwrap_or_else(|why| panic!("{}: {why:?}", path.display()));
            let bytes = blaze_format::to_bytes(&file, blaze_format::Own(alloc));
            let view = ZirView::read(&bytes).unwrap_or_else(|why| panic!("{}: {why:?}", path.display()));
            assert!(view == file.view(), "{}: record drift", path.display());
            let edited = std::format!("// shifted source\n{source}\nconst __ZIR_METADATA_PROBE: () = ();\n");
            let shifted = ZirFile::parse(&edited).expect("edited corpus source");
            let count = file.item_count();
            assert_eq!(shifted.item_count(), count + 1, "{}", path.display());
            assert_eq!(&shifted.item_sig_hash[..count], view.item_sig_hash, "{}", path.display());
            assert_eq!(&shifted.item_body_hash[..count], view.item_body_hash, "{}", path.display());
            assert_eq!(&shifted.item_metadata[..count], view.item_metadata, "{}", path.display());
            shifted.drop_with(alloc);
            file.drop_with(alloc);
        }
        std::println!("{name}: {} sources passed ZIR metadata, record and digest checks", paths.len());
    }
}

#[test]
fn cas_corpus_records_and_digests() {
    corpus_records_and_digests("blaze-cas", 47);
}

#[test]
fn std_corpus_records_and_digests() {
    corpus_records_and_digests("blaze-std", 426);
}

#[test]
fn core_corpus_records_and_digests() {
    corpus_records_and_digests("blaze-core", 156);
}

#[test]
fn lir_corpus_records_and_digests() {
    corpus_records_and_digests("blaze-lir", 1);
}
