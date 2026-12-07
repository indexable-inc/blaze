//! Read-only verification of the full Rung 3 production corpus.

#[path = "../src/bin/blaze_two_ir/corpus.rs"]
mod corpus;

use blaze_zir::Heap;

#[test]
fn every_rung3_source_passes_and_real_functions_emit_native_code() {
    let cwd = std::env::current_dir().expect("working directory");
    let root = cwd.ancestors()
        .find(|path| path.join("crates/blaze-air/Cargo.toml").is_file())
        .expect("locate corpus workspace");
    let names = corpus::RUNG3_CRATES;
    let result = corpus::verify(root, names, Heap::process());
    let counts = match &result {
        Ok(counts) => counts,
        Err(error) => &error.counts,
    };
    for count in counts {
        eprintln!("{count:?}");
    }
    let counts = result.expect("verify Rung 3 corpus");
    assert_eq!(counts.len(), names.len());
    for (count, &name) in counts.iter().zip(names) {
        assert_eq!(count.name, name);
        assert!(count.files > 0 && count.items > 0, "{count:?}");
        assert_eq!(count.verified_files, count.files, "{count:?}");
        assert_eq!(count.lowered + count.rejected, count.functions, "{count:?}");
        assert!(count.native_emitted <= count.lowered, "{count:?}");
        assert!(count.native_emitted > 0, "{count:?}");
    }
    assert!(counts.iter().map(|count| count.native_emitted).sum::<usize>() > 3, "{counts:?}");
}
