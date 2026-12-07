use blaze_own::{Vec, testing::heap};
use blaze_zir::{chunk_starts, join, speculate, split_top_level};

/// On every file of library/, joining speculative chunks gives the serial split.
#[test]
fn join_equals_split_on_library() {
    let workspace = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(2).unwrap();
    let root = workspace.join("library");
    let mut stack = vec![root.clone()];
    let mut files = 0usize;
    let alloc = heap().alloc();
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
            let entry = entry.unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
            let path = entry.path();
            if entry.file_type().unwrap_or_else(|e| panic!("{}: {e}", path.display())).is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|it| it == "rs") {
                let text = std::fs::read_to_string(&path)
                    .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
                let end = u32::try_from(text.len()).expect("source fits in a u32 byte range");
                let want = split_top_level(&text, alloc);
                for count in [2, 7, 18] {
                    let starts = chunk_starts(&text, count, alloc);
                    let chunks = Vec::from_iter_in(
                        starts.iter().enumerate().map(|(i, &start)| {
                            speculate(
                                &text,
                                start,
                                starts.get(i + 1).copied().unwrap_or(end),
                                alloc,
                            )
                        }),
                        alloc,
                    );
                    assert_eq!(join(&text, &chunks, alloc).0[..], want[..], "{}", path.display());
                }
                files += 1;
            }
        }
    }
    assert!(files > 3000, "library/ under {} holds only {files} .rs files", root.display());
}
