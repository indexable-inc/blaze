use blaze_own::{DropWith, LinearGuard, cap::Vec, testing::heap};
use blaze_zir::{Speculated, chunk_starts, join, speculate, split_top_level};

/// On every file of library/, joining speculative chunks gives the serial split.
#[test]
fn join_equals_split_on_library() -> Result<(), String> {
    let workspace = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .ok_or("missing workspace root above blaze-zir")?;
    let root = workspace.join("library");
    let alloc = heap().alloc();
    let mut stack = LinearGuard::new(
        Vec::<std::path::PathBuf>::new(), move |v: Vec<std::path::PathBuf>| v.drop_with(alloc),
    );
    with alloc = alloc { stack.push(root.clone()) }
    let mut files = 0usize;
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
            let path = entry.path();
            if entry.file_type().map_err(|e| format!("{}: {e}", path.display()))?.is_dir() {
                with alloc = alloc { stack.push(path) }
            } else if path.extension().is_some_and(|it| it == "rs") {
                let text = std::fs::read_to_string(&path)
                    .map_err(|e| format!("{}: {e}", path.display()))?;
                let end = u32::try_from(text.len())
                    .map_err(|e| format!("{}: source length exceeds u32: {e}", path.display()))?;
                let want = with alloc = alloc { split_top_level(&text) };
                for count in [2, 7, 18] {
                    let starts = with alloc = alloc { chunk_starts(&text, count) };
                    let mut chunks = LinearGuard::new(
                        Vec::<Speculated<'_>>::new(),
                        move |v: Vec<Speculated<'_>>| v.drop_with(alloc),
                    );
                    with alloc = alloc {
                        chunks.reserve(starts.len());
                        for (i, &start) in starts.iter().enumerate() {
                            let until = starts.get(i + 1).copied().unwrap_or(end);
                            chunks.push(speculate(&text, start, until));
                        }
                        assert_eq!(join(&text, &chunks).0[..], want[..], "{}", path.display());
                    }
                }
                files += 1;
            }
        }
    }
    assert!(files > 3000, "library/ under {} holds only {files} .rs files", root.display());
    Ok(())
}
