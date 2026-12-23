//! `blaze test` runs only the tests that can do something else than when they last passed. It names a folder in
//! `BLAZE_TESTS`: `leave` has a line for each test that needs no run, and `log` gets a line for each that ran.

use std::path::PathBuf;
use std::{env, fs, io};

use super::types::TestDescAndFn;

const FOLDER: &str = "BLAZE_TESTS";

/// The folder, which no test sees.
pub(crate) fn folder() -> Option<PathBuf> {
    let folder = env::var_os(FOLDER)?;
    // SAFETY: `main` calls this before it starts a thread.
    unsafe { env::remove_var(FOLDER) };
    Some(folder.into())
}

/// Those of `tests`, sorted by name, that have to run.
pub(crate) fn rest<'a>(
    folder: &PathBuf,
    tests: &[&'a TestDescAndFn],
) -> io::Result<Vec<&'a TestDescAndFn>> {
    let text = fs::read_to_string(folder.join("leave"))?;
    let mut names: Vec<&str> = text.lines().collect();
    names.sort_unstable();
    Ok(tests
        .iter()
        .copied()
        .filter(|t| names.binary_search(&t.desc.name.as_slice()).is_err())
        .collect())
}
