//! A ratchet may start after the comparison commit. Only a successful empty
//! listing means the list is absent. Failure to read a listed blob is fatal.
use std::path::Path;

use blaze_script::{ratchet::BaseError, universal_newlines};
use super::checkout::git;

pub(super) fn read(root: &Path, base: &str, list: &str) -> Result<Option<String>, BaseError> {
    let failed = |what: &'static str| move |why: String| BaseError::Git { base: base.to_owned(), what, why };
    let listed = git(root, &["ls-tree", "--name-only", base, "--", list]).map_err(failed("list its tree"))?;
    if listed.is_empty() {
        return Ok(None);
    }
    // Match ls-tree's working-directory-relative lookup even for a nested checkout root.
    let text = git(root, &["cat-file", "blob", &format!("{base}:./{list}")])
        .map_err(failed("read the list blob"))?;
    Ok(Some(universal_newlines(text)))
}
