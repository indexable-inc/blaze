//! Exercise the public contract from a reader's crate.
fn page() -> blaze_session::Ask {
    blaze_session::Ask { path: Vec::new(), skip: 0, items: 3, text: 8, depth: 2 }
}
