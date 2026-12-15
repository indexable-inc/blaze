//! Output of a fixture proc macro with no diagnostics or external reads.

use blaze_expand::{Produced, Reads, TokenOrigin, TokenStream, Transparency};
use blaze_own::Alloc;

/// Start with generated tokens. Runners forwarding input spans override those
/// origins in place. All three buffers belong to blaze-expand's output type.
pub(crate) fn produced<'a>(tokens: TokenStream<'a>, alloc: Alloc<'a>, mark: Transparency) -> Produced<'a> {
    Produced {
        origins: blaze_own::Vec::from_elem_in(TokenOrigin::Made(mark), tokens.len(), alloc),
        tokens,
        reads: Reads::new_in(alloc),
        diagnostics: blaze_own::Vec::new_in(alloc),
        text: blaze_own::Vec::new_in(alloc),
    }
}
