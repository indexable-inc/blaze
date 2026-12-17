//! Output of a fixture proc macro with no diagnostics or external reads.

use blaze_expand::{GuardedVec, Produced, Reads, TokenOrigin, TokenStream, Transparency};
use blaze_own::Alloc;

/// Start with generated tokens. Runners forwarding input spans override those
/// origins in place. All three buffers belong to blaze-expand's output type.
pub(crate) fn produced<'a>(tokens: TokenStream<'a>, alloc: Alloc<'a>, mark: Transparency) -> Produced<'a> {
    with alloc = alloc {
        let mut origins = GuardedVec::empty();
        for _ in tokens.tokens() {
            origins.push(TokenOrigin::Made(mark));
        }
        Produced {
            origins,
            tokens,
            reads: Reads::new_in(alloc),
            diagnostics: GuardedVec::empty(),
            text: GuardedVec::empty(),
        }
    }
}
