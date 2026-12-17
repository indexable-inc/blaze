use blaze_own::{Alloc, DropWith, cap::String, replace_linear};

/// Keep the rendering buffer alive through writes, re-lexing and assertions.
pub(crate) struct ScratchText<'a>(pub(crate) String, Alloc<'a>);

impl<'a> ScratchText<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> Self {
        Self(String::new(), alloc)
    }
}

impl Drop for ScratchText<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.0, String::new()).drop_with(self.1);
    }
}
