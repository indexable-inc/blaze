//! Public writers pass NoPlant. Each negative control supplies its own bug to one export.

pub(crate) use blaze_own::planted::{NoPlant, Planted};
use blaze_own::planted::Plants;

/// A bug a control plants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plant {
    /// The Mach-O writer computes the code signature's page hashes before it writes the last
    /// chained-fixup slot.
    SignBeforeLastFixup,
    /// The x86-64 ELF writer stamps `EM_AARCH64` instead of `EM_X86_64` in `e_machine`.
    WrongElfMachine,
    /// The x86-64 ELF writer emits AArch64 dynamic relocation codes in `.rela.dyn`.
    WrongElfRelocArch,
    /// Reloc-normalized ICF skips checking relocation target equivalence, folding functions that call/reference different targets.
    MergeNonIdenticalIcf,
    /// The writer adds eight to the first Mach-O rebase target or ELF relative relocation addend.
    CorruptRelocAddend,
}

impl Plants for Plant {}
