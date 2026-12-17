use blaze_drive::Name;

/// One unit of the crate list, as a decision reads it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unit {
    /// Its `CrateScope` task's name.
    pub name: Name,
    /// The first 8 bytes of its crate key: whose cells a `NameCell` names.
    pub prefix: [u8; 8],
    /// Its cfg holds `test` (a test harness): ranked after every unit without.
    pub test: bool,
}
