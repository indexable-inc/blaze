//! The home's forms (AGENTS.md scope: "An old home after an upgrade is detected, reported and
//! rebuilt; nothing is migrated"). Everything under `.blaze` is derived data. A record is
//! found by a key that holds every form's magic (`tools`), so a record of another form is never
//! fetched, only made again. A file at a fixed path (`last`, `leaves`) is checked by its magic:
//! another form is reported in one line and rebuilt. Bytes that claim this build's form and are
//! malformed are refused by name (rule 3): only those.

use core::fmt;

use blaze_drive::{Kind, Tool};
use blaze_ids::ContentId;
use blaze_ids::producer::{Producers, Row};

/// A file at a fixed path whose bytes are another form than this build's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Older {
    pub file: &'static str,
    pub found: [u8; 4],
    pub writes: &'static [u8; 4],
}

impl fmt::Display for Older {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "`{}` is form ", self.file)?;
        for byte in self.found {
            write!(f, "{}", core::ascii::escape_default(byte))?;
        }
        f.write_str(", not this build's ")?;
        for byte in *self.writes {
            write!(f, "{}", core::ascii::escape_default(byte))?;
        }
        f.write_str(": rebuilding it")
    }
}

/// `bytes` when they are form `magic` (or too short to name a form, which the reader refuses
/// as torn); [`Older`] when their first four bytes name another.
pub fn current<'b>(file: &'static str, bytes: &'b [u8], magic: &'static [u8; 4]) -> Result<&'b [u8], Older> {
    if let &[a, b, c, d, ..] = bytes {
        let found = [a, b, c, d];
        if &found != magic {
            return Err(Older { file, found, writes: magic });
        }
    }
    Ok(bytes)
}

/// Record payload format versions mixed into each kind's [`Tool`] key so bumping any record
/// schema version immediately produces a distinct CAS key even when tests or tools construct
/// synthetic `Producers` (rule 21, rule 54).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct RecordVersions {
    pub(crate) items_record: u32,
    pub(crate) names_record: u32,
    pub(crate) scope_record: u32,
    pub(crate) body_scope: u32,
    pub(crate) held_bodies: u32,
    pub(crate) head_record: u32,
    pub(crate) extended_head_record: u32,
    pub(crate) tables_head: u32,
}

impl RecordVersions {
    /// Current compiled-in record schema versions across front-end record formats.
    pub(crate) const CURRENT: Self = Self {
        items_record: blaze_scope::items_record::VERSION,
        names_record: blaze_scope::names_record::VERSION,
        scope_record: blaze_scope::scope_record::VERSION,
        body_scope: blaze_scope::body_scope::BODY_SCOPE_VERSION,
        held_bodies: blaze_scope::held_bodies_record::VERSION,
        head_record: blaze_ladder::front2::head_record::VERSION,
        extended_head_record: blaze_ladder::front2::head_record::EXTENDED_HEAD_VERSION,
        tables_head: blaze_ladder::front2::tables::head::VERSION,
    };

    fn mix(self, kind: Kind, base: ContentId) -> ContentId {
        let mut h = blaze_ids::Hasher::new("blaze-cli kind record versions 1");
        h.id(&base);
        match kind {
            Kind::FileItems | Kind::Surface | Kind::Owners => {
                h.update(&self.items_record.to_le_bytes());
            }
            Kind::CrateScope | Kind::ModuleScope | Kind::Group => {
                h.update(&self.items_record.to_le_bytes())
                    .update(&self.names_record.to_le_bytes())
                    .update(&self.scope_record.to_le_bytes())
                    .update(&self.body_scope.to_le_bytes())
                    .update(&self.held_bodies.to_le_bytes());
            }
            Kind::Signature | Kind::ImplBucket => {
                h.update(&self.head_record.to_le_bytes())
                    .update(&self.extended_head_record.to_le_bytes())
                    .update(&self.tables_head.to_le_bytes())
                    .update(&self.items_record.to_le_bytes());
            }
            Kind::BodyCheck => {
                h.update(&self.head_record.to_le_bytes())
                    .update(&self.extended_head_record.to_le_bytes())
                    .update(&self.tables_head.to_le_bytes())
                    .update(&self.items_record.to_le_bytes())
                    .update(&self.body_scope.to_le_bytes())
                    .update(&self.held_bodies.to_le_bytes());
            }
            Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::Given | Kind::Test
            | Kind::MacroModule | Kind::Script | Kind::Expansion | Kind::Code | Kind::Lint
            | Kind::Links | Kind::Native => return base,
        }
        h.finish()
    }
}

/// Each kind's tool, by `Kind::index` (decision D105): the row of the producer that makes the
/// kind ([`row_of`]), its record schema versions ([`RecordVersions::CURRENT`]), and every drive
/// form. The certificate and the pointer keep the producers' digest's tool, which every producer
/// moves. The rule set that runs (the step's and `lints-add`'s, lints.rs `lints_of`;
/// `blaze_lint::RuleSet::id`) joins the `FileItems` tool (whether it lists lint units) and the
/// `Lint` tool (which rules a unit's findings are of): another step or another added rule is
/// another key for those two kinds alone (rule 65).
pub fn tools(producers: &Producers, lints: blaze_lint::RuleSet) -> [Tool; blaze_drive::key::KINDS] {
    tools_with_versions(producers, lints, RecordVersions::CURRENT)
}

pub(crate) fn tools_with_versions(
    producers: &Producers,
    lints: blaze_lint::RuleSet,
    versions: RecordVersions,
) -> [Tool; blaze_drive::key::KINDS] {
    let rules = lints.id();
    Kind::ALL.map(|kind| {
        let row = producers.row(row_of(kind)).0;
        let base = match kind {
            Kind::FileItems | Kind::Lint => {
                let mut chained = [0u8; 64];
                chained[..32].copy_from_slice(&row);
                chained[32..].copy_from_slice(&rules);
                ContentId::of("blaze-cli kind tool with lints 1", &chained)
            }
            Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::Given | Kind::Test
            | Kind::MacroModule | Kind::Script | Kind::Expansion | Kind::Code
            | Kind::Links | Kind::Native | Kind::Surface | Kind::Owners | Kind::CrateScope
            | Kind::ModuleScope | Kind::Group | Kind::Signature | Kind::ImplBucket
            | Kind::BodyCheck => ContentId::of("blaze-cli kind tool 1", &row),
        };
        with_forms(versions.mix(kind, base))
    })
}

/// The producer that makes each kind of record: one exhaustive match, so a new kind is placed
/// here or does not compile.
///
/// What keys each kind, and what that identity covers (rule 21: a key covers the code that made
/// its value; rule 52). Every producing function is in this crate, so its code runs over this
/// crate's whole dependency graph: the binary. Since 2026-11-17 every row is the binary's linker
/// id (producers.rs), so every kind's identity covers its producer. Before, the five source rows
/// were digests of named crates' closures (`[package.metadata.blaze] producer`: blaze-expand and
/// blaze-proc-macro `expander`, blaze-zir `lowering`, blaze-ladder `body-checker` and
/// `code-builder`, blaze-scope and blaze-world `names`, blaze-drive all five) plus this crate's
/// own files alone (`producer-own`), and none covered what its kind's maker ran:
///
/// | kind or key | row | made by (in blaze-cli) | ran outside its row before (examples) |
/// |---|---|---|---|
/// | CrateScope (ModuleScope, Group: no task today, work.rs `builds`) | Names | names.rs, names/scope.rs | blaze-ladder (`native_links::table_digest` is in the record, scope.rs); blaze-world's caller code; the `sandbox` feature (a build without it refuses the expansions one with it makes) |
/// | Expansion (no task today; kept expansions, blaze-expand `kept_key`, inside CrateScope) | Expander | macros.rs, macro_files | blaze-world, blaze-manifest; the `sandbox` feature |
/// | BodyCheck | BodyChecker | body_types.rs, body_types/ | blaze-lint, blaze-world (verdicts to findings) |
/// | Code (no task today); code records (blaze-ladder `ProducerId<CodeBuilder>`) | CodeBuilder | program.rs, run_parent.rs | this crate's features and profile |
/// | Units, UnitGraph, Fetch, FileItems, Surface, Signature, ImplBucket, Test, MacroModule, Owners, Script, Links, Native (`ProducerId<Whole>`), Given, Lint | Whole | work.rs and the drive | nothing: always the binary's id |
///
/// The new engine's tools (engine_store.rs `tools`) are these per kind, so the same holds there.
/// The separate rows are the seam for future per-function code identities. Today each row
/// derives from the running binary's build ID and build configuration.
pub fn row_of(kind: Kind) -> Row {
    match kind {
        Kind::Expansion => Row::Expander,
        Kind::BodyCheck => Row::BodyChecker,
        Kind::CrateScope | Kind::ModuleScope | Kind::Group => Row::Names,
        Kind::Code => Row::CodeBuilder,
        Kind::FileItems | Kind::Surface | Kind::Owners => Row::FileItems,
        Kind::Signature | Kind::ImplBucket => Row::Heads,
        Kind::Units | Kind::UnitGraph | Kind::Fetch | Kind::Given | Kind::Test => Row::Units,
        Kind::MacroModule | Kind::Script => Row::Scripts,
        Kind::Lint => Row::Lint,
        Kind::Links | Kind::Native => Row::Native,
    }
}

/// `id` chained with every form this build writes: a form's bump is a new key (rule 21).
fn with_forms(mut id: ContentId) -> Tool {
    for magic in blaze_drive::FORMATS.iter().map(|(_, magic)| *magic).chain([crate::sweep::LEAVES_MAGIC]) {
        let mut chained = [0u8; 36];
        chained[..32].copy_from_slice(&id.0);
        chained[32..].copy_from_slice(magic);
        id = ContentId::of("blaze-cli tool 2 form", &chained);
    }
    Tool(id)
}

#[cfg(test)]
mod tests {
    use super::{
        ContentId, Kind, Older, Producers, RecordVersions, Row, current, row_of, tools,
        tools_with_versions,
    };

    #[test]
    fn another_form_is_older_and_this_form_or_a_torn_one_is_read() {
        let older = current(blaze_paths::checkout::LEAVES, b"BCL1rest", b"BCL2");
        assert_eq!(older, Err(Older { file: blaze_paths::checkout::LEAVES, found: *b"BCL1", writes: b"BCL2" }));
        assert_eq!(
            older.map_err(|error| std::format!("{error}")),
            Err(std::format!("`{}` is form BCL1, not this build's BCL2: rebuilding it", blaze_paths::checkout::LEAVES))
        );
        assert_eq!(current("f", b"BCL2rest", b"BCL2"), Ok(&b"BCL2rest"[..]));
        assert_eq!(current("f", b"BC", b"BCL2"), Ok(&b"BC"[..]), "too short to name a form: the reader refuses it");
    }

    /// Only build-bound producers change keys across otherwise identical images.
    #[test]
    fn kind_and_engine_keys_follow_their_stage_across_builds() -> Result<(), &'static str> {
        let rules = crate::lints::Lints::NONE.rules;
        let check = |table: fn(&[u8]) -> Result<Producers, &'static str>, stable: bool| {
            let one = tools(&table(b"one build")?, rules);
            let other = tools(&table(b"another build")?, rules);
            assert_eq!(one, tools(&table(b"one build")?, rules));
            let first = crate::engine_store::tools(&one);
            let second = crate::engine_store::tools(&other);
            for kind in Kind::ALL {
                let i = kind.index();
                assert_ne!(row_of(kind), Row::Whole, "{kind:?}");
                assert_eq!(one[i] == other[i], stable, "{kind:?}");
                assert_eq!(first.0[i] == second.0[i], stable, "engine {kind:?}");
            }
            Ok(())
        };
        check(|id| Ok(Producers::of_build(id)), false)?;
        check(crate::producers::table, option_env!("BLAZE_STAGE_SCHEMA").is_some())
    }

    /// Rule 21 / Rule 54 proof: bumping any record format `VERSION` (`items_record::VERSION`,
    /// `names_record::VERSION`, `scope_record::VERSION`, `body_scope::BODY_SCOPE_VERSION`,
    /// `head_record::VERSION`, `extended_head_record`, `tables::head::VERSION`) moves the exact
    /// CAS keys that read or write that format, including `Kind::FileItems`.
    #[test]
    fn bumping_record_versions_moves_file_items_and_neighboring_keys() -> Result<(), &'static str> {
        let producers = crate::producers::table(b"version-check")?;
        let rules = crate::lints::Lints::NONE.rules;
        let base = tools_with_versions(&producers, rules, RecordVersions::CURRENT);
        assert_eq!(base, tools(&producers, rules));

        let file_name = blaze_drive::Name::file(b"crates/blaze-scope/src/items_record.rs");
        let file_src = ContentId::of("version test file", b"pub const VERSION: u32 = 22;");
        let base_file_key = blaze_drive::key::task_key(base[Kind::FileItems.index()], file_name, &file_src);

        let bumped_items = tools_with_versions(
            &producers,
            rules,
            RecordVersions { items_record: RecordVersions::CURRENT.items_record + 1, ..RecordVersions::CURRENT },
        );
        let bumped_file_key =
            blaze_drive::key::task_key(bumped_items[Kind::FileItems.index()], file_name, &file_src);
        assert_ne!(
            base_file_key, bumped_file_key,
            "Rule 21: changing items_record::VERSION must change the FileItems CAS key"
        );
        for kind in [
            Kind::FileItems,
            Kind::Surface,
            Kind::Owners,
            Kind::CrateScope,
            Kind::Signature,
            Kind::ImplBucket,
            Kind::BodyCheck,
        ] {
            assert_ne!(
                base[kind.index()],
                bumped_items[kind.index()],
                "Rule 21: changing items_record::VERSION must move {kind:?}"
            );
        }

        let bumped_head = tools_with_versions(
            &producers,
            rules,
            RecordVersions { head_record: RecordVersions::CURRENT.head_record + 1, ..RecordVersions::CURRENT },
        );
        for kind in [Kind::Signature, Kind::ImplBucket, Kind::BodyCheck] {
            assert_ne!(
                base[kind.index()],
                bumped_head[kind.index()],
                "Rule 21: changing head_record::VERSION must move {kind:?}"
            );
        }
        assert_eq!(
            base[Kind::FileItems.index()],
            bumped_head[Kind::FileItems.index()],
            "changing head_record::VERSION leaves FileItems tool warm"
        );

        let bumped_tables = tools_with_versions(
            &producers,
            rules,
            RecordVersions { tables_head: RecordVersions::CURRENT.tables_head + 1, ..RecordVersions::CURRENT },
        );
        for kind in [Kind::Signature, Kind::ImplBucket, Kind::BodyCheck] {
            assert_ne!(
                base[kind.index()],
                bumped_tables[kind.index()],
                "Rule 21: changing tables::head::VERSION must move {kind:?}"
            );
        }

        let bumped_names = tools_with_versions(
            &producers,
            rules,
            RecordVersions { names_record: RecordVersions::CURRENT.names_record + 1, ..RecordVersions::CURRENT },
        );
        assert_ne!(base[Kind::CrateScope.index()], bumped_names[Kind::CrateScope.index()]);

        let bumped_scope = tools_with_versions(
            &producers,
            rules,
            RecordVersions { scope_record: RecordVersions::CURRENT.scope_record + 1, ..RecordVersions::CURRENT },
        );
        assert_ne!(base[Kind::CrateScope.index()], bumped_scope[Kind::CrateScope.index()]);

        let bumped_body_scope = tools_with_versions(
            &producers,
            rules,
            RecordVersions { body_scope: RecordVersions::CURRENT.body_scope + 1, ..RecordVersions::CURRENT },
        );
        assert_ne!(base[Kind::CrateScope.index()], bumped_body_scope[Kind::CrateScope.index()]);
        assert_ne!(base[Kind::BodyCheck.index()], bumped_body_scope[Kind::BodyCheck.index()]);

        let bumped_held_bodies = tools_with_versions(
            &producers,
            rules,
            RecordVersions { held_bodies: RecordVersions::CURRENT.held_bodies + 1, ..RecordVersions::CURRENT },
        );
        for kind in [Kind::CrateScope, Kind::ModuleScope, Kind::Group, Kind::BodyCheck] {
            assert_ne!(base[kind.index()], bumped_held_bodies[kind.index()]);
        }
        Ok(())
    }
}
