//! Stable start-list names shared by the launcher and the store.

use blaze_ids::ContentId;

/// The domain of a list name's key.
const NAME_DOMAIN: &str = "blaze-cli start list name 1";

/// The CodeBuilder identity with the same target, ABI, edition, toolchain and
/// settings as an emitted record. Fix the per-instance fields as in LtoProducerId
/// so new builder inputs automatically partition launch descriptors too.
pub fn semantic_producer(builder: &blaze_ladder::code_records::Builder) -> ContentId {
    use blaze_ladder::code_records::{KeyParts, code_key};
    let fixed = KeyParts {
        symbol: blaze_code::record::Symbol([0; 32]),
        body: ContentId([0; 32]),
        ground: ContentId([0; 32]),
    };
    code_key(&fixed, builder).0
}

/// A launch descriptor's store name, also used for its program root.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ListName(pub ContentId);

impl ListName {
    /// Bind the checked answer and code-generation inputs before PgoKeyBundle
    /// specializes the name. A different generation cannot replace this list.
    pub fn for_launch(
        program_root: &str,
        certificate: &impl AsRef<[u8; 32]>,
        builder: &blaze_ladder::code_records::Builder,
    ) -> ListName {
        let mut launch = blaze_ids::Hasher::new("blaze run launch descriptor 1");
        launch.part(program_root.as_bytes());
        launch.part(certificate.as_ref());
        launch.id(&semantic_producer(builder));
        Self::of(&launch.finish())
    }

    /// Name an already-derived shape, including a witness-specialized descriptor.
    pub fn of(shape: &ContentId) -> ListName {
        ListName(ContentId::of(NAME_DOMAIN, &shape.0))
    }

    /// Recover a previous descriptor's name from a hint. Its certificate
    /// still has to be checked by `ListView::under` before placement.
    pub fn from_id(id: ContentId) -> ListName {
        ListName(id)
    }

    /// The name's key used to derive the program root.
    pub fn id(&self) -> ContentId {
        self.0
    }
}
