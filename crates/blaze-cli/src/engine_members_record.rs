//! Project held member files into the CLI's head subjects.

pub(crate) use blaze_cli_records::engine_members_record::{
    CONTENT_STABLE_SERIAL, CutScopeMember, EveryMember, Header, Held, HeldMember, Member,
    MemberState, MembersRefused, RefusedWhy, SetupInputs, StandingMembers, View, Writer,
};

use crate::engine_heads::{Subject, SubjectFile};

/// Resolve the signature while the borrowed record path is still available.
#[cfg_attr(not(test), expect(dead_code, reason = "eager subject constructor for non-'static views"))]
pub(crate) fn subject(held: &Held<'_>, prefix: [u8; 8]) -> Subject {
    Subject {
        prefix,
        file: held.file,
        slot: held.slot,
        signature_file: SubjectFile::Resolved(crate::signature::SignatureFile::new(held.path)),
        entries: held.entries,
    }
}

/// Borrow the cached record path so standing members only hash files queried later.
pub(crate) fn subject_lazy(held: &Held<'static>, prefix: [u8; 8]) -> Subject {
    Subject {
        prefix,
        file: held.file,
        slot: held.slot,
        signature_file: SubjectFile::Path(held.path),
        entries: held.entries,
    }
}

#[test]
fn lazy_subject_preserves_the_record_path_until_resolution() {
    use blaze_drive::{Kind, Name};
    use blaze_ids::ContentId;

    let held = Held {
        file: 2,
        slot: Name::new(Kind::FileItems, ContentId([3; 32])),
        path: b"src/lib.rs",
        entries: ContentId([4; 32]),
    };
    let lazy = subject_lazy(&held, [5; 8]);
    assert!(matches!(lazy.signature_file, SubjectFile::Path(path) if path == held.path));
    assert!(lazy == subject(&held, [5; 8]));
}
