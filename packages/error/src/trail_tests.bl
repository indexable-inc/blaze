use core::fmt;

use super::{
    ErasedError, ErrorFix, ErrorMeta, ErrorTrail, Fault, FieldValue, FieldVisitor, Retry,
    Traced, TracedResultExt, TrailCheckpoint, TrailError, TrailField, TrailId, TrailResultExt, collect_all,
    render_agent, render_human, with_scope,
};
use blaze_secret::SecretBytes as Secret;

type Buf = blaze_own::FixedString<4096>;

struct Busy {
    token: Secret<8>,
    retry: Retry,
}

impl ErrorMeta for Busy {
    fn fault(&self) -> Fault {
        Fault::Overload
    }

    fn error_name(&self) -> &'static str {
        "Busy"
    }

    fn summary(&self) -> &'static str {
        "Queue full"
    }

    fn retry(&self) -> Retry {
        self.retry
    }

    fn fix(&self) -> Option<ErrorFix> {
        Some(ErrorFix {
            summary: "Lower concurrency",
            replacement: Some("jobs=2"),
            expected: Some("2"),
            found: Some("8"),
        })
    }

    fn visit_fields(&self, visitor: &mut dyn FieldVisitor) -> fmt::Result {
        visitor.field(TrailField::new("token", &self.token))?;
        visitor.field(TrailField::new("jobs", FieldValue::U64(8)))?;
        visitor.field(TrailField::new("delta", FieldValue::I64(-6)))?;
        visitor.field(TrailField::new("local", FieldValue::Bool(true)))?;
        visitor.field(TrailField::new("queue", FieldValue::Text("a\"\nb")))
    }
}

#[test]
fn checkpoint_reclaims_all_three_spans_and_rejects_stale_links() -> Result<(), TrailError> {
    assert_eq!(size_of::<TrailId>(), 4);
    assert_eq!(size_of::<TrailCheckpoint>(), 16);
    let mut trail = ErrorTrail::<2>::default();
    let leaf = trail.push(TrailId::NONE, "leaf", &[], &[])?;
    let cp = trail.checkpoint();
    let field = TrailField::new("attempt", FieldValue::U64(7));
    assert_eq!(trail.push(leaf, "big", &[field; 3], &[]), Err(TrailError::FieldsFull));
    assert_eq!(trail.push(leaf, "big", &[field], &[leaf; 3]), Err(TrailError::ChildrenFull));
    assert_eq!(trail.checkpoint(), cp);

    for _ in 0..100 {
        let join = trail.push(leaf, "join", &[field; 2], &[leaf; 2])?;
        let frame = trail.frame(join).ok_or(TrailError::InvalidId(join))?;
        assert_eq!(frame.fields, &[field; 2]);
        assert_eq!(frame.children, &[leaf; 2]);
        assert_eq!(frame.parent, leaf);
        assert_eq!(trail.push(join, "full", &[], &[]), Err(TrailError::FramesFull));
        let retired = trail.checkpoint();
        trail.rewind(cp)?;
        assert!(trail.frame(join).is_none());
        assert_eq!(trail.push(join, "stale", &[], &[]), Err(TrailError::InvalidId(join)));
        let next = trail.push(leaf, "next", &[], &[])?;
        assert_ne!(join, next);
        assert_eq!(trail.rewind(retired), Err(TrailError::InvalidCheckpoint));
        trail.rewind(cp)?;
    }
    assert_eq!(trail.frame(leaf).map(|frame| frame.operation), Some("leaf"));
    Ok(())
}

#[test]
fn rewind_rejects_a_foreign_checkpoint_with_a_matching_prefix() -> Result<(), TrailError> {
    let mut trail_a = ErrorTrail::<2>::with_tag(1);
    let mut trail_b = ErrorTrail::<2>::with_tag(2);
    let first_a = trail_a.push(TrailId::NONE, "a", &[], &[])?;
    let first_b = trail_b.push(TrailId::NONE, "b", &[], &[])?;
    assert_eq!(first_a, first_b);

    let foreign = trail_a.checkpoint();
    let prefix = trail_b.checkpoint();
    assert_eq!(trail_b.rewind(foreign), Err(TrailError::InvalidCheckpoint));
    assert_eq!(trail_b.checkpoint(), prefix);

    let tail = trail_b.push(first_b, "tail", &[], &[])?;
    let before = trail_b.checkpoint();
    assert_eq!(trail_b.rewind(foreign), Err(TrailError::InvalidCheckpoint));
    assert_eq!(trail_b.checkpoint(), before);
    assert_eq!(trail_b.frame(tail).map(|frame| frame.operation), Some("tail"));
    Ok(())
}

#[test]
fn successful_scope_and_note_skip_fields_and_storage() {
    let mut trail = ErrorTrail::<2>::default();
    let empty = trail.checkpoint();
    let mut scope_called = false;
    let mut note_called = false;
    let result = with_scope(
        &mut trail,
        "configure",
        || {
            scope_called = true;
            []
        },
        |trail| Ok::<_, Fault>(42).with_trail_lazy(trail, "parse", || {
            note_called = true;
            []
        }),
    );
    let result = result.note(&mut trail, "start", || {
        note_called = true;
        []
    });
    assert_eq!(result, Ok(42));
    assert!(!scope_called && !note_called);
    assert_eq!(trail.checkpoint(), empty);
}

#[test]
fn scope_adds_one_frame_above_the_failing_leaf() -> Result<(), TrailError> {
    let mut trail = ErrorTrail::<4>::default();
    let token = Secret::new(*b"PASSWORD");
    let mut note_line = 0;
    let scope_line = line!() + 1;
    let result: Result<(), Traced<Fault>> = trail.with_scope(
        "configure",
        || [TrailField::new("service", FieldValue::Text("api")), TrailField::new("token", &token)],
        |trail| {
            Ok::<_, Fault>(()).with_trail_lazy(trail, "read", || [])?;
            note_line = line!() + 1;
            Err::<(), _>(Fault::Caller).with_trail_lazy(trail, "parse", || {
                [TrailField::new("field", FieldValue::Text("port")), TrailField::new("key", &token)]
            })?;
            Ok(())
        },
    );
    let Err(failure) = result else { panic!("expected failure") };
    assert_eq!(failure.error, Fault::Caller);
    assert_eq!(failure.trail_error, None);
    let id = failure.trail_id;
    let scope = trail.frame(id).ok_or(TrailError::InvalidId(id))?;
    let note = trail.frame(scope.parent).ok_or(TrailError::InvalidId(scope.parent))?;
    assert_eq!(note.parent, TrailId::NONE);
    for (frame, operation, line, key, text, secret) in [
        (scope, "configure", scope_line, "service", "api", "token"),
        (note, "parse", note_line, "field", "port", "key"),
    ] {
        assert_eq!(frame.operation, operation);
        assert_eq!(frame.location.file(), file!());
        assert_eq!(frame.location.line(), line);
        assert!(frame.location.column() > 0);
        assert_eq!(frame.fields, &[
            TrailField::new(key, FieldValue::Text(text)),
            TrailField::new(secret, FieldValue::Redacted),
        ]);
    }
    Ok(())
}

#[test]
fn note_extends_a_translated_failure() -> Result<(), TrailError> {
    let mut trail = ErrorTrail::<2>::default();
    let leaf = Err::<(), _>("denied").with_trail_lazy(&mut trail, "read", || []);
    let Err(leaf) = leaf else { panic!("expected leaf") };
    let parent = leaf.trail_id;
    let translated = Err::<(), _>(leaf.into_domain(|_| Fault::Auth));
    let field = TrailField::new("attempt", FieldValue::U64(2));
    let line = line!() + 1;
    let result: Result<(), Traced<Fault, &str>> = translated.note(&mut trail, "login", || [field]);
    let Err(failure) = result else { panic!("expected failure") };
    assert_eq!(failure.error, Fault::Auth);
    assert_eq!(failure.cause, "denied");
    assert_eq!(failure.trail_error, None);
    let id = failure.trail_id;
    let frame = trail.frame(id).ok_or(TrailError::InvalidId(id))?;
    assert_eq!(frame.operation, "login");
    assert_eq!(frame.location.line(), line);
    assert_eq!(frame.fields, &[field]);
    assert_eq!(frame.parent, parent);
    assert_eq!(trail.frame(parent).map(|leaf| leaf.operation), Some("read"));
    Ok(())
}

#[test]
fn full_scope_preserves_the_leaf_and_translated_cause() {
    let mut trail = ErrorTrail::<1>::default();
    let result = with_scope(&mut trail, "configure", || [], |trail| {
        Err::<(), _>("denied")
            .with_trail_lazy(trail, "read", || [])
            .map_err(|e| e.into_domain(|_| Fault::Auth))
    });
    let Err(failure) = result else { panic!("expected failure") };
    assert_eq!(failure.error, Fault::Auth);
    assert_eq!(failure.cause, "denied");
    assert_eq!(failure.trail_error, Some(TrailError::FramesFull));
    assert_eq!(trail.frame(failure.trail_id).map(|frame| frame.operation), Some("read"));
}

#[test]
fn translation_retains_leaf_and_call_site() {
    struct Cause(&'static str);

    let mut trail = ErrorTrail::new();
    let cp = trail.checkpoint();
    assert_eq!(Ok::<_, u8>(9).with_trail(&mut trail, "unused", &[]), Ok(9));
    assert_eq!(trail.checkpoint(), cp);
    let Err(leaf) = Err::<(), _>(Cause("denied")).with_trail(&mut trail, "read", &[]) else {
        panic!("expected failure");
    };
    let id = leaf.trail_id;
    let translated = leaf.into_domain(|cause| {
        assert_eq!(cause.0, "denied");
        Fault::Auth
    });
    assert_eq!(translated.error, Fault::Auth);
    assert_eq!(translated.cause.0, "denied");
    assert_eq!(translated.trail_id, id);
    assert_eq!(translated.trail_error, None);
    let Some(frame) = trail.frame(id) else { panic!("missing leaf") };
    assert_eq!(frame.location.file(), file!());
    assert_eq!(frame.operation, "read");
}

#[test]
fn join_keeps_every_failure_even_when_storage_runs_out() -> Result<(), TrailError> {
    let mut trail = ErrorTrail::<3>::default();
    let Err(bag) = collect_all(&mut trail, "validate", [Err(3), Ok(()), Err(5)], |step, trail| {
        step.with_trail(trail, "check", &[])
    }) else { panic!("expected failures") };
    let [Some(first), None, Some(last)] = bag.errors else { panic!("wrong input slots") };
    assert_eq!((first.error, last.error), (3, 5));
    let root = bag.trail_id?;
    let frame = trail.frame(root).ok_or(TrailError::InvalidId(root))?;
    assert_eq!(frame.children, &[first.trail_id, last.trail_id]);
    let cp = trail.checkpoint();
    assert_eq!(collect_all(&mut trail, "pass", [1, 2], |_, trail| {
        Ok::<(), u8>(()).with_trail(trail, "check", &[])
    }), Ok(()));
    assert_eq!(trail.checkpoint(), cp);
    let Err(full) = collect_all(&mut trail, "full", [6, 7], |code, trail| {
        Err(code).with_trail(trail, "check", &[])
    }) else { panic!("expected failures") };
    assert_eq!(full.trail_id, Err(TrailError::FramesFull));
    let [Some(a), Some(b)] = full.errors else { panic!("lost failures") };
    assert_eq!((a.error, b.error), (6, 7));
    assert_eq!(a.trail_error, Some(TrailError::FramesFull));
    assert_eq!(b.trail_error, Some(TrailError::FramesFull));
    Ok(())
}

#[test]
fn join_keeps_unrecorded_failures_without_child_links() -> Result<(), TrailError> {
    let mut trail = ErrorTrail::<1>::default();
    let fields = [TrailField::new("attempt", FieldValue::U64(1)); 2];
    let Err(bag) = collect_all(&mut trail, "validate", [3, 5], |code, trail| {
        Err(code).with_trail(trail, "check", &fields)
    }) else { panic!("expected failures") };
    let [Some(first), Some(last)] = bag.errors else { panic!("lost failures") };
    assert_eq!((first.error, last.error), (3, 5));
    for failure in [first, last] {
        assert_eq!(failure.trail_id, TrailId::NONE);
        assert_eq!(failure.trail_error, Some(TrailError::FieldsFull));
    }
    let root = bag.trail_id?;
    let frame = trail.frame(root).ok_or(TrailError::InvalidId(root))?;
    assert!(frame.children.is_empty());
    Ok(())
}

#[test]
fn rewound_root_renders_a_complete_stale_diagnostic() -> Result<(), TrailError> {
    let err = Busy { token: Secret::new(*b"PASSWORD"), retry: Retry::No };
    let mut trail = ErrorTrail::<1>::default();
    let cp = trail.checkpoint();
    let stale = trail.push(TrailId::NONE, "retired", &[], &[])?;
    trail.rewind(cp)?;
    let replacement = trail.push(TrailId::NONE, "new frame", &[], &[])?;
    assert_ne!(stale, replacement);

    let mut agent = Buf::new();
    let mut human = Buf::new();
    assert_eq!(render_agent(&err, stale, &trail, &mut agent), Ok(()));
    assert_eq!(render_human(&err, stale, &trail, &mut human), Ok(()));
    assert!(agent.ends_with(" trail_id: 1 trail: [] trail_stale: 1}\n"));
    let alloc = blaze_own::testing::heap().alloc();
    assert!(blaze_tab::read(agent.as_bytes(), blaze_tab::Limits::SHIPPED, alloc).is_ok());
    assert!(human.ends_with("  trail unavailable (#1)\n"));
    assert!(!human.contains("Trail #"));
    assert!(!human.contains("new frame"));
    Ok(())
}

#[test]
fn both_formats_redact_and_emit_only_reachable_frames_once() -> Result<(), TrailError> {
    let err = Busy { token: Secret::new(*b"PASSWORD"), retry: Retry::AfterMs(25) };
    let mut trail = ErrorTrail::new();
    let fields = [TrailField::new("credential", &err.token)];
    let shared = trail.push(TrailId::NONE, "connect", &fields, &[])?;
    let left = trail.push(shared, "read", &[], &[])?;
    let unrelated = trail.push(TrailId::NONE, "unrelated", &[], &[])?;
    let right = trail.push(shared, "write", &[], &[])?;
    let children = [TrailId::NONE, left, TrailId::NONE, right, TrailId::NONE];
    let root = trail.push(TrailId::NONE, "both", &[], &children)?;
    let frame = trail.frame(root).ok_or(TrailError::InvalidId(root))?;
    assert_eq!(frame.children, &[left, right]);
    assert!(trail.frame(unrelated).is_some());
    let mut agent = Buf::new();
    let mut human = Buf::new();
    assert_eq!(render_agent(&err, root, &trail, &mut agent), Ok(()));
    assert_eq!(render_human(&err, root, &trail, &mut human), Ok(()));
    for text in [&agent, &human] {
        assert!(!text.contains("PASSWORD"));
        assert!(!text.contains("unrelated"));
        assert_eq!(text.matches("[REDACTED]").count(), 2);
        assert_eq!(text.matches("connect").count(), 1);
        for part in ["Busy", "Queue full", "Lower concurrency", "jobs=2", "both", "read", "write"] {
            assert!(text.contains(part));
        }
    }
    assert!(agent.contains("fault: overload http_status: 503 exit_code: 75"));
    assert!(agent.contains("retry: after_ms retry_ms: 25"));
    assert!(agent.contains("children: [2 4]"));
    assert!(agent.contains("expected: \"2\" found: \"8\""));
    assert!(agent.contains("type: i64 value: -6"));
    assert!(agent.contains("type: bool value: true"));
    assert!(agent.contains("type: u64 value: 8"));
    assert!(human.starts_with("Busy [overload]\n"));
    assert!(human.contains("after 25 ms"));
    assert!(human.contains("Children       #2 #4"));
    assert!(!human.contains("#0"));
    let alloc = blaze_own::testing::heap().alloc();
    assert!(blaze_tab::read(agent.as_bytes(), blaze_tab::Limits::SHIPPED, alloc).is_ok());
    Ok(())
}

#[test]
fn both_formats_preserve_integer_limits_and_escape_text() -> Result<(), TrailError> {
    let err = Busy { token: Secret::new(*b"PASSWORD"), retry: Retry::No };
    let mut trail = ErrorTrail::<4>::default();
    let fields = [
        TrailField::new("maximum", FieldValue::U64(u64::MAX)),
        TrailField::new("minimum", FieldValue::I64(i64::MIN)),
        TrailField::new("zero", FieldValue::U64(0)),
        TrailField::new("path", FieldValue::Text(r#"it's "a\b""#)),
    ];
    let id = trail.push(TrailId::NONE, "limits", &fields, &[])?;
    let mut agent = Buf::new();
    let mut human = Buf::new();
    assert_eq!(render_agent(&err, id, &trail, &mut agent), Ok(()));
    assert_eq!(render_human(&err, id, &trail, &mut human), Ok(()));
    assert!(agent.contains("u64 value: 18446744073709551615}"));
    assert!(agent.contains("i64 value: -9223372036854775808}"));
    assert!(agent.contains("u64 value: 0}"));
    assert!(agent.contains(r#"text value: "it's \"a\\b\""}"#));
    assert!(human.contains("  maximum        18446744073709551615\n"));
    assert!(human.contains("  minimum        -9223372036854775808\n"));
    assert!(human.contains("  zero           0\n"));
    assert!(human.contains(r#"  path           it\'s \"a\\b\""#));
    Ok(())
}

#[test]
fn erased_metadata_survives_a_dynamic_boundary() -> Result<(), TrailError> {
    let mut trail = ErrorTrail::new();
    let id = trail.push(TrailId::NONE, "request", &[], &[])?;
    for (retry, wire) in [(Retry::Immediate, "retry: immediate "), (Retry::No, "retry: no ")] {
        let err = Busy { token: Secret::new(*b"PASSWORD"), retry };
        let dynamic: &dyn ErrorMeta = &err;
        let erased = ErasedError::from_meta(dynamic, id);
        assert_eq!(erased.error_name(), "Busy");
        assert_eq!(erased.fault(), Fault::Overload);
        assert_eq!(erased.retry(), retry);
        assert_eq!(erased.fix(), err.fix());
        assert_eq!(erased.trail_id, id);
        let mut text = Buf::new();
        assert_eq!(fmt::write(&mut text, format_args!("{erased}")), Ok(()));
        assert_eq!(text.as_str(), "Queue full");
        text.clear();
        assert_eq!(fmt::write(&mut text, format_args!("{erased:?}")), Ok(()));
        assert!(!text.contains("PASSWORD"));
        text.clear();
        assert_eq!(render_agent(&erased, erased.trail_id, &trail, &mut text), Ok(()));
        assert!(text.contains(wire));
        assert!(text.contains("request"));
    }
    Ok(())
}

#[test]
fn empty_trails_and_writer_failures() {
    struct Missing;
    impl ErrorMeta for Missing {
        fn fault(&self) -> Fault {
            Fault::NotFound
        }

        fn error_name(&self) -> &'static str {
            "Missing"
        }
    }

    struct Refuse;
    impl fmt::Write for Refuse {
        fn write_str(&mut self, _text: &str) -> fmt::Result {
            Err(fmt::Error)
        }
    }

    let trail = ErrorTrail::<0>::default();
    let mut text = Buf::new();
    assert_eq!(render_agent(&Missing, TrailId::NONE, &trail, &mut text), Ok(()));
    assert!(text.contains("retry: no fields: [] trail_id: 0 trail: []"));
    assert!(!text.contains("fix:"));
    assert_eq!(render_agent(&Missing, TrailId::NONE, &trail, &mut Refuse), Err(fmt::Error));
    assert_eq!(render_human(&Missing, TrailId::NONE, &trail, &mut Refuse), Err(fmt::Error));
}
