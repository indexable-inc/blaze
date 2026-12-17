//! Comprehensive unit tests and `blaze-sim` property tests for `blaze-vim`.

use blaze_own::Alloc;
use blaze_sim::{Broken, Config, check};

use crate::{
    BuiltinObjects, ChainObjects, CursorShape, KeyCode, KeyEvent, Mode, MotionKind, ObjectScope,
    OwnedBuf, ShellObjects, Span, TextBuffer, TextObjectResolver, VimMachine, VimOpts,
};

fn test_alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn feed_str<B: TextBuffer, O: TextObjectResolver>(
    vim: &mut VimMachine<'_>,
    buf: &mut B,
    objs: &O,
    seq: &str,
) {
    let mut chars = seq.chars();
    while let Some(ch) = chars.next() {
        if ch == '\x1b' {
            vim.feed(KeyEvent::key(KeyCode::Escape), buf, objs);
        } else if ch == '\x12' {
            vim.feed(KeyEvent::ctrl('r'), buf, objs);
        } else if vim.mode() == Mode::Insert {
            let ev = KeyEvent::char(ch);
            vim.feed(ev, buf, objs);
            let mut tmp = [0u8; 4];
            let s = ch.encode_utf8(&mut tmp);
            let pos = vim.cursor();
            buf.replace_range(pos, pos, s);
            vim.set_cursor(buf.text(), pos + s.len());
        } else {
            vim.feed(KeyEvent::char(ch), buf, objs);
        }
    }
}

#[test]
fn bounded_history_releases_evicted_snapshots_and_discarded_redo() {
    let counting = blaze_own::testing::Counting::new(test_alloc());
    let erased = blaze_own::Erased::new(&counting);
    {
        let alloc = erased.handle();
        let mut buf = OwnedBuf::try_from_str_in("a", alloc).expect("buffer allocation");
        let mut vim = VimMachine::new(VimOpts { max_undo: 2, ..VimOpts::default() }, alloc);
        for text in ["bb", "ccc", "dddd"] {
            vim.checkpoint_undo(buf.text());
            buf.replace_range(0, buf.text().len(), text);
        }
        assert!(vim.undo(&mut buf));
        assert_eq!(buf.text(), "ccc");
        assert!(vim.undo(&mut buf));
        assert_eq!(buf.text(), "bb");
        assert!(!vim.undo(&mut buf));
        assert!(vim.redo(&mut buf));
        assert_eq!(buf.text(), "ccc");
        vim.checkpoint_undo(buf.text());
        assert!(!vim.redo(&mut buf));
        feed_str(&mut vim, &mut buf, &BuiltinObjects, "x.vp");
        vim.reset_for_new_buffer();
        assert!(!vim.undo(&mut buf));
    }
    counting.assert_empty();
}

#[test]
fn standard_motions_operators_text_objects_undo_and_dot_repeat() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("echo \"hello world\" | sort-by (size)", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);

    // `ci"` changes inside quotes even when cursor starts before the quote!
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "ci\"blaze\x1b");
    assert_eq!(buf.as_str(), "echo \"blaze\" | sort-by (size)");
    assert_eq!(vim.mode(), Mode::Normal);
    assert_eq!(vim.cursor_shape(), CursorShape::Block);

    // `u` undoes cleanly, `Ctrl+R` redoes cleanly.
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "u");
    assert_eq!(buf.as_str(), "echo \"hello world\" | sort-by (size)");
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "\x12");
    assert_eq!(buf.as_str(), "echo \"blaze\" | sort-by (size)");

    // `f(` jumps to `(`, `ci(` changes inside parens, then `0` jumps home.
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "f(ci(modified\x1b");
    assert_eq!(buf.as_str(), "echo \"blaze\" | sort-by (modified)");

    // `da(` deletes balanced parens and their contents.
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "da(");
    assert_eq!(buf.as_str(), "echo \"blaze\" | sort-by ");

    // `.` dot-repeat replays last change on another word!
    let mut b2 = OwnedBuf::try_from_str_in("alpha beta gamma", alloc).expect("buffer allocation");
    let mut v2 = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut v2, &mut b2, &BuiltinObjects, "ciwONE\x1bw.");
    assert_eq!(b2.as_str(), "ONE ONE gamma");
    assert!(v2.undo(&mut b2));
    assert_eq!(b2.as_str(), "ONE beta gamma");
}

#[test]
fn host_only_insert_cannot_replay_just_the_change_deletion() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("one two", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &ShellObjects, "ciw");
    buf.replace_range(0, 0, "猫");
    vim.set_cursor(buf.text(), "猫".len());
    feed_str(&mut vim, &mut buf, &ShellObjects, "\x1bw.");
    assert_eq!(buf.text(), "猫 two");
}

#[test]
fn dot_skips_backspace_that_did_nothing_at_buffer_start() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("one two", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "ciw");
    vim.feed(KeyEvent::key(KeyCode::Backspace), &mut buf, &BuiltinObjects);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "X\x1bw.");
    assert_eq!(buf.text(), "X X");
}

#[test]
fn counted_replace_preserves_short_line_and_undo_history() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("猫\nabc", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "2rX");
    assert_eq!(buf.text(), "猫\nabc");
    assert!(!vim.undo(&mut buf));
}

#[test]
fn modified_keys_and_unicode_case_changes_preserve_motion_target() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("Kabc", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts { max_undo: 0, ..VimOpts::default() }, alloc);
    let mut alt_x = KeyEvent::char('x');
    alt_x.mods.alt = true;
    assert_eq!(vim.feed(alt_x, &mut buf, &BuiltinObjects), crate::Outcome::PassThrough);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "~v");
    vim.feed(KeyEvent::ctrl('d'), &mut buf, &BuiltinObjects);
    assert_eq!(buf.text(), "kabc");
    assert_eq!(vim.cursor(), 1);
    assert!(!vim.undo(&mut buf));
}

#[test]
fn modified_motion_cancels_delete_and_extreme_paste_is_atomic() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("abc", alloc).expect("buffer allocation");
    let opts = VimOpts { max_count: usize::MAX, ..VimOpts::default() };
    let mut vim = VimMachine::new(opts, alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "d");
    assert_eq!(vim.feed(KeyEvent::ctrl('w'), &mut buf, &BuiltinObjects), crate::Outcome::PassThrough);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "yy99999999p");
    assert_eq!(buf.text(), "abc");
    assert!(!vim.undo(&mut buf));
}

#[test]
fn quote_object_past_thirty_two_pairs() {
    let text = concat!(
        "'' '' '' '' '' '' '' '' '' '' '' '' '' '' '' '' ",
        "'' '' '' '' '' '' '' '' '' '' '' '' '' '' '' '' '猫'",
    );
    let cursor = text.len() - 1;
    let (span, _) = BuiltinObjects.resolve(text, cursor, ObjectScope::Inner, '\'', 1).unwrap();
    assert_eq!(&text[span.start..span.end], "猫");
}

#[test]
fn pluggable_shell_and_custom_text_objects() {
    let alloc = test_alloc();

    // 1. Shell pipeline stage object (`di|`, `ci|`, `da|`).
    let mut buf = OwnedBuf::try_from_str_in("ls | where size > 1KB | sort-by size -r", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    // Jump into second stage (`where size > 1KB`) and delete inner pipeline stage.
    feed_str(&mut vim, &mut buf, &ShellObjects, "fwci|take 5\x1b");
    assert_eq!(buf.as_str(), "ls | take 5 | sort-by size -r");

    // `da|` removes the stage and its trailing separator cleanly.
    feed_str(&mut vim, &mut buf, &ShellObjects, "da|");
    assert_eq!(buf.as_str(), "ls | sort-by size -r");

    // 2. Path segment object (`ci/`, `di/`).
    let mut pbuf = OwnedBuf::try_from_str_in("crates/blaze-sh/src/lib.rs", alloc).expect("buffer allocation");
    let mut pvim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut pvim, &mut pbuf, &ShellObjects, "f/lci/blaze-vim\x1b");
    assert_eq!(pbuf.as_str(), "crates/blaze-vim/src/lib.rs");

    // 3. Comma argument object (`ci,`).
    let mut abuf = OwnedBuf::try_from_str_in("foo(alpha, beta, gamma)", alloc).expect("buffer allocation");
    let mut avim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut avim, &mut abuf, &ShellObjects, "fbci,BETA\x1b");
    assert_eq!(abuf.as_str(), "foo(alpha, BETA, gamma)");

    // 4. Custom domain resolver composed via `ChainObjects` (e.g. `@` tag object).
    struct AtTag;
    impl TextObjectResolver for AtTag {
        fn resolve(
            &self,
            text: &str,
            cursor: usize,
            scope: ObjectScope,
            key: char,
            _count: usize,
        ) -> Option<(Span, MotionKind)> {
            if key != '@' {
                return None;
            }
            let at = text[..crate::buffer::next_char(text, cursor)].rfind('@')?;
            let mut end = at + 1;
            while end < text.len() && text.as_bytes()[end].is_ascii_alphanumeric() {
                end += 1;
            }
            let sp = match scope {
                ObjectScope::Inner => Span::new(at + 1, end),
                ObjectScope::Around => Span::new(at, end),
            };
            Some((sp, MotionKind::Charwise))
        }
    }
    let custom = ChainObjects { primary: AtTag, fallback: BuiltinObjects };
    assert_eq!(custom.resolve("", 0, ObjectScope::Inner, '@', 1), None);
    assert_eq!(custom.resolve("猫", 0, ObjectScope::Inner, '@', 1), None);
    let mut tbuf = OwnedBuf::try_from_str_in("ping @alice today", alloc).expect("buffer allocation");
    let mut tvim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut tvim, &mut tbuf, &custom, "f@ci@bob\x1b");
    assert_eq!(tbuf.as_str(), "ping @bob today");
}

#[test]
fn visual_multiline_registers_and_bracket_jump() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("line one\nline two\nline three", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);

    // `yy` + `p` duplicates line one below.
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "yyp");
    assert_eq!(buf.as_str(), "line one\nline one\nline two\nline three");

    // `gg2dd` deletes the first two lines (`line one` + `line one`), leaving `line two\nline three`.
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "gg2dd");
    assert_eq!(buf.as_str(), "line two\nline three");

    // Visual selection `ve` + `U` uppercases word.
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "0veU");
    assert_eq!(buf.as_str(), "LINE two\nline three");

    // `%` bracket jump + `d%`.
    let mut b2 = OwnedBuf::try_from_str_in("fn f(a, (b, c)) {}", alloc).expect("buffer allocation");
    let mut v2 = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut v2, &mut b2, &BuiltinObjects, "f(d%");
    assert_eq!(b2.as_str(), "fn f {}");
}

#[test]
fn failed_edits_leave_multibyte_text_and_history_intact() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("猫λ\nnext", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "ldT猫d;2rX");
    assert_eq!(buf.text(), "猫λ\nnext");
    assert!(!vim.undo(&mut buf));
}

#[test]
fn repeated_till_skips_stationary_matches() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("a猫b猫c", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "t猫d;");
    assert_eq!(buf.text(), "猫c");
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "u$T猫;");
    assert_eq!(vim.cursor(), "a猫".len());
}

#[test]
fn edits_follow_unicode_case_and_late_quote_boundaries() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("ſab", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "~x");
    assert_eq!(buf.text(), "Sb");

    let line = concat!(
        "''''''''''''''''", "''''''''''''''''", "''''''''''''''''", "''''''''''''''''", "'猫'",
    );
    let mut quoted = OwnedBuf::try_from_str_in(line, alloc).expect("buffer allocation");
    feed_str(&mut vim, &mut quoted, &BuiltinObjects, "$di'");
    assert_eq!(quoted.text().len(), line.len() - '猫'.len_utf8());
    assert!(!quoted.text().contains('猫'));
}

#[test]
fn operator_and_motion_counts_multiply() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("α β γ δ ε ζ η θ", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "2d3w");
    assert_eq!(buf.text(), "η θ");
    assert_eq!(vim.register().text.as_str(), "α β γ δ ε ζ ");
}

#[test]
fn counted_join_includes_current_line() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("α\n  β\nγ\nδ", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "2J");
    assert_eq!(buf.text(), "α β\nγ\nδ");
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "u3J");
    assert_eq!(buf.text(), "α β γ\nδ");
}

#[test]
fn delete_empty_final_line_round_trips_utf8_cursor() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("猫\n", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    vim.set_cursor(buf.text(), buf.text().len());
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "dd");
    assert_eq!(buf.text(), "猫");
    assert_eq!(vim.cursor(), 0);
    assert!(vim.undo(&mut buf));
    assert_eq!(buf.text(), "猫\n");
    assert_eq!(vim.cursor(), buf.text().len());
    assert!(vim.redo(&mut buf));
    assert_eq!(buf.text(), "猫");
    assert_eq!(vim.cursor(), 0);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "pyyp");
    assert_eq!(buf.text(), "猫\n\n");
}

#[test]
fn counted_objects_clamp_stale_utf8_offsets() {
    for (text, cursor, scope, key, count, expected) in [
        ("猫 犬 鳥", 1, ObjectScope::Around, 'w', 2, "猫 犬 "),
        ("猫! 犬?", usize::MAX, ObjectScope::Inner, 's', 1, "犬?"),
        ("猫! 犬?", 1, ObjectScope::Inner, 's', usize::MAX, "猫! 犬?"),
    ] {
        let (span, _) = BuiltinObjects.resolve(text, cursor, scope, key, count).unwrap();
        assert_eq!(text.get(span.start..span.end), Some(expected));
    }
}

#[test]
fn visual_paste_preserves_destination_separator() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("猫\n犬", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "GyyggVp");
    assert_eq!(buf.text(), "犬\n犬");
    assert_eq!(vim.cursor(), 0);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "GVp");
    assert_eq!(buf.text(), "犬\n猫");
    assert_eq!(vim.cursor(), "犬\n".len());
}

#[test]
fn visual_paste_replaces_selected_empty_final_line() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("猫\n犬\n", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "yyjVGp");
    assert_eq!(buf.text(), "猫\n猫");
    assert_eq!(vim.register().text.as_str(), "犬\n\n");
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "Vp");
    assert_eq!(buf.text(), "猫\n犬\n");
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "VGy");
    assert_eq!(vim.register().text.as_str(), "犬\n\n");
}

#[test]
fn visual_objects_and_counted_arrows_select_exact_characters() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("猫 犬鳥", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "Viwy");
    assert_eq!(vim.register().text.as_str(), "猫");
    assert_eq!(vim.register().kind, MotionKind::Charwise);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "v2");
    vim.feed(KeyEvent::key(KeyCode::Right), &mut buf, &BuiltinObjects);
    assert_eq!(vim.cursor(), "猫 ".len());
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "d");
    assert_eq!(buf.text(), "鳥");
}

#[test]
fn normal_edit_reclamps_after_host_truncation() {
    let alloc = test_alloc();
    let mut buf = OwnedBuf::try_from_str_in("猫犬", alloc).expect("buffer allocation");
    let mut vim = VimMachine::new(VimOpts::default(), alloc);
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "$");
    buf.replace_range("猫".len(), buf.text().len(), "");
    feed_str(&mut vim, &mut buf, &BuiltinObjects, "rλ");
    assert_eq!(buf.text(), "λ");
    assert_eq!(vim.cursor(), 0);
}

#[test]
fn sim_random_vim_keystreams_preserve_utf8_invariants_and_bounds() {
    const KEYS: &[char] = &[
        'h', 'j', 'k', 'l', 'w', 'b', 'e', 'W', 'B', 'E', '0', '^', '$', '%', '{', '}', 'g', 'G',
        'd', 'c', 'y', 'x', 'X', 's', 'S', 'D', 'C', 'Y', 'p', 'P', 'u', '.', 'v', 'V', 'i', 'a',
        'I', 'A', 'o', 'O', 'r', 'f', 'F', 't', 'T', ';', ',', '~', 'J', '>', '<', '"', '(', '[',
        '{', '|', '/', '1', '2', '3', '\x1b', '\x12',
    ];

    check(Config::cases(160), |tape| {
        let alloc = test_alloc();
        let initial = match tape.below(4, "init") {
            0 => "ls crates/blaze-sh/src | where size > 1KB | sort-by \"size\"",
            1 => "let x = (1 + 2)\nlet y = [3, 4, 5]\nrust { x + y }",
            2 => "héllo “wörld” | café/naïve | ❯ λ",
            _ => "",
        };
        let mut buf = OwnedBuf::try_from_str_in(initial, alloc).expect("buffer allocation");
        let mut vim = VimMachine::new(
            VimOpts { initial_mode: Mode::Normal, max_undo: 32, max_count: 64 },
            alloc,
        );

        let steps = tape.int_in(16..=80usize, "steps");
        for _ in 0..steps {
            let idx = tape.index(KEYS.len(), "key");
            let ch = KEYS[idx];
            if ch == '\x1b' {
                vim.feed(KeyEvent::key(KeyCode::Escape), &mut buf, &ShellObjects);
            } else if ch == '\x12' {
                vim.feed(KeyEvent::ctrl('r'), &mut buf, &ShellObjects);
            } else if vim.mode() == Mode::Insert {
                let ev = KeyEvent::char(ch);
                vim.feed(ev, &mut buf, &ShellObjects);
                let mut tmp = [0u8; 4];
                let s = ch.encode_utf8(&mut tmp);
                let pos = vim.cursor();
                buf.replace_range(pos, pos, s);
                vim.set_cursor(buf.text(), pos + s.len());
            } else {
                vim.feed(KeyEvent::char(ch), &mut buf, &ShellObjects);
            }

            // Invariants after EVERY keystroke: valid UTF-8 boundary, cursor in range, visual span valid.
            let t = buf.text();
            if vim.cursor() > t.len() {
                return Err(Broken::Oracle("cursor exceeded buffer length"));
            }
            if !t.is_char_boundary(vim.cursor()) {
                return Err(Broken::Oracle("cursor landed off UTF-8 char boundary"));
            }
            if vim.mode() == Mode::Normal
                && crate::buffer::clamp_normal_cursor(t, vim.cursor()) != vim.cursor()
            {
                return Err(Broken::Oracle("normal cursor passed last character of nonempty line"));
            }
            if let Some(vis) = vim.visual_selection(t) {
                if vis.start > vis.end || vis.end > t.len() {
                    return Err(Broken::Oracle("visual span out of bounds"));
                }
                if !t.is_char_boundary(vis.start) || !t.is_char_boundary(vis.end) {
                    return Err(Broken::Oracle("visual span off UTF-8 char boundary"));
                }
            }
        }
        Ok(())
    });
}
