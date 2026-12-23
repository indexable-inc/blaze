use super::*;

struct Expect<'a>(&'a str);

impl Write for Expect<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.0 = self.0.strip_prefix(s).ok_or(fmt::Error)?;
        Ok(())
    }
}

#[test]
fn clips_only_between_clusters_and_filters_controls() -> fmt::Result {
    for (text, cols, expected) in [
        ("a\x1b\t界b", 3, "a界"),
        ("a界", 2, "a"),
        ("e\u{301}💻", 1, "e\u{301}"),
        ("👩‍💻a", 2, "👩‍💻"),
        ("🇮🇳a", 1, ""),
        ("a\u{200b}", 5, "a"),
        ("क्ष", 1, ""),
    ] {
        let mut out = Expect(expected);
        let mut left = cols;
        clipped(&mut out, &mut left, text, true)?;
        assert_eq!(out.0, "");
    }
    let mut out = Expect("a\u{200b}");
    clipped(&mut out, &mut 1, "a\u{200b}", false)?;
    assert_eq!(out.0, "");
    Ok(())
}

#[test]
fn scrolls_whole_items_and_clamps_after_removal() {
    let mut view = View::default();
    let lines = |i| if i == 1 { 2 } else { 1 };
    view.navigate(Motion::First);
    assert_eq!(view.visible(4, 3, lines), 0..2);
    view.navigate(Motion::Next);
    assert_eq!(view.visible(4, 2, lines), 1..2);
    view.navigate(Motion::Last);
    assert_eq!(view.visible(4, 3, lines), 2..4);
    assert_eq!(view.visible(1, 2, lines), 0..1);
    assert_eq!(view.selected(), Some(0));
    assert_eq!(view.visible(0, 2, lines), 0..0);
    assert_eq!(view.selected(), None);
    view.navigate(Motion::Previous);
    assert_eq!(view.visible(4, 1, lines), 3..4);
    assert!(view.visible(1, 1, |_| usize::MAX).is_empty());
}

#[test]
fn preserves_styles_and_repaints_only_changed_rows() -> fmt::Result {
    let screen = Screen {
        cols: 5,
        rows: 4,
        header: &[&[Item { label: "Title", style: Style::Bold }]],
        footer: &[&[Item { label: "done", style: Style::Yellow }]],
        empty: Item { label: "empty", style: Style::Dim },
    };
    let mut view = View::default();
    view.navigate(Motion::First);
    let expected = "\x1b[0;1mTitle\x1b[0m\n\x1b[0;2m\x1b[7m› 界 \x1b[0m\n\n\x1b[0;33mdone\x1b[0m\n";
    let mut out = Expect(expected);
    screen.render(&mut out, &mut view, &["界"], |text| Item { label: text, style: Style::Dim })?;
    assert_eq!(out.0, "");
    let mut changes = Expect("\x1b[2;1H\x1b[2Knew");
    update(&mut changes, Some("same\nold\n"), "same\nnew\n")?;
    assert_eq!(changes.0, "");
    let mut resize = Expect("\x1b[?25l\x1b[0m\x1b[2J\x1b[1;1H\x1b[2Ksame");
    update(&mut resize, None, "same\n")?;
    assert_eq!(resize.0, "");
    Ok(())
}

#[test]
fn one_row_preserves_body_even_at_maximum_width() -> fmt::Result {
    let screen = Screen {
        cols: u16::MAX,
        rows: 1,
        header: &[&[], &[]],
        footer: &[&[], &[], &[]],
        empty: Item { label: "empty", style: Style::Dim },
    };
    let mut view = View::default();
    let mut out = Expect("\x1b[0;2mempty\x1b[0m\n");
    screen.render(&mut out, &mut view, &[] as &[&str], |text| Item { label: text, style: Style::Plain })?;
    assert_eq!(out.0, "");
    Ok(())
}
