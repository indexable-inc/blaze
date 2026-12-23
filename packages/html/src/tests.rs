use blaze_own::cap::String;
use blaze_own::testing::heap;
use blaze_own::{DropWith, LinearGuard};

use crate::{
    ColorScheme, HtmlLimits, RenderBlock, TextAlign, decode_entities, parse_html, render_html,
};

#[test]
fn decodes_named_and_numeric_entities() {
    let h = heap();
    let a = h.alloc();
    let decoded = with alloc = a {
        decode_entities("Install &middot; Docs &amp; &lt;code&gt; &#x2192; &#65;")
    }.expect("entity storage");
    let decoded = LinearGuard::new(decoded, |text| text.drop_with(a));
    assert_eq!(decoded.as_str(), "Install · Docs & <code> → A");
}

#[test]
fn numeric_references_consume_digits_once_and_replace_invalid_scalars() {
    let h = heap();
    let a = h.alloc();
    for (raw, expected) in [
        ("&#0; &#xD800; &#57343; &#x110000;", "� � � �"),
        ("&#4294967296;&#x100000000;&#999999999999999999999999999999999999;", "���"),
        ("&#000000000000000000000000000000000000065;&#X10FFFF;", "A\u{10ffff}"),
        ("&#x82;&#159;&#65!&#x42é", "‚ŸA!Bé"),
        ("&amp;#65; &#+65; &#x+41; &#; &#x;", "&#65; &#+65; &#x+41; &#; &#x;"),
    ] {
        let decoded = with alloc = a { decode_entities(raw) }.expect("entity storage");
        let decoded = LinearGuard::new(decoded, |text| text.drop_with(a));
        assert_eq!(decoded.as_str(), expected);
    }
}

#[test]
fn deep_fragments_preserve_outer_quote_and_bound_unmatched_closes() {
    let h = heap();
    let a = h.alloc();
    with alloc = a {
        let mut html = LinearGuard::new(String::new(), |s| s.drop_with(a));
        for _ in 0..256 {
            html.push_str("<blockquote>");
        }
        let doc = parse_html(html.as_str(), HtmlLimits::SHIPPED).expect("HTML storage");
        let result = (doc.truncated, doc.nodes.len());
        doc.drop_with(a);
        assert_eq!(result, (true, 129));

        let limits = HtmlLimits { max_depth: 256, ..HtmlLimits::SHIPPED };
        for _ in 0..255 {
            html.push_str("</blockquote>");
        }
        html.push_str("<p>outer</p></blockquote>");
        let blocks = render_html(html.as_str(), ColorScheme::Dark, limits, 2).expect("HTML storage");
        let blocks = LinearGuard::new(blocks, |blocks| blocks.drop_with_alloc_elems(a));
        let quote = if let Some(RenderBlock::Quote { spans }) = blocks.first() {
            spans.first().map(|s| s.text.as_str())
        } else {
            None
        };
        assert_eq!(quote, Some("outer"));

        let mut fragment = LinearGuard::new(String::new(), |s| s.drop_with(a));
        fragment.push_str("<custom>");
        for _ in 0..255 {
            fragment.push_str("<div>");
        }
        fragment.push_str("</CUSTOM>");
        let doc = parse_html(fragment.as_str(), limits).expect("HTML storage");
        let complete = !doc.truncated;
        doc.drop_with(a);
        assert!(complete);
        for _ in 0..256 {
            fragment.push_str("<div>");
        }
        for _ in 0..64 {
            fragment.push_str("</aside>");
        }
        let doc = parse_html(fragment.as_str(), limits).expect("HTML storage");
        let truncated = doc.truncated;
        doc.drop_with(a);
        assert!(truncated);
    };
}

#[test]
fn unterminated_tokens_consume_the_tail_and_limit_attributes() {
    let h = heap();
    let a = h.alloc();
    for raw in ["<!--<!--<!--é", "<p a=1 b=2 c='é<p>", "<script>a</scriptx>é", "<style>a</stylex>é"] {
        let mut tokenizer = crate::Tokenizer::new(raw);
        with alloc = a {
            let mut count = 0usize;
            while let Some(token) = tokenizer.next_token(1) {
                if let crate::Token::StartTag { attrs, .. } = &token {
                    assert!(attrs.len() <= 1);
                }
                token.drop_with(a);
                count = count.saturating_add(1);
                assert!(count <= 2);
            }
        };
        assert_eq!(tokenizer.position(), raw.len());
    }
}

#[test]
fn renders_readme_hero_picture_dark_and_light() {
    let h = heap();
    let a = h.alloc();
    let html = r##"
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/brand/readme-dark.gif">
    <img alt="blaze" src="docs/brand/readme-light.gif" width="344" height="184">
  </picture>
</p>
<h3 align="center">Rebuild Rust in milliseconds.</h3>
<p align="center">Type <code>blaze</code> wherever you'd type <code>cargo</code>.<br>Blazingly fast Rust, literally.</p>
<p align="center">
  <a href="#install">Install</a> ·
  <a href="#try-it">Try it</a> ·
  <a href="#learn-more">Docs</a>
</p>
"##;

    let dark = with alloc = a { render_html(html, ColorScheme::Dark, HtmlLimits::SHIPPED, 64) }.expect("HTML storage");
    let dark = LinearGuard::new(dark, |blocks| blocks.drop_with_alloc_elems(a));
    assert!(matches!(
        dark.first(),
        Some(RenderBlock::Image { src, alt, width: Some(344), height: Some(184), align: TextAlign::Center })
            if src.as_str() == "docs/brand/readme-dark.gif" && alt.as_str() == "blaze"
    ));

    let light = with alloc = a { render_html(html, ColorScheme::Light, HtmlLimits::SHIPPED, 64) }.expect("HTML storage");
    let light = LinearGuard::new(light, |blocks| blocks.drop_with_alloc_elems(a));
    assert!(matches!(
        light.first(),
        Some(RenderBlock::Image { src, .. }) if src.as_str() == "docs/brand/readme-light.gif"
    ));

    // Centered heading.
    assert!(matches!(
        dark.get(1),
        Some(RenderBlock::Heading { level: 3, align: TextAlign::Center, spans })
            if spans.first().map_or(false, |s| s.text.as_str() == "Rebuild Rust in milliseconds.")
    ));

    // `<br>` splits into two centered paragraphs, preserving `<code>` spans.
    let Some(RenderBlock::Paragraph { align: TextAlign::Center, spans: line1 }) = dark.get(2) else {
        panic!("expected first centered paragraph");
    };
    assert!(line1.iter().any(|s| s.style.code && s.text.as_str() == "blaze"));
    assert!(line1.iter().any(|s| s.style.code && s.text.as_str() == "cargo"));

    let Some(RenderBlock::Paragraph { align: TextAlign::Center, spans: line2 }) = dark.get(3) else {
        panic!("expected second centered paragraph after <br>");
    };
    assert_eq!(line2.first().map(|s| s.text.as_str()), Some("Blazingly fast Rust, literally."));

    // Centered link nav row preserves `href` and separators.
    let Some(RenderBlock::Paragraph { align: TextAlign::Center, spans: nav }) = dark.get(4) else {
        panic!("expected centered nav links paragraph");
    };
    assert!(nav.iter().any(|s| s.style.link && s.text.as_str() == "Install" && s.href.as_deref() == Some("#install")));
    assert!(nav.iter().any(|s| s.style.link && s.text.as_str() == "Docs" && s.href.as_deref() == Some("#learn-more")));
}

#[test]
fn parses_html_tables_lists_code_and_skips_scripts_styles() {
    let h = heap();
    let a = h.alloc();
    let html = r#"<!DOCTYPE html>
<html>
<head><title>Ignored</title><style>body { color: red; }</style><script>alert(1 < 2)</script></head>
<body>
  <!-- hidden comment -->
  <h1>Hello <em>World</em></h1>
  <ul><li>One</li><li>Two <kbd>Cmd+H</kbd></li></ul>
  <table>
    <thead><tr><th>Crate</th><th align="right">Time</th></tr></thead>
    <template><tr><td>hidden row</td></tr></template>
    <tbody><tr><td><code>blaze</code></td><td align="right"><strong>20 ms</strong></td></tr></tbody>
  </table>
  <pre><code class="language-rust">fn main() {}</code></pre>
</body>
</html>"#;

    let blocks = with alloc = a { render_html(html, ColorScheme::Dark, HtmlLimits::SHIPPED, 64) }.expect("HTML storage");
    let blocks = LinearGuard::new(blocks, |blocks| blocks.drop_with_alloc_elems(a));
    assert!(matches!(blocks.first(), Some(RenderBlock::Heading { level: 1, .. })));
    assert!(blocks.iter().any(|b| matches!(b, RenderBlock::Bullet { .. })));
    assert!(blocks.iter().any(|b| matches!(b, RenderBlock::Table(t) if t.headers.len() == 2 && t.rows.len() == 1 && t.alignments.get(1) == Some(&TextAlign::Right))));
    assert!(blocks.iter().any(|b| matches!(b, RenderBlock::CodeFence { lang, code } if lang.as_str() == "rust" && code.as_str() == "fn main() {}")));
    // Ensure `<style>`, `<script>`, `<title>`, and `<!-- hidden comment -->` never leak into output.
    for b in blocks.iter() {
        if let RenderBlock::Paragraph { spans, .. } = b {
            for sp in spans.iter() {
                assert!(!sp.text.as_str().contains("alert"));
                assert!(!sp.text.as_str().contains("color: red"));
                assert!(!sp.text.as_str().contains("hidden comment"));
            }
        }
    }
}

#[test]
fn rendered_links_and_images_check_decoded_attribute_values() {
    let h = heap();
    let a = h.alloc();
    let html = concat!(
        "<p><a href='d&#97;ta:x'>label</a></p>",
        "<picture><source srcset='//host/x 1x'><img src='local.png'></picture>",
        "<img src='FiLe:///x'>",
    );
    let blocks = with alloc = a { render_html(html, ColorScheme::Dark, HtmlLimits::SHIPPED, 64) }.expect("HTML storage");
    let blocks = LinearGuard::new(blocks, |blocks| blocks.drop_with_alloc_elems(a));
    assert_eq!(blocks.len(), 2);
    assert!(matches!(blocks.first(), Some(RenderBlock::Paragraph { spans, .. })
        if spans.first().map_or(false, |s| s.href.is_none() && s.text.as_str() == "label")));
    assert!(matches!(blocks.get(1), Some(RenderBlock::Image { src, .. })
        if src.as_str() == "local.png"));
}

#[test]
fn html_ignores_trailing_slashes_on_hidden_containers() {
    let h = heap();
    let a = h.alloc();
    let html = concat!(
        "<SCRIPT/>é &amp; <img src='hidden'></script>",
        "<style/>hidden</style><template/>hidden</template><p>visible</p>",
    );
    let doc = with alloc = a { parse_html(html, HtmlLimits::SHIPPED) }.expect("HTML storage");
    let doc = LinearGuard::new(doc, |doc| doc.drop_with(a));
    assert!(matches!(
        doc.nodes.get(2).map(|node| &node.kind),
        Some(crate::NodeKind::Text(text)) if text.as_str() == "é &amp; <img src='hidden'>"
    ));
    let blocks = with alloc = a { render_html(html, ColorScheme::Dark, HtmlLimits::SHIPPED, 64) }.expect("HTML storage");
    let blocks = LinearGuard::new(blocks, |blocks| blocks.drop_with_alloc_elems(a));
    assert_eq!(blocks.len(), 1);
    assert!(matches!(
        blocks.first(),
        Some(RenderBlock::Paragraph { spans, .. })
            if spans.first().map_or(false, |s| s.text.as_str() == "visible")
    ));
}

#[test]
fn bounded_rendering_releases_nested_owners() {
    let counting = blaze_own::testing::Counting::new(heap().alloc());
    let erased = blaze_own::Erased::new(&counting);
    let a = erased.handle();
    let html = concat!(
        "<ol><li><a href='x'> &nbsp;<em>label</em> </a></li><li></li></ol>",
        "<summary> </summary><table><tr></tr></table>",
        "<table><tr><th>head</th></tr><tr><td><a href='y'>cell</a></td></tr></table>",
        "<p>tail<img src='pic'></p><pre>\ncode\n</pre>",
    );
    let events = blaze_own::testing::every_failure(&heap().alloc(), |failing| -> Result<(), blaze_own::AllocFailure> {
        let erased = blaze_own::Erased::new(failing);
        let alloc = erased.handle();
        let blocks = with alloc = alloc { render_html(html, ColorScheme::Dark, HtmlLimits::SHIPPED, 64) }?;
        blocks.drop_with_alloc_elems(alloc);
        Ok(())
    }).expect("every failed growth must release the partial document and rendered blocks");
    assert!(events > 0);
    for max_nodes in [0, 1, 3, HtmlLimits::SHIPPED.max_nodes] {
        let limits = HtmlLimits { max_nodes, ..HtmlLimits::SHIPPED };
        let doc = with alloc = a { parse_html(html, limits) }.expect("HTML storage");
        let node_count = doc.nodes.len();
        doc.drop_with(a);
        assert!(node_count <= max_nodes);
        for max_blocks in [0, 1, 2, 3, 64] {
            let blocks = with alloc = a { render_html(html, ColorScheme::Dark, limits, max_blocks) }.expect("HTML storage");
            let len = blocks.len();
            blocks.drop_with_alloc_elems(a);
            assert!(len <= max_blocks);
            counting.assert_empty();
        }
    }
    let limits = HtmlLimits { max_depth: 1, ..HtmlLimits::SHIPPED };
    let doc = with alloc = a { parse_html("<p>visible<script src='x'>hidden</script>", limits) }.expect("HTML storage");
    let result = (doc.truncated, doc.nodes.len());
    doc.drop_with(a);
    assert_eq!(result, (true, 3));
    counting.assert_empty();
}

#[test]
fn sim_fuzz_never_panics_and_respects_bounds() {
    use blaze_sim::{Config, check};

    check(Config::cases(120), |t| {
        let h = heap();
        let a = h.alloc();
        let tokens = [
            "<p align=\"center\">",
            "</p>",
            "<div>",
            "</div>",
            "<picture><source media=\"(prefers-color-scheme: dark)\" srcset=\"a.webp\"><img src=\"b.png\" alt=\"x\"></picture>",
            "<code>",
            "</code>",
            "<a href=\"#x\">",
            "</a>",
            "<br>",
            "<hr>",
            "<!-- comment -->",
            "<table><tr><th>A</th><td>B</td></tr></table>",
            "<script>1 < 2</script>",
            "&amp;&lt;&#x2713;",
            "hello world ",
            "<",
            ">",
            "</unclosed>",
        ];
        let count = usize::try_from(t.int_in(1..=48, "count")).unwrap_or(1);
        with alloc = a {
            let mut s = LinearGuard::new(String::new(), |s| s.drop_with(a));
            for _ in 0..count {
                let idx = usize::try_from(t.below(u64::try_from(tokens.len()).expect("token count fits u64"), "tok")).unwrap_or(0);
                if let Some(piece) = tokens.get(idx) {
                    s.push_str(piece);
                }
            }
            let limits = HtmlLimits { max_nodes: 256, max_depth: 32, max_attrs_per_tag: 16 };
            let doc = parse_html(s.as_str(), limits).expect("HTML storage");
            let doc = LinearGuard::new(doc, |doc| doc.drop_with(a));
            assert!(doc.nodes.len() <= limits.max_nodes);
            let blocks = render_html(s.as_str(), ColorScheme::Dark, limits, 32).expect("HTML storage");
            let blocks = LinearGuard::new(blocks, |blocks| blocks.drop_with_alloc_elems(a));
            assert!(blocks.len() <= 32);
        };
        Ok::<(), blaze_sim::Broke>(())
    });
}
