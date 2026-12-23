// SOSP/USENIX-style two-column Typst template for the Blaze architecture paper.
// Typography: STIX Two Text (body & display), STIX Two Math (equations), Berkeley Mono / Fira Code (identifiers).
// Palette: Monochrome fine-press ink, whisper hairlines, and restrained ACM/USENIX hyperref navy for links.

#let ink = rgb("#161616")
#let ink-soft = rgb("#3F3F3F")
#let ink-muted = rgb("#737373")
#let link-ink = rgb("#1B3B6F")
#let hairline = rgb("#E2E2E2")
#let hairline-mid = rgb("#B8B8B8")
#let surface = rgb("#FAFAFA")

#let paper(
  title: [],
  short-title: "",
  authors: (),
  date: none,
  doc-date: datetime(year: 2026, month: 12, day: 7),
  venue-note: none,
  abstract: [],
  body,
) = {
  let meta-title = if short-title != "" { short-title } else { "Blaze: Co-Designing a Language, Compiler, Standard Library, and Sandboxed Runtime" }

  set document(
    title: meta-title,
    author: authors.map(a => a.name),
    keywords: (
      "Blaze",
      "Rust",
      "Content-Addressed Compilation",
      "Incremental Linking",
      "Witness-Table Generics",
      "Software Fault Isolation",
      "Formal Verification",
    ),
    date: doc-date,
  )

  set page(
    paper: "us-letter",
    columns: 2,
    margin: (top: 0.72in, bottom: 0.72in, left: 0.68in, right: 0.68in),
    header-ascent: 0.28in,
    footer-descent: 0.30in,
    header: context {
      if counter(page).get().first() > 1 {
        set text(font: ("STIX Two Text", "Libertinus Serif"), size: 7.8pt, fill: ink-muted)
        grid(
          columns: (1fr, auto),
          align: (left, right),
          emph(meta-title),
          counter(page).display(),
        )
        v(-3pt)
        line(length: 100%, stroke: 0.3pt + hairline)
      }
    },
    footer: context {
      if counter(page).get().first() == 1 and venue-note != none {
        set text(font: ("STIX Two Text", "Libertinus Serif"), size: 7.6pt, fill: ink-muted)
        align(center, venue-note)
      }
    },
  )

  set columns(gutter: 0.25in)

  set text(
    font: ("STIX Two Text", "Libertinus Serif"),
    size: 9.2pt,
    fill: ink,
    lang: "en",
    hyphenate: true,
  )
  show math.equation: set text(font: ("STIX Two Math", "New Computer Modern Math"), size: 9.0pt)

  set par(
    justify: true,
    leading: 0.58em,
    spacing: 0.62em,
    first-line-indent: (amount: 1.1em, all: false),
  )

  show raw.where(block: false): set text(font: ("Berkeley Mono", "Fira Code"), size: 7.7pt, fill: rgb("#2A2A2A"))

  set heading(numbering: "1.1", outlined: true)
  show heading.where(level: 1): it => {
    v(1.15em, weak: true)
    block(sticky: true, width: 100%)[
      #set par(justify: false, leading: 0.42em, first-line-indent: 0pt)
      #if it.numbering != none {
        text(size: 9.2pt, fill: ink-muted, counter(heading).display(it.numbering))
        h(0.50em)
      }
      #text(size: 11.2pt, weight: "bold", fill: ink, it.body)
    ]
    v(0.38em, weak: true)
  }

  show heading.where(level: 2): it => {
    v(0.85em, weak: true)
    block(sticky: true)[
      #set par(justify: false, leading: 0.42em, first-line-indent: 0pt)
      #text(size: 8.5pt, fill: ink-muted, counter(heading).display())
      #h(0.45em)
      #text(size: 9.8pt, weight: "bold", fill: ink, it.body)
    ]
    v(0.24em, weak: true)
  }

  set figure(gap: 0.62em)
  show figure.caption: it => align(left)[
    #set par(justify: true, leading: 0.50em, first-line-indent: 0pt)
    #set text(size: 8.1pt, fill: ink-soft)
    #strong(text(fill: ink)[#it.supplement #context it.counter.display(it.numbering).])
    #h(0.38em)
    #it.body
  ]

  set list(indent: 0.45em, body-indent: 0.45em, spacing: 0.36em, marker: text(fill: ink-muted, size: 7.5pt)[–])
  set enum(indent: 0.45em, body-indent: 0.45em, spacing: 0.36em)

  show link: set text(fill: link-ink)
  show ref: set text(fill: link-ink)
  show cite: set text(fill: link-ink)

  // Centered full-width title and abstract block
  place(
    top + center,
    scope: "parent",
    float: true,
    clearance: 1.2em,
    block(width: 100%)[
      #align(center)[
        #block(width: 92%)[
          #set par(justify: false, leading: 0.40em, first-line-indent: 0pt)
          #text(size: 15.8pt, weight: "bold", fill: ink, title)
        ]
        #v(0.65em)
        #stack(
          dir: ltr,
          spacing: 1.8em,
          ..authors.map(a => [
            #text(size: 9.6pt, weight: "medium", fill: ink, a.name)
            #h(0.4em)
            #text(size: 8.8pt, style: "italic", fill: ink-muted)[(#a.affiliation)]
            #if a.at("email", default: none) != none or a.at("website", default: none) != none {
              v(2.5pt)
              set text(size: 8.2pt)
              if a.at("email", default: none) != none {
                link("mailto:" + a.email, a.email)
              }
              if a.at("email", default: none) != none and a.at("website", default: none) != none {
                text(fill: ink-muted)[ · ]
              }
              if a.at("website", default: none) != none {
                link(a.website, a.at("website-label", default: a.website))
              }
            }
          ]),
        )
        #if date != none {
          v(0.25em)
          text(size: 8.0pt, fill: ink-muted, date)
        }
      ]

      #v(0.75em)
      #line(length: 100%, stroke: 0.45pt + hairline)
      #v(0.60em)

      #pad(x: 20pt)[
        #align(center, text(size: 7.6pt, weight: "bold", fill: ink-muted, tracking: 0.14em, smallcaps[Abstract]))
        #v(0.35em)
        #set align(left)
        #set par(justify: true, leading: 0.55em, spacing: 0.50em, first-line-indent: 0pt)
        #set text(size: 8.65pt, fill: ink-soft)
        #abstract
      ]

      #v(0.60em)
      #line(length: 100%, stroke: 0.45pt + hairline)
    ],
  )

  body
}

// Classical booktabs table with small-caps headers and subtle horizontal rules
#let booktable(columns: auto, align: left, header: (), rows: (), text-size: 7.9pt) = {
  set text(font: ("STIX Two Text", "Libertinus Serif"), size: text-size, fill: ink)
  show raw.where(block: false): set text(font: ("Berkeley Mono", "Fira Code"), size: text-size - 0.8pt, fill: rgb("#2A2A2A"))
  set par(justify: false, leading: 0.46em, first-line-indent: 0pt)
  table(
    columns: columns,
    align: align,
    stroke: (_, y) => (
      bottom: if y == 0 { 0.65pt + ink } else { 0.3pt + hairline },
    ),
    inset: (x: 4.5pt, y: 3.8pt),
    table.hline(stroke: 0.9pt + ink),
    table.header(
      ..header.map(h => text(weight: "bold", fill: ink-soft, size: text-size - 0.2pt, smallcaps(h))),
    ),
    ..rows.flatten(),
    table.hline(stroke: 0.9pt + ink),
  )
}

// Formal statement block (reserved strictly for Invariants and Theorems)
#let formal-block(kind: "Invariant", title: "", body) = {
  v(0.50em)
  block(
    width: 100%,
    stroke: (left: 1.0pt + ink),
    inset: (left: 8.5pt, right: 4pt, y: 3pt),
    breakable: false,
  )[
    #set par(justify: true, leading: 0.54em, spacing: 0.46em, first-line-indent: 0pt)
    #text(size: 8.0pt, weight: "bold", fill: ink, tracking: 0.08em, smallcaps(kind))
    #if title != "" {
      text(size: 8.5pt, style: "italic", fill: ink-soft)[ — #title.]
    } else {
      text(size: 8.5pt, weight: "bold", fill: ink)[.]
    }
    #v(0.22em)
    #text(size: 8.5pt, fill: ink, body)
  ]
  v(0.50em)
}
