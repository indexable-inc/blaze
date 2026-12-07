// Idiomatic Typst monograph template for the Blaze architecture paper.
// Typography: STIX Two Text (body & display), STIX Two Math (equations), Berkeley Mono / Fira Code (identifiers).
// Palette: Pure monochrome fine-press ink and whisper hairlines, generous negative space.

#let ink = rgb("#161616")
#let ink-soft = rgb("#3F3F3F")
#let ink-muted = rgb("#737373")
#let hairline = rgb("#E2E2E2")
#let hairline-mid = rgb("#B8B8B8")
#let surface = rgb("#FAFAFA")

#let paper(
  eyebrow: [Architecture Reference],
  title: [],
  subtitle: none,
  authors: (),
  date: none,
  venue-note: none,
  abstract: [],
  show-toc: true,
  body,
) = {
  set document(
    title: "Blaze: Owning the Full Rust Stack in the LLM Era",
    author: ("Andrew Gazelka",),
    keywords: (
      "Blaze",
      "Rust",
      "Content-Addressed Compilation",
      "Capability Allocation",
      "Witness-Table Generics",
      "Software Fault Isolation",
      "Formal Verification",
      "LLM Systems Engineering",
    ),
    date: datetime(year: 2026, month: 12, day: 7),
  )

  set page(
    paper: "us-letter",
    columns: 1,
    margin: (top: 0.72in, bottom: 0.72in, left: 0.92in, right: 0.92in),
    header-ascent: 0.28in,
    footer-descent: 0.30in,
    header: context {
      if counter(page).get().first() > 1 {
        set text(font: ("STIX Two Text", "Libertinus Serif"), size: 7.8pt, fill: ink-muted)
        grid(
          columns: (1fr, auto),
          align: (left, right),
          emph[Blaze: Owning the Full Rust Stack in the LLM Era],
          counter(page).display(),
        )
        v(-3pt)
        line(length: 100%, stroke: 0.3pt + hairline)
      }
    },
    footer: context {
      if counter(page).get().first() == 1 {
        set text(font: ("STIX Two Text", "Libertinus Serif"), size: 7.4pt, fill: ink-muted)
        align(center, venue-note)
      }
    },
  )

  set columns(gutter: 0.26in)

  set text(
    font: ("STIX Two Text", "Libertinus Serif"),
    size: 10.2pt,
    fill: ink,
    lang: "en",
    hyphenate: true,
  )
  show math.equation: set text(font: ("STIX Two Math", "New Computer Modern Math"), size: 10.0pt)

  set par(
    justify: true,
    leading: 0.62em,
    spacing: 0.68em,
    first-line-indent: (amount: 1.2em, all: false),
  )

  show raw.where(block: false): set text(font: ("Berkeley Mono", "Fira Code"), size: 8.5pt, fill: rgb("#2A2A2A"))

  set heading(numbering: "1.1", outlined: true)
  show outline.entry.where(level: 1): it => {
    v(2.6pt, weak: true)
    link(it.element.location(), it.indented(
      text(size: 7.1pt, fill: ink-muted, it.prefix()),
      [
        #text(size: 7.2pt, weight: "bold", fill: ink, it.body())
        #box(width: 1fr, repeat(text(size: 6.8pt, fill: hairline-mid)[ · ]))
        #sym.space.nobreak#text(size: 7.1pt, weight: "bold", fill: ink-soft, it.page())
      ],
    ))
  }
  show outline.entry.where(level: 2): it => {
    link(it.element.location(), it.indented(
      text(size: 6.9pt, fill: ink-muted, it.prefix()),
      [
        #text(size: 7.0pt, fill: ink-soft, it.body())
        #box(width: 1fr, repeat(text(size: 6.5pt, fill: hairline)[ · ]))
        #sym.space.nobreak#text(size: 6.9pt, fill: ink-muted, it.page())
      ],
    ))
  }
  show heading.where(level: 1): it => {
    v(1.35em, weak: true)
    block(sticky: true, width: 100%)[
      #set par(justify: false, leading: 0.42em, first-line-indent: 0pt)
      #if it.numbering != none {
        text(size: 10.2pt, fill: ink-muted, counter(heading).display(it.numbering))
        h(0.55em)
      }
      #text(size: 13.0pt, weight: "bold", fill: ink, it.body)
    ]
    v(0.45em, weak: true)
  }

  show heading.where(level: 2): it => {
    v(1.0em, weak: true)
    block(sticky: true)[
      #set par(justify: false, leading: 0.42em, first-line-indent: 0pt)
      #text(size: 9.2pt, fill: ink-muted, counter(heading).display())
      #h(0.45em)
      #text(size: 10.8pt, weight: "bold", fill: ink, it.body)
    ]
    v(0.30em, weak: true)
  }

  show heading.where(level: 3): it => {
    v(0.60em, weak: true)
    block(sticky: true)[
      #set par(justify: false, first-line-indent: 0pt)
      #text(size: 9.0pt, style: "italic", weight: "bold", fill: ink)[#it.body.]
    ]
    v(0.16em, weak: true)
  }

  set figure(gap: 0.68em)
  show figure.caption: it => align(left)[
    #set par(justify: true, leading: 0.52em, first-line-indent: 0pt)
    #set text(size: 8.0pt, fill: ink-soft)
    #strong(text(fill: ink)[#it.supplement #context it.counter.display(it.numbering).])
    #h(0.4em)
    #it.body
  ]

  set list(indent: 0.45em, body-indent: 0.45em, spacing: 0.40em, marker: text(fill: ink-muted, size: 7.5pt)[–])
  set enum(indent: 0.45em, body-indent: 0.45em, spacing: 0.40em)
  show cite: set text(fill: ink-soft)
  show link: set text(fill: ink)

  // Centered monograph title block
  place(
    top + center,
    scope: "parent",
    float: true,
    clearance: 1.3em,
    block(width: 100%)[
      #align(center)[
        #text(size: 7.4pt, fill: ink-muted, tracking: 0.16em, smallcaps(eyebrow))
        #v(0.65em)
        #block(width: 92%)[
          #set par(justify: false, leading: 0.42em, first-line-indent: 0pt)
          #text(size: 16.0pt, weight: "bold", fill: ink, title)
        ]
        #if subtitle != none {
          v(0.40em)
          text(size: 9.8pt, style: "italic", fill: ink-muted, subtitle)
        }
        #v(0.75em)
        #stack(
          dir: ltr,
          spacing: 1.8em,
          ..authors.map(a => [
            #text(size: 9.2pt, fill: ink, a.name)
            #h(0.4em)
            #text(size: 8.4pt, style: "italic", fill: ink-muted)[(#a.affiliation)]
            #if a.at("email", default: none) != none {
              v(2pt)
              text(size: 8.0pt, fill: ink-soft, link("mailto:" + a.email, a.email))
            }
            #if a.at("website", default: none) != none {
              v(2pt)
              text(size: 8.0pt, fill: ink-soft, link(a.website, a.website))
            }
          ]),
        )
        #if date != none {
          v(0.25em)
          text(size: 7.8pt, fill: ink-muted, date)
        }
      ]

      #v(0.85em)
      #line(length: 100%, stroke: 0.45pt + hairline)
      #v(0.70em)

      #pad(x: 18pt)[
        #align(center, text(size: 7.8pt, weight: "bold", fill: ink-muted, tracking: 0.14em, smallcaps[Abstract]))
        #v(0.40em)
        #set align(left)
        #set par(justify: true, leading: 0.58em, spacing: 0.55em, first-line-indent: 0pt)
        #set text(size: 9.5pt, fill: ink-soft)
        #abstract
      ]

      #v(0.70em)
      #line(length: 100%, stroke: 0.45pt + hairline)

      #if show-toc {
        v(0.55em)
        pad(x: 4pt)[
          #align(center, text(size: 7.4pt, weight: "bold", fill: ink-muted, tracking: 0.14em, smallcaps[Contents]))
          #v(0.35em)
          #set align(left)
          #set par(justify: false, leading: 0.42em, spacing: 0.22em, first-line-indent: 0pt)
          #columns(2, gutter: 14pt)[
            #outline(title: none, depth: 2, indent: 0.8em)
          ]
        ]
        v(0.55em)
        line(length: 100%, stroke: 0.45pt + hairline)
      }
    ],
  )

  body
}

// Classical booktabs table with small-caps headers and subtle horizontal rules
#let booktable(columns: auto, align: left, header: (), rows: (), text-size: 8.8pt) = {
  set text(font: ("STIX Two Text", "Libertinus Serif"), size: text-size, fill: ink)
  show raw.where(block: false): set text(font: ("Berkeley Mono", "Fira Code"), size: text-size - 0.9pt, fill: rgb("#2A2A2A"))
  set par(justify: false, leading: 0.50em, first-line-indent: 0pt)
  table(
    columns: columns,
    align: align,
    stroke: (_, y) => (
      bottom: if y == 0 { 0.65pt + ink } else { 0.3pt + hairline },
    ),
    inset: (x: 5.5pt, y: 4.5pt),
    table.hline(stroke: 0.9pt + ink),
    table.header(
      ..header.map(h => text(weight: "bold", fill: ink-soft, size: text-size - 0.3pt, smallcaps(h))),
    ),
    ..rows.flatten(),
    table.hline(stroke: 0.9pt + ink),
  )
}

// Formal statement block (Thesis, Invariant, Typing Rules, Theorem)
#let formal-block(kind: "Invariant", title: "", body) = {
  v(0.60em)
  block(
    width: 100%,
    stroke: (left: 1.2pt + ink),
    inset: (left: 10pt, right: 6pt, y: 4pt),
    breakable: false,
  )[
    #set par(justify: true, leading: 0.58em, spacing: 0.50em, first-line-indent: 0pt)
    #text(size: 8.6pt, weight: "bold", fill: ink, tracking: 0.08em, smallcaps(kind))
    #if title != "" {
      text(size: 9.2pt, style: "italic", fill: ink-soft)[ — #title.]
    } else {
      text(size: 9.2pt, weight: "bold", fill: ink)[.]
    }
    #v(0.30em)
    #text(size: 9.4pt, fill: ink, body)
  ]
  v(0.60em)
}

// Philosophical Objection / Reply / Open Direction entry
#let objection(number, title, claim, reply, direction) = {
  v(0.45em)
  block(width: 100%, breakable: true)[
    #set par(justify: true, leading: 0.58em, spacing: 0.45em, first-line-indent: 0pt)
    #text(size: 8.9pt, weight: "bold", fill: ink)[Objection #number (#title).]
    #h(0.3em)
    #emph(text(fill: ink-soft, claim))
    #v(0.25em)
    #strong[Reply.] #reply
    #v(0.20em)
    #emph[#strong[Open direction.]] #direction
  ]
}

// Formal inference rule
#let infrule(tag, premise, conclusion) = {
  box(inset: (x: 1pt, y: 2pt))[
    #show math.equation: set text(font: ("STIX Two Math", "New Computer Modern Math"), size: 7.35pt)
    #stack(
      dir: ttb,
      spacing: 2.5pt,
      align(center, premise),
      grid(
        columns: (auto, auto),
        column-gutter: 4.0pt,
        align: (center + horizon, left + horizon),
        line(length: 100%, stroke: 0.5pt + ink),
        text(font: ("STIX Two Text", "Libertinus Serif"), size: 6.5pt, style: "italic", fill: ink-muted)[(#tag)],
      ),
      align(center, conclusion),
    )
  ]
}

// Quiet typographic status marker for evaluation tables
#let status-tag(label) = text(
  font: ("STIX Two Text", "Libertinus Serif"),
  size: 7.6pt,
  style: if label == "Target" { "italic" } else { "normal" },
  weight: if label == "Measured" { "bold" } else { "regular" },
  fill: if label == "Measured" { ink } else { ink-muted },
  label,
)
