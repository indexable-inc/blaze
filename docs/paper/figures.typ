// Idiomatic monochrome architectural diagrams for the Blaze monograph.
// Set in STIX Two Text with crisp hairline frames and conceptual clarity.

#import "template.typ": ink, ink-soft, ink-muted, hairline, hairline-mid, surface

#let node(
  title,
  body,
  fill: white,
  stroke: 0.5pt + hairline-mid,
  width: auto,
  inset: (x: 6.5pt, y: 5.5pt),
) = box(
  width: width,
  fill: fill,
  stroke: stroke,
  radius: 1pt,
  inset: inset,
)[
  #set par(justify: false, leading: 0.48em, first-line-indent: 0pt)
  #align(center)[
    #text(font: ("STIX Two Text", "Libertinus Serif"), size: 7.8pt, weight: "bold", fill: ink, title)
    #if body != none {
      v(2.5pt)
      text(font: ("STIX Two Text", "Libertinus Serif"), size: 6.9pt, fill: ink-soft, body)
    }
  ]
]

#let arrow-right(len: 8pt) = box(baseline: 0pt, inset: (x: 1pt))[
  #stack(
    dir: ltr,
    align(horizon, line(length: len, stroke: 0.55pt + ink-muted)),
    align(horizon, polygon(fill: ink-muted, (0pt, -2pt), (3.6pt, 0pt), (0pt, 2pt))),
  )
]

#let arrow-down(len: 10pt) = align(center)[
  #stack(
    dir: ttb,
    align(center, line(angle: 90deg, length: len, stroke: 0.55pt + ink-muted)),
    align(center, polygon(fill: ink-muted, (-2pt, 0pt), (2pt, 0pt), (0pt, 3.6pt))),
  )
]

#let diagram-frame(body) = block(
  width: 100%,
  fill: surface,
  stroke: 0.45pt + hairline,
  inset: (x: 11pt, y: 10pt),
  body,
)

#let fig-pipeline() = diagram-frame[
  #set par(justify: false, leading: 0.48em, first-line-indent: 0pt)
  #text(size: 7.2pt, weight: "bold", fill: ink-muted, tracking: 0.10em, smallcaps[Stage 1 · Demand-Driven Item-Granular Front End])
  #v(5.5pt)
  #grid(
    columns: (1fr, auto, 1fr, auto, 1fr, auto, 1fr, auto, 1.15fr),
    align: horizon,
    column-gutter: 2pt,
    node([Code DB], [Transactional overlays & alpha-equiv. IDs], width: 100%),
    arrow-right(len: 6pt),
    node([Item Outline], [Normalized token keys (\~1~μs/line)], width: 100%),
    arrow-right(len: 6pt),
    node([Names & Cfg], [Module cells, glob edges & BDDs], width: 100%),
    arrow-right(len: 6pt),
    node([Type & Flow], [Trait solving, borrow & effect checks], width: 100%),
    arrow-right(len: 6pt),
    node([Polymorph], [Shape dedup & witness generics], width: 100%, stroke: 0.75pt + ink),
  )

  #v(6pt)
  #arrow-down(len: 10pt)
  #v(5pt)

  #grid(
    columns: (1.02fr, auto, 1.52fr, auto, 1.38fr),
    align: horizon,
    column-gutter: 4pt,
    block(width: 100%, fill: white, stroke: 0.75pt + ink, inset: (x: 8pt, y: 7pt))[
      #align(center)[
        #text(size: 7.8pt, weight: "bold", fill: ink)[Content-Addressed Store] \
        #v(3pt)
        #text(size: 6.8pt, fill: ink-soft)[
          Immutable BLAKE3 records \
          Kernel page cache = sole cache \
          Verify-once segments \
          Join-semilattice PGO
        ]
      ]
    ],
    arrow-right(len: 6pt),
    block(width: 100%, fill: white, stroke: 0.45pt + hairline-mid, inset: (x: 7pt, y: 6.5pt))[
      #text(size: 7.0pt, weight: "bold", fill: ink-muted, tracking: 0.08em, smallcaps[Stage 2 · Unified Non-LLVM Backend])
      #v(5pt)
      #grid(
        columns: (1fr, 1fr),
        column-gutter: 6pt,
        node([Cold Path], [Deforested isel (0 LIR allocs) → fast linear-scan RA], width: 100%, fill: surface, inset: 5pt),
        node([Hot Path], [Acyclic e-graph, MemorySSA, Kahn+LPT LTO → full RA], width: 100%, fill: surface, inset: 5pt),
      )
    ],
    arrow-right(len: 6pt),
    block(width: 100%, fill: white, stroke: 0.45pt + hairline-mid, inset: (x: 7pt, y: 6.5pt))[
      #text(size: 7.0pt, weight: "bold", fill: ink-muted, tracking: 0.08em, smallcaps[Stage 3 · Execution & Export])
      #v(5pt)
      #grid(
        columns: (1fr, 1fr),
        column-gutter: 6pt,
        node([Lazy JIT], [Slot words, warm `mmap` images, OSR & tier-up], width: 100%, fill: surface, inset: 5pt),
        node([AOT Export], [Parallel ICF & prefix-sum Mach-O / ELF / PE], width: 100%, fill: surface, inset: 5pt),
      )
    ],
  )
]

#let fig-cas-soundness() = diagram-frame[
  #set par(justify: false, leading: 0.45em, first-line-indent: 0pt)
  #grid(
    columns: (1fr, auto, 1.15fr),
    align: horizon,
    column-gutter: 3.5pt,
    node([Pre-Work Key $K$], [Domain, token digest & producer (no paths)], width: 100%, inset: 4.5pt),
    arrow-right(len: 6pt),
    node([Pure Task $f(K)$], [Sealed reader; parks on missing facts], width: 100%, stroke: 0.75pt + ink, inset: 4.5pt),
  )
  #v(4pt)
  #arrow-down(len: 7pt)
  #v(3pt)
  #block(width: 100%, fill: white, stroke: 0.5pt + hairline-mid, inset: (x: 6pt, y: 5pt))[
    #align(center, text(size: 7.3pt, weight: "bold", fill: ink)[Immutable Record $(V, R)$])
    #v(3.5pt)
    #grid(
      columns: (1fr, 1fr),
      column-gutter: 4.5pt,
      block(width: 100%, fill: surface, stroke: 0.35pt + hairline, inset: 4pt)[
        #text(size: 6.6pt, weight: "bold", fill: ink)[Positive Reads] \
        #v(1.5pt)
        #text(size: 6.2pt, fill: ink-soft)[Signatures, layouts, cfg values, callee IDs]
      ],
      block(width: 100%, fill: surface, stroke: 0.35pt + hairline, inset: 4pt)[
        #text(size: 6.6pt, weight: "bold", fill: ink)[Negative Reads] \
        #v(1.5pt)
        #text(size: 6.2pt, fill: ink-soft)[Absent impls, unresolved names, glob edges]
      ],
    )
  ]
  #v(4.5pt)
  #align(center, text(size: 6.5pt, style: "italic", fill: ink-muted)[
    Early cut-off: unrelated edits alter $0$ rows in $R$ #sym.arrow.r in-place reuse via `mmap`.
  ])
]

#let fig-confinement() = diagram-frame[
  #set par(justify: false, leading: 0.50em, first-line-indent: 0pt)
  #grid(
    columns: (0.9fr, 1.38fr, 1.0fr),
    column-gutter: 9pt,
    align: top,
    block(width: 100%, fill: white, stroke: 0.45pt + hairline-mid, inset: (x: 8.5pt, y: 8pt))[
      #text(size: 7.2pt, weight: "bold", fill: ink-muted, tracking: 0.08em, smallcaps[Tier 0 · Reflection])
      #v(4pt)
      #line(length: 100%, stroke: 0.35pt + hairline)
      #v(5pt)
      #text(size: 7.0pt, fill: ink-soft)[
        *Scope:* Blaze & `bstd` libraries \
        #v(3pt)
        *Mechanism:* Compile-time reflection, declarative layouts, bounded-fuel NbE \
        #v(3pt)
        *Isolation:* Pure evaluation—zero proc macros, zero syscalls
      ]
    ],
    block(width: 100%, fill: white, stroke: 0.85pt + ink, inset: (x: 8.5pt, y: 8pt))[
      #text(size: 7.2pt, weight: "bold", fill: ink, tracking: 0.08em, smallcaps[Tier 1 · Lean-Verified AArch64 SFI])
      #v(4pt)
      #line(length: 100%, stroke: 0.35pt + hairline)
      #v(5pt)
      #text(size: 7.0pt, fill: ink-soft)[
        *Scope:* Pure-Rust macros, build scripts, generic `std`, isolated actors \
        #v(2pt)
        *Verifier:* Zero-unsafe binary checker mirroring Lean 4 soundness proof
      ]
      #v(6pt)
      #grid(
        columns: (0.85fr, 1.45fr, 0.85fr, 0.85fr),
        column-gutter: 4pt,
        node([`x26`], [Base], width: 100%, fill: surface, stroke: 0.35pt + hairline-mid, inset: (x: 3pt, y: 3.5pt)),
        node([`x25`/UXTW], [Mask], width: 100%, fill: surface, stroke: 0.35pt + hairline-mid, inset: (x: 3pt, y: 3.5pt)),
        node([`x27`], [Fuel], width: 100%, fill: surface, stroke: 0.35pt + hairline-mid, inset: (x: 3pt, y: 3.5pt)),
        node([`x23`], [PAL], width: 100%, fill: surface, stroke: 0.55pt + ink, inset: (x: 3pt, y: 3.5pt)),
      )
      #v(5pt)
      #align(center, text(size: 6.6pt, style: "italic", fill: ink-muted)[
        Zero syscalls · Shadow stack · Relocatable & live-migratable · Zero WASM
      ])
    ],
    block(width: 100%, fill: white, stroke: 0.45pt + hairline-mid, inset: (x: 8.5pt, y: 8pt))[
      #text(size: 7.2pt, weight: "bold", fill: ink-muted, tracking: 0.08em, smallcaps[Tier 2 · Hypervisor])
      #v(4pt)
      #line(length: 100%, stroke: 0.35pt + hairline)
      #v(5pt)
      #text(size: 7.0pt, fill: ink-soft)[
        *Scope:* Shell-out build scripts, C/FFI libraries, explicit `unsafe` \
        #v(3pt)
        *Mechanism:* Anonymous-memory hypervisors (macOS, KVM, WHPX) & OS sandboxes \
        #v(3pt)
        *Sentry:* Deterministic syscall sentry tracing every read and miss
      ]
    ],
  )
]

#let fig-witness() = diagram-frame[
  #set par(justify: false, leading: 0.45em, first-line-indent: 0pt)
  #grid(
    columns: (0.95fr, auto, 1.30fr),
    align: horizon,
    column-gutter: 4pt,
    stack(
      dir: ttb,
      spacing: 3.5pt,
      node([$f chevron.l T_1 chevron.r$], [2-inst trampoline + $W_1$], width: 100%, inset: 3.5pt),
      node([$f chevron.l T_2 chevron.r$], [2-inst trampoline + $W_2$], width: 100%, inset: 3.5pt),
      node([$f chevron.l T_N chevron.r$], [2-inst trampoline + $W_N$], width: 100%, inset: 3.5pt),
    ),
    arrow-right(len: 6pt),
    stack(
      dir: ttb,
      spacing: 4pt,
      node(
        [Cold: 1#sym.times Shared Witness Body],
        [Reference & by-value dynamic stack alloc via deforested fast path],
        width: 100%,
        fill: white,
        stroke: 0.5pt + hairline-mid,
        inset: 4.5pt,
      ),
      align(center, text(size: 6.3pt, style: "italic", fill: ink-muted)[#sym.arrow.b Hot ($>= 64$ calls or PGO)]),
      node(
        [Hot: Monomorphic Opt],
        [Devirtualized e-graph + full RA; atomic slot promotion],
        width: 100%,
        fill: white,
        stroke: 0.85pt + ink,
        inset: 4.5pt,
      ),
    ),
  )
]
