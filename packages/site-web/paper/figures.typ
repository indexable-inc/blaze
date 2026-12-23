// Idiomatic monochrome architectural diagrams for the Blaze monograph.
// Set in STIX Two Text with crisp hairline frames and conceptual clarity.

#import "template.typ": ink, ink-soft, ink-muted, link-ink, hairline, hairline-mid, surface

#let bar-base = rgb("#C6CDD6")
#let bar-blaze = link-ink
#let accent-warm = rgb("#B8432B")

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
    node([Generics], [Shape dedup & witness tables], width: 100%, stroke: 0.75pt + ink),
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
        node([Cold Path], [Streaming cold isel (0 LIR allocs) → linear-scan RA], width: 100%, fill: surface, inset: 5pt),
        node([Hot Path], [Acyclic e-graph, MemorySSA, Kahn + LPT LTO → full RA], width: 100%, fill: surface, inset: 5pt),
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
    node([Pure Task $f(K)$], [Sealed reads; waits for missing facts], width: 100%, stroke: 0.75pt + ink, inset: 4.5pt),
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
        [Cold: One Shared Witness Body],
        [References & by-value dynamic stack alloc via streaming cold path],
        width: 100%,
        fill: white,
        stroke: 0.5pt + hairline-mid,
        inset: 4.5pt,
      ),
      align(center, text(size: 6.3pt, style: "italic", fill: ink-muted)[#sym.arrow.b Hot ($>= 64$ calls or PGO)]),
      node(
        [Hot: Specialized Body],
        [Devirtualized e-graph + full RA; atomic slot promotion],
        width: 100%,
        fill: white,
        stroke: 0.85pt + ink,
        inset: 4.5pt,
      ),
    ),
  )
]

// ----------------------------------------------------------------------------
// CHART A: Real-World Incremental Rebuild Speedup (Cargo vs. Blaze, 6 Repos)
// ----------------------------------------------------------------------------
#let fig-chart-rebuilds() = diagram-frame[
  #set par(justify: false, leading: 0.45em, first-line-indent: 0pt)
  #let max-s = 24.0
  #let rows = (
    ("bevy", "3D engine", 22.8, 0.884, "22.8 s", "884 ms", "26×"),
    ("bun", "JS runtime", 10.6, 0.486, "10.6 s", "486 ms", "22×"),
    ("nushell", "Shell", 7.20, 0.323, "7.20 s", "323 ms", "22×"),
    ("helix", "Code editor", 6.84, 0.082, "6.84 s", "82 ms", "83×"),
    ("just", "Task runner", 1.51, 0.043, "1.51 s", "43 ms", "35×"),
    ("ripgrep", "Text search", 1.18, 0.062, "1.18 s", "62 ms", "19×"),
  )

  #grid(
    columns: (1fr, auto),
    align: (left + horizon, right + horizon),
    text(size: 7.4pt, weight: "bold", fill: ink-muted, tracking: 0.09em, smallcaps[One-Function Incremental Rebuild · Linear Scale (0–24 s)]),
    stack(
      dir: ltr,
      spacing: 10pt,
      stack(dir: ltr, spacing: 3.5pt, align(horizon, rect(width: 7.5pt, height: 5.5pt, fill: bar-base, radius: 0.8pt)), text(size: 7.2pt, fill: ink-soft)[Cargo]),
      stack(dir: ltr, spacing: 3.5pt, align(horizon, rect(width: 7.5pt, height: 5.5pt, fill: bar-blaze, radius: 0.8pt)), text(size: 7.2pt, weight: "bold", fill: ink)[Blaze]),
    ),
  )
  #v(5pt)
  #line(length: 100%, stroke: 0.4pt + hairline)
  #v(4pt)

  #grid(
    columns: (1.05fr, 3.15fr, 0.56fr, 0.62fr, 0.48fr),
    column-gutter: 7pt,
    row-gutter: 5.5pt,
    align: (left + horizon, left + horizon, right + horizon, right + horizon, right + horizon),
    text(size: 6.7pt, weight: "bold", fill: ink-muted, smallcaps[Project]),
    box(width: 100%, height: 9pt)[
      #for tick in (0, 5, 10, 15, 20) {
        let pct = (tick / max-s) * 100%
        place(left + bottom, dx: pct, text(size: 6.4pt, fill: ink-muted)[#tick s])
      }
    ],
    text(size: 6.7pt, weight: "bold", fill: ink-muted, smallcaps[Cargo]),
    text(size: 6.7pt, weight: "bold", fill: bar-blaze, smallcaps[Blaze]),
    text(size: 6.7pt, weight: "bold", fill: accent-warm, smallcaps[Speedup]),
    ..rows.map(((name, desc, cargo-s, blaze-s, cargo-lbl, blaze-lbl, mult)) => (
      [
        #text(size: 7.9pt, weight: "bold", fill: ink, name)
        #h(3pt)
        #text(size: 6.8pt, fill: ink-muted, desc)
      ],
      box(width: 100%, height: 14.5pt)[
        // Subtle vertical reference gridlines
        #for tick in (0, 5, 10, 15, 20) {
          let pct = (tick / max-s) * 100%
          place(left + top, dx: pct, line(angle: 90deg, length: 14.5pt, stroke: 0.35pt + hairline))
        }
        // Cargo bar (top)
        #place(left + top, dy: 1.5pt, rect(width: calc.max(1.2%, (cargo-s / max-s) * 100%), height: 5pt, fill: bar-base, radius: 0.8pt))
        // Blaze bar (bottom, minimum 1.1% so 43ms remains clearly visible)
        #place(left + top, dy: 8pt, rect(width: calc.max(1.1%, (blaze-s / max-s) * 100%), height: 5pt, fill: bar-blaze, radius: 0.8pt))
      ],
      text(font: ("Berkeley Mono", "Fira Code"), size: 7.3pt, fill: ink-soft, cargo-lbl),
      text(font: ("Berkeley Mono", "Fira Code"), size: 7.4pt, weight: "bold", fill: bar-blaze, blaze-lbl),
      text(font: ("Berkeley Mono", "Fira Code"), size: 7.5pt, weight: "bold", fill: accent-warm, mult),
    )).flatten()
  )
]

// ----------------------------------------------------------------------------
// CHART B: Interactive Latency vs. OS Process-Spawn Floor (Log10 Lollipop)
// ----------------------------------------------------------------------------
#let fig-chart-floor() = diagram-frame[
  #set par(justify: false, leading: 0.44em, first-line-indent: 0pt)
  // Log10 domain: 1 ms (0.0) to 200 ms (2.301)
  #let log-max = calc.log(200.0, base: 10)
  #let floor-pct = (calc.log(1.81, base: 10) / log-max) * 100%
  #let items = (
    ("/usr/bin/true (OS spawn floor)", 1.81, "1.81 ms", true),
    ("blaze --version (64.2 MB)", 3.17, "3.17 ms", false),
    ("Warm no-op check (7.9 MB RSS)", 4.69, "4.69 ms", false),
    ("1-file edit, 500 submodules", 24.1, "24.1 ms", false),
    ("1-file edit, ripgrep regex", 39.1, "39.1 ms", false),
    ("Warm check -p blaze-cli", 110.0, "110 ms", false),
  )

  #text(size: 7.2pt, weight: "bold", fill: ink-muted, tracking: 0.08em, smallcaps[Apple M5 Max Latency vs. Process-Spawn Floor (Log Scale)])
  #v(4.5pt)
  #line(length: 100%, stroke: 0.4pt + hairline)
  #v(4pt)

  #grid(
    columns: (1.50fr, 1.55fr, 0.72fr),
    column-gutter: 5pt,
    row-gutter: 4.5pt,
    align: (left + horizon, left + horizon, right + horizon),
    text(size: 6.5pt, weight: "bold", fill: ink-muted, smallcaps[Workload]),
    box(width: 100%, height: 9pt)[
      #for tick in (1, 3, 10, 30, 100) {
        let pct = (calc.log(float(tick), base: 10) / log-max) * 100%
        place(left + bottom, dx: pct - 3pt, text(size: 6.2pt, fill: ink-muted)[#tick])
      }
    ],
    text(size: 6.5pt, weight: "bold", fill: ink-muted, smallcaps[Time]),
    ..items.map(((label, ms, ms-lbl, is-floor)) => {
      let pct = (calc.log(ms, base: 10) / log-max) * 100%
      let col = if is-floor { accent-warm } else { bar-blaze }
      (
        text(size: 7.1pt, weight: if is-floor { "regular" } else { "medium" }, style: if is-floor { "italic" } else { "normal" }, fill: if is-floor { ink-soft } else { ink }, label),
        box(width: 100%, height: 11pt)[
          #for tick in (1, 3, 10, 30, 100) {
            let tpct = (calc.log(float(tick), base: 10) / log-max) * 100%
            place(left + top, dx: tpct, line(angle: 90deg, length: 11pt, stroke: 0.35pt + hairline))
          }
          // Vertical dashed floor marker at 1.81 ms
          #place(left + top, dx: floor-pct, line(angle: 90deg, length: 11pt, stroke: (paint: accent-warm, thickness: 0.55pt, dash: "densely-dotted")))
          // Lollipop stem + dot
          #place(left + horizon, rect(width: pct, height: 1.6pt, fill: if is-floor { bar-base } else { col }))
          #place(left + horizon, dx: pct - 2.3pt, circle(radius: 2.3pt, fill: col))
        ],
        text(font: ("Berkeley Mono", "Fira Code"), size: 7.0pt, weight: if is-floor { "regular" } else { "bold" }, fill: col, ms-lbl),
      )
    }).flatten()
  )
  #v(3pt)
  #align(right, text(size: 6.3pt, style: "italic", fill: ink-muted)[
    Dotted line: macOS /usr/bin/true floor (1.81 ms); warm no-op is +2.88 ms.
  ])
]

// ----------------------------------------------------------------------------
// CHART C: Three-Panel Small-Multiples Systems Co-Design Payoffs
// ----------------------------------------------------------------------------
#let fig-chart-payoffs() = diagram-frame[
  #set par(justify: false, leading: 0.44em, first-line-indent: 0pt)
  #grid(
    columns: (1.18fr, 1.02fr, 0.92fr),
    column-gutter: 12pt,
    align: top,

    // Panel (a): Normalized Reductions (Before = 100% -> After)
    block(width: 100%, fill: white, stroke: 0.45pt + hairline, inset: (x: 7pt, y: 6.5pt))[
      #text(size: 6.9pt, weight: "bold", fill: ink, tracking: 0.06em, smallcaps[(a) Footprint, Tests & Codegen])
      #v(2pt)
      #text(size: 6.2pt, fill: ink-muted)[Normalized to baseline (100% = before; shorter is better)]
      #v(5.5pt)
      #let p1 = (
        ("Test disk", 5.9 / 88.0, "88 → 5.9 GB", "−93%"),
        ("Test runtime", 146.5 / 975.0, "975 → 146.5 s", "6.6×"),
        ("Mach-O patch", 16.5 / 44.4, "44.4 → 16.5 ms", "2.7×"),
        ("Cold spills", 80.0 / 788.0, "788 → 80", "10×"),
      )
      #for (lbl, frac, detail, badge) in p1 {
        grid(
          columns: (1fr, auto),
          align: (left, right),
          text(size: 6.9pt, weight: "bold", fill: ink, lbl),
          [
            #text(font: ("Berkeley Mono", "Fira Code"), size: 6.3pt, fill: ink-muted, detail)
            #h(3pt)
            #text(font: ("Berkeley Mono", "Fira Code"), size: 6.6pt, weight: "bold", fill: accent-warm, badge)
          ],
        )
        v(2pt)
        box(width: 100%, height: 7.5pt)[
          #place(left + top, rect(width: 100%, height: 3.2pt, fill: bar-base, radius: 0.5pt))
          #place(left + top, dy: 4.1pt, rect(width: calc.max(3%, frac * 100%), height: 3.2pt, fill: bar-blaze, radius: 0.5pt))
        ]
        v(4.5pt)
      }
    ],

    // Panel (b): Non-LLVM AArch64 Throughput vs. rustc/LLVM (1.00x baseline)
    block(width: 100%, fill: white, stroke: 0.45pt + hairline, inset: (x: 7pt, y: 6.5pt))[
      #text(size: 6.9pt, weight: "bold", fill: ink, tracking: 0.06em, smallcaps[(b) `blaze-zstd` vs. `rustc`/LLVM])
      #v(2pt)
      #text(size: 6.2pt, fill: ink-muted)[Throughput ratio on M5 Max (1.00× = LLVM `-O3`)]
      #v(5.5pt)
      #let max-r = 1.15
      #let ref-x = (1.0 / max-r) * 100%
      #let p2 = (
        ("Fast compress (−1)", 1.007, "792.6 MB/s", "1.007×"),
        ("Default compress (−3)", 0.959, "564.6 MB/s", "0.959×"),
        ("Decompress (high)", 1.002, "3,165 MB/s", "1.002×"),
        ("Decompress (low)", 0.989, "3,122 MB/s", "0.989×"),
      )
      #for (lbl, ratio, mbps, rlbl) in p2 {
        grid(
          columns: (1fr, auto),
          align: (left, right),
          text(size: 6.8pt, weight: "bold", fill: ink, lbl),
          text(font: ("Berkeley Mono", "Fira Code"), size: 6.5pt, weight: "bold", fill: if ratio >= 1.0 { bar-blaze } else { ink-soft }, rlbl),
        )
        v(2pt)
        box(width: 100%, height: 7.5pt)[
          #place(left + top, rect(width: 100%, height: 7.5pt, fill: surface, radius: 0.6pt))
          #place(left + top, dy: 1.4pt, rect(width: (ratio / max-r) * 100%, height: 4.7pt, fill: bar-blaze, radius: 0.6pt))
          #place(left + top, dx: ref-x, line(angle: 90deg, length: 7.5pt, stroke: (paint: accent-warm, thickness: 0.65pt, dash: "densely-dotted")))
        ]
        v(1pt)
        align(right, text(size: 5.9pt, fill: ink-muted, mbps))
        v(2.5pt)
      }
      #v(1pt)
      #text(size: 6.1pt, style: "italic", fill: ink-muted)[Bit-identical output; 14–113 fewer hot-leaf insts.]
    ],

    // Panel (c): Compact CAS Index Density (bits / entry)
    block(width: 100%, fill: white, stroke: 0.45pt + hairline, inset: (x: 7pt, y: 6.5pt))[
      #text(size: 6.9pt, weight: "bold", fill: ink, tracking: 0.06em, smallcaps[(c) CAS Index Density])
      #v(2pt)
      #text(size: 6.2pt, fill: ink-muted)[Bits per key or node (lower is better)]
      #v(5.5pt)
      #let max-b = 15.0
      #let p3 = (
        ("Bloom (12–15 b/key)", 12.0, "12.0 b/key", true),
        ("RibbonFilter (0.4% FP)", 8.30, "8.30 b/key", false),
        ("PtrHash (0 collisions)", 2.63, "2.63 b/key", false),
        ("Succinct BP tree", 2.28, "2.28 b/node", false),
      )
      #for (lbl, bits, blbl, is-base) in p3 {
        grid(
          columns: (1fr, auto),
          align: (left, right),
          text(size: 6.8pt, weight: if is-base { "regular" } else { "bold" }, fill: if is-base { ink-soft } else { ink }, lbl),
          text(font: ("Berkeley Mono", "Fira Code"), size: 6.5pt, weight: if is-base { "regular" } else { "bold" }, fill: if is-base { ink-muted } else { bar-blaze }, blbl),
        )
        v(2pt)
        box(width: 100%, height: 6.8pt)[
          #place(left + top, rect(width: 100%, height: 6.8pt, fill: surface, radius: 0.6pt))
          #place(left + top, dy: 1.2pt, rect(width: (bits / max-b) * 100%, height: 4.4pt, fill: if is-base { bar-base } else { bar-blaze }, radius: 0.6pt))
        ]
        v(5.5pt)
      }
      #v(1pt)
      #text(size: 6.1pt, style: "italic", fill: ink-muted)[31% smaller than Bloom; 56–84× smaller than pointers.]
    ],
  )
]
