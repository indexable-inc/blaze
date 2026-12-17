#set document(title: "What Blaze is for", author: "Andrew Gazelka", date: none)
#set page(paper: "us-letter", margin: (x: 72pt, y: 60pt))
#let ink = rgb("#162a24")
#let ember = rgb("#ac410e")
#set text(font: "Libertinus Serif", size: 14pt, fill: ink, lang: "en", hyphenate: false)
#set par(leading: 0.54em)
#let label(body) = text(font: "DejaVu Sans Mono", size: 9pt, fill: ember, body)
#show heading: it => block(above: 23pt, below: 10pt)[
  #text(size: 17pt, weight: "bold", it.body)
]

#label[ANDREW GAZELKA] #h(1fr) #link("https://ix.dev/blaze/")[#label[ix.dev/blaze]]
#line(length: 100%, stroke: 0.7pt + ember)
#v(8pt)
#text(size: 38pt, weight: "bold")[What Blaze is for]

#block(above: 17pt, below: 20pt)[
  #set par(leading: 0.4em)
  #text(size: 20pt, fill: ember)[Agents can try a thousand implementations. \
  We still have to decide what counts as better.]
]

Adding ten coding agents to a project is easy. Giving each of them fast feedback on every change is harder. How many changes can the team verify in an hour?

= Start with the Rust you already have
We want you to open an existing Rust project, change a function and see the result as quickly as you would in a dynamic language. That short loop should survive the move from a small experiment to a million lines of code.

= Take one language all the way
A parser you wrote for a script should also run on a server or a bare-metal device. You should be able to choose how it uses memory and get machine code as efficient as you could write by hand, without translating the parser into another language.

= Let good APIs replace bad ones
If a clearer API makes a common mistake impossible, we should be willing to break the old one. Editions let teams choose when to move. A migration should come with the change so agents can update callers and tests can catch mistakes.

= Measure what matters
Language models can hill-climb by changing an implementation, running tests and measuring the result on real projects. Every part of Blaze should be open to replacement. If a faster compiler leaves ten agents waiting just as long for their test results, we still have work to do.
