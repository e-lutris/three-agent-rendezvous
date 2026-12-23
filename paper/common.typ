#let in-refs = state("in-refs", false)
#let doc(lang: "en", title: none, title-meta: none, author: none, date-line: none, abstract-name: "Abstract", abstract: none, body) = {
  set document(title: title-meta, author: author)
  set page(paper: "us-letter", margin: (x: 1.15in, y: 1.05in), numbering: "1")
  set text(font: if lang == "ja" { ("Tinos", "Shippori Mincho") } else { ("Tinos", "Shippori Mincho") }, size: if lang == "ja" { 10.3pt } else { 11pt }, lang: lang)
  set par(justify: true, leading: if lang == "ja" { 0.86em } else { 0.66em }, spacing: if lang == "ja" { 1.1em } else { 0.95em })
  set heading(numbering: "1.")
  show heading: it => { set text(size: if it.level == 1 { 13pt } else { 11.5pt }); v(0.5em); it; v(0.2em) }
  set math.equation(numbering: "(1)")
  show math.equation.where(block: true): set block(breakable: false)
  set table(stroke: none, inset: (x: 6pt, y: 3.6pt))
  show emph: it => if lang == "ja" { context { if in-refs.get() { text(style: "italic", it.body) } else { strong(it.body) } } } else { it }
  set enum(numbering: "(a)")
  show ref: it => {
    let el = it.element
    if el != none and el.func() == math.equation { text(fill: black, numbering("(1)", ..counter(math.equation).at(el.location()))) } else { if lang == "ja" and el != none and el.func() == heading { [第 #(counter(heading).at(el.location()).at(0)) 節] } else { it } }
  }
  show figure.where(kind: table): set figure.caption(position: top)
  show figure.caption: set text(size: 0.92em)
  show link: set text(fill: rgb("#1a3f7a"))
  show raw: set text(font: "DejaVu Sans Mono", size: 0.86em)
  align(center)[
    #text(size: 17pt, weight: "bold", title)
    #v(0.5em)
    #author \
    #date-line
  ]
  v(0.6em)
  pad(x: 0.35in, [*#abstract-name.* #abstract])
  v(0.4em)
  body
}
#let thm(name, body, italic: true) = block(width: 100%, above: 1.1em, below: 1.1em)[*#name.* #if italic { emph(body) } else { body }]
#let prf(name, body) = block(width: 100%, above: 1em, below: 1.1em)[_#name._ #body #h(1fr) $square$]
#let rl() = table.hline(stroke: 0.6pt)
#let rt() = table.hline(stroke: 0.3pt)

// The map M7 drawn on a circle. Loops at 0, 4, 5.
#let map7 = {
  let R = 62pt
  let c = 84pt
  let pos(i, r: R) = (c + r * calc.sin(i * 360deg / 7), c - r * calc.cos(i * 360deg / 7))
  box(width: 2 * c, height: 2 * c, {
    for i in range(7) {
      for j in range(i + 1, 7) {
        if calc.rem(i + j, 7) in (0, 1, 3) {
          place(top + left, line(start: pos(i), end: pos(j), stroke: 0.8pt + luma(70)))
        }
      }
    }
    for i in (0, 4, 5) {
      let (x, y) = pos(i, r: R + 13pt)
      place(top + left, dx: x - 8pt, dy: y - 8pt, circle(radius: 8pt, stroke: 0.8pt + luma(70)))
    }
    for i in range(7) {
      let (x, y) = pos(i)
      place(top + left, dx: x - 8.5pt, dy: y - 8.5pt, circle(radius: 8.5pt, fill: white, stroke: 0.9pt, align(center + horizon, text(size: 9.5pt, str(i)))))
    }
  })
}
// The Heawood graph: black b_i, white w_j, joined iff i + j mod 7 in {0,1,3}.
#let heawood = {
  let R = 66pt
  let c = 84pt
  // Hamiltonian cycle b0 w0 b1 w6 b2 w5 ... : sums alternate 0, 1 mod 7
  let seq = ()
  for k in range(7) { seq.push(("b", k)); seq.push(("w", calc.rem(7 - k, 7))) }
  let at(k) = (c + R * calc.sin(k * 360deg / 14), c - R * calc.cos(k * 360deg / 14))
  box(width: 2 * c, height: 2 * c, {
    for (p, u) in seq.enumerate() { for (q, v) in seq.enumerate() {
      if u.at(0) == "b" and v.at(0) == "w" and calc.rem(u.at(1) + v.at(1), 7) in (0, 1, 3) {
        place(top + left, line(start: at(p), end: at(q), stroke: 0.7pt + luma(90)))
      }
    } }
    for (p, u) in seq.enumerate() {
      let (x, y) = at(p)
      let b = u.at(0) == "b"
      place(top + left, dx: x - 7.5pt, dy: y - 7.5pt, circle(radius: 7.5pt, fill: if b { luma(40) } else { white }, stroke: 0.8pt,
        align(center + horizon, text(size: 8pt, fill: if b { white } else { black }, str(u.at(1))))))
    }
  })
}

// ---------------------------------------------------------------- references
#let ax(id) = link("https://arxiv.org/abs/" + id, "arXiv:" + id)
#let doi(id) = link("https://doi.org/" + id, "doi:" + id)
#let refs = (
  mir: [P. Mironowicz. Entangled rendezvous: a possible application of Bell non-locality for mobile agents on networks. _New Journal of Physics_ 25, 013023, 2023. #ax("2207.14404").],
  vm: [G. Viola and P. Mironowicz. Quantum strategies for rendezvous and domination tasks on graphs with mobile agents. _Physical Review A_ 109, 042201, 2024. #ax("2311.11817"), version 3, 2026.],
  tucker: [J. Tucker, P. Strange, P. Mironowicz and J. Quintanilla. Quantum-assisted rendezvous on graphs: explicit algorithms and quantum computer simulations. _New Journal of Physics_ 26, 093038, 2024. #ax("2405.14951").],
  weeks: [C. Weeks, P. Strange, P. Drmota and J. Quintanilla. Quantum-assisted domination games on cycle graphs. _New Journal of Physics_ 28, 074501, 2026. #ax("2511.15802").],
  vorobev: [N. N. Vorob'ev. Consistent families of measures and their extensions. _Theory of Probability and Its Applications_ 7(2), 147–163, 1962. #doi("10.1137/1107014").],
  wj: [M. J. Wainwright and M. I. Jordan. Treewidth-based conditions for exactness of the Sherali–Adams and Lasserre relaxations. Technical Report 671, Department of Statistics, University of California, Berkeley, 2004.],
  barbosa: [R. Soares Barbosa. On monogamy of non-locality and macroscopic averages: examples and preliminary results. _Electronic Proceedings in Theoretical Computer Science_ 172, 2014. #doi("10.4204/EPTCS.172.4"), #ax("1412.8541").],
  tds: [B. M. Terhal, A. C. Doherty and D. Schwab. Symmetric extensions of quantum states and local hidden variable theories. _Physical Review Letters_ 90, 157903, 2003. #ax("quant-ph/0210053").],
  mag: [Ll. Masanes, A. Acín and N. Gisin. General properties of nonsignaling theories. _Physical Review A_ 73, 012112, 2006. #ax("quant-ph/0508016").],
  kempe: [J. Kempe, H. Kobayashi, K. Matsumoto, B. Toner and T. Vidick. Entangled games are hard to approximate. _SIAM Journal on Computing_ 40(3), 848–877, 2011. #ax("0704.2903").],
  lssd: [C. Majenz, M. Ozols, C. Schaffner and M. Tahmasbi. Local simultaneous state discrimination. _Physical Review A_ 109, 052217, 2024. #ax("2111.01209").],
  lssd2: [L. Escolà-Farràs, J. Has, M. Ozols, C. Schaffner and M. Tahmasbi. Parallel repetition of local simultaneous state discrimination. _Quantum_ 9, 1706, 2025. #ax("2211.06456").],
  rama: [R. Ramanathan, A. Soeda, P. Kurzyński and D. Kaszlikowski. Generalized monogamy of contextual inequalities from the no-disturbance principle. _Physical Review Letters_ 109, 050404, 2012. #ax("1201.5836").],
  toner: [B. Toner. Monogamy of non-local quantum correlations. _Proceedings of the Royal Society A_ 465, 59–69, 2009. #ax("quant-ph/0601172").],
  npa: [M. Navascués, S. Pironio and A. Acín. A convergent hierarchy of semidefinite programs characterizing the set of quantum correlations. _New Journal of Physics_ 10, 073013, 2008. #ax("0803.4290").],
  lorian: [I. Lorian and J. E. Avron. The Mermin–Peres magic square game with three or more players. Preprint, 2026. #ax("2610.06534").],
  faleiro: [R. Faleiro, F. Hirsch, E. Zambrini Cruzeiro and N. Gisin. Bell inequalities from outcome equalities. _Physical Review A_ 114, 032448, 2026. #ax("2603.17030").],
)
#let C(..keys) = {
  let n = keys.pos().map(k => refs.keys().position(x => x == k) + 1).sorted()
  [\[#n.map(str).join(", ")\]]
}
#let reference-list = {
  in-refs.update(true)
  set text(size: 0.88em)
  for (i, r) in refs.values().enumerate() { grid(columns: (2.2em, 1fr), row-gutter: 0pt, [\[#(i + 1)\]], r); v(-0.25em) }
}
