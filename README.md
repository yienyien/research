# Trees, Forests and the Formal Lumberjack

```text
                                  .-~~~-.
                                 /_______\    ____
                                 | o   o |   |    \
                                 |  \_/  |   |____/
                                  \#####/      ||
                               .--'#####'--.   ||            data
                               / |+|+|+|+| \___||          /      \
   user       tags     items     |+|+|+|+|     ||       user      items      tags
    |         /  \     / | \     |_______|     ''        |        / | \      /  \
  "ada"    "x"   "y"  3  1  4     |  |  |              "ada"     3  1  4  "x"   "y"
                                 _|  |  |_
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
```

© 2009–2026 Aurélien Moreau — content under [CC BY 4.0](LICENSE), Lean proofs
under [Apache 2.0](LICENSE-APACHE), tooling under [MIT](LICENSE-MIT) (details
[below](#license)).

LaTeX sources of my PhD thesis and of the papers that build on it, with the
Lean proofs of their results.

- **Thesis** (in French): *Mise en œuvre automatique de processus métier dans le
  domaine des architectures orientées services* — Université Paris VI (Pierre et
  Marie Curie), defended on 9 April 2009. The toolchain and layout were
  modernised in 2026; the 2009 content is kept.
- **Papers**: follow-up work on adapting data between schemas, the subject of
  thesis chapter 5. The first one, *Bounded Repairability of JSON Schemas*
  (`papers/json-bounded-repair/`), characterises when every document of a
  JSON schema can be repaired into a document of another schema with a bounded
  number of edits; its main theorem is machine-checked in Lean (`formal/`).
  It is a preprint, not yet peer reviewed. Each paper is written in French,
  then translated into English; both versions live side by side.

PDFs are attached to the [releases](https://github.com/yienyien/research/releases):
the thesis as defended is in
[`thesis-2009`](https://github.com/yienyien/research/releases/tag/thesis-2009).

## Layout

```
common/        shared by every document
  notation.sty   math notation of the formal framework (no layout, no words)
  references.bib single bibliography
thesis/        the thesis: thesis.tex, chapters/, appendices/, figures/
papers/<name>/ one folder per paper: <name>-fr.tex, <name>-en.tex, figures/
notes/         working notes in French (Markdown), e.g. the state of the art
               on tree edit distances
formal/        Lean 4 proofs of results stated in the papers and notes
docs/          style-guide.md: the writing rules used to proofread the thesis
scripts/       build.sh (build documents), check-log.sh (fail on unresolved
               references, citations, files or duplicate labels)
```

Figures are kept as editable sources (`.svg`, `.dot`, `.png`, `.pdf`, and
pgfplots charts drawn from `.data` files); PDFs are generated into each
document's `build/` folder, which is not versioned.

## Building

Requirements: TeX Live 2026 (LuaLaTeX, biber, latexmk), Inkscape ≥ 1.0 and
Graphviz.

```sh
scripts/build.sh                      # every document
scripts/build.sh thesis/thesis.tex    # one document -> thesis/build/thesis.pdf
```

`build.sh` converts the SVG and DOT figures that changed, runs `latexmk` with
the shared `.latexmkrc`, then fails if references, citations or files are
missing or if biber reports a warning. A document folder may hold a
`latexmkrc` that overrides the shared settings: `papers/json-bounded-repair/`
uses pdflatex and BibTeX, as arXiv does. The Lean proofs build separately with
`cd formal && lake build` (see `formal/README.md`). To rebuild continuously
while editing, after one `build.sh` run:

```sh
cd thesis && latexmk -r ../.latexmkrc -pvc thesis.tex
```

## Adding a paper

Copy `papers/template/` to `papers/<name>/`, rename the two files to
`<name>-fr.tex` and `<name>-en.tex`, and start writing. The paper loads
`\usepackage{notation}` and cites entries of `common/references.bib`; it is
picked up by `build.sh` and by the CI without any configuration.

## Releases

Pushing a tag builds and publishes the PDFs of one document:

- `thesis-v<version>` (or `thesis-2009`) publishes `thesis.pdf`;
- `<name>-v<version>` publishes the French and English PDFs of `papers/<name>/`.

## License

© 2009–2026 Aurélien Moreau.

- [CC BY 4.0](LICENSE): the thesis, the papers, their figures, the notes
  (`notes/`), the style guide (`docs/`) and the bibliography
  (`common/references.bib`), **except** four figures reproduced from other
  works, which remain the property of their authors and are credited in their
  caption ("d'après …"): `coma`, `lsd`, `xsltgen` and `controlflow_yawl`.
- `papers/json-bounded-repair/lmcs.cls` is the LaTeX class of the journal
  *Logical Methods in Computer Science*, by its authors (Jürgen Koslowski,
  Stefan Milius and the LMCS layout editors), copied unchanged from
  <https://lmcs.episciences.org/public/lmcs.cls>.
- [Apache 2.0](LICENSE-APACHE): the Lean formalisation in `formal/`. Its
  attribution notice is `formal/NOTICE`; the license requires derivative works
  to carry it.
- [MIT](LICENSE-MIT): the reusable tooling — `.latexmkrc`, `scripts/`,
  `.github/`, `CLAUDE.md`, `common/notation.sty` and `papers/template/`.
