# research

LaTeX sources of my PhD thesis and of the papers that build on it.

- **Thesis** (in French): *Mise en œuvre automatique de processus métier dans le
  domaine des architectures orientées services* — Université Paris VI (Pierre et
  Marie Curie), defended on 9 April 2009. The toolchain and layout were
  modernised in 2026; the 2009 content is kept.
- **Papers**: follow-up work, starting with the formal framework on tree and
  hedge transducers (thesis chapter 5). Each paper is written in French, then
  translated into English; both versions live side by side.

PDFs are attached to the [releases](https://github.com/yienyien/research/releases)
(`thesis-2009` is the thesis as defended).

## Layout

```
common/        shared by every document
  notation.sty   math notation of the formal framework (no layout, no words)
  references.bib single bibliography
thesis/        the thesis: thesis.tex, chapters/, appendices/, figures/
papers/<name>/ one folder per paper: <name>-fr.tex, <name>-en.tex, figures/
scripts/       build.sh (build documents), check-log.sh (fail on warnings)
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
missing or if biber reports a warning. To rebuild continuously while editing,
after one `build.sh` run:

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

- The thesis, the papers and their figures are licensed under
  [CC BY 4.0](LICENSE), **except** four figures reproduced from other works,
  which remain the property of their authors and are credited in their caption
  ("d'après …"): `coma`, `lsd`, `xsltgen` and `controlflow_yawl`.
- The build tooling (`.latexmkrc`, `scripts/`, `.github/`) is licensed under
  the [MIT license](LICENSE-MIT).
