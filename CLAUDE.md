# Working on this repository

Read `README.md` first: layout, build, releases and licences are described there
and are not repeated here.

## Commits and publication
- Commit only as `Aurelien Moreau <2679100+yienyien@users.noreply.github.com>`.
  No other address may enter the history: merge into `main` by fast-forward from
  a local clone, never with GitHub's merge button.
- Never commit private working notes, machine paths or personal data.
- Pull requests are opened as drafts; commit messages, tags and pull requests
  are written in English.
- The repository stays private until the author decides otherwise.

## Papers (`papers/<name>/`)
- Each paper exists in French (`<name>-fr.tex`) and English (`<name>-en.tex`);
  the two files must say the same thing, so edit them together.
- `json-bounded-repair` targets Logical Methods in Computer Science: keep
  `lmcs.cls` (replace it by the latest version before submitting), BibTeX with
  `alphaurl`, the LMCS theorem environments, an abstract without mathematics and
  no overfull hbox. It compiles with pdflatex through its `latexmkrc`, as on arXiv.
- Release a paper with an annotated tag `<name>-v<version>`; CI publishes the
  French and English PDFs.

## Lean proofs (`formal/`)
- `cd formal && lake build` must pass with no `sorry`; check
  `#print axioms Finitude.finitude` after any change.
- Comments are in English, every file starts with the Apache 2.0 header, and
  comments cite only files of the repository.

## Notes (`notes/`)
- Written in French. Say what is proved, what is only tested and what is
  conjectured, and give the reading level of every reference.
