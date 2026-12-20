#!/usr/bin/env bash
# Build documents: convert stale SVG/DOT figures to PDF, run latexmk, check the log.
# Usage: scripts/build.sh [DOC.tex ...]   (no argument: every document)
#        scripts/build.sh --list           (print the documents, one per line)
# A document is a .tex file in thesis/ or papers/<name>/ containing \documentclass.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"

discover() {
  local f
  for f in thesis/*.tex papers/*/*.tex; do
    [[ -f "$f" ]] && grep -qE '^[[:space:]]*\\documentclass' "$f" && echo "$f"
  done
  return 0
}

# Convert figures/X.svg and figures/X.dot into build/figures/X.pdf when missing or stale.
convert_figures() {
  local dir="$1" src name out tmp log
  mkdir -p "$dir/build/figures"
  for src in "$dir"/figures/*.svg "$dir"/figures/*.dot; do
    [[ -f "$src" ]] || continue
    name="$(basename "${src%.*}")"
    out="$dir/build/figures/$name.pdf"
    [[ -f "$out" && "$out" -nt "$src" ]] && continue
    tmp="$out.tmp.pdf"
    echo "convert: $src"
    if [[ "$src" == *.svg ]]; then
      # Inkscape silently replaces invalid bytes with U+FFFD: require UTF-8 sources.
      iconv -f UTF-8 -t UTF-8 "$src" >/dev/null 2>&1 || { echo "build: $src is not valid UTF-8" >&2; return 1; }
      log="$(inkscape "$src" --export-area-drawing --export-type=pdf --export-filename="$tmp" 2>&1)" || { rm -f "$tmp"; echo "$log" >&2; echo "build: failed to convert $src" >&2; return 1; }
    else
      log="$(dot -Tpdf "$src" -o "$tmp" 2>&1)" || { rm -f "$tmp"; echo "$log" >&2; echo "build: failed to convert $src" >&2; return 1; }
    fi
    mv "$tmp" "$out" || return 1
  done
}

build() {
  local doc="$1" dir name
  dir="$(dirname "$doc")"
  name="$(basename "$doc" .tex)"
  echo "==> $doc"
  # set -e does not apply inside a function called with ||, so check each step.
  convert_figures "$dir" || return 1
  # LaTeX cannot create directories: mirror the source tree in build/ for \include.
  (cd "$dir" && find . -path ./build -prune -o -type d -print | sed 's#^\.#build#' | xargs mkdir -p) || return 1
  # A document folder may hold a latexmkrc that overrides the shared one
  # (for instance pdflatex for a paper that arXiv must compile).
  local rc=(-r "$root/.latexmkrc")
  [[ -f "$dir/latexmkrc" ]] && rc+=(-r "$dir/latexmkrc")
  latexmk "${rc[@]}" -cd "$doc" || return 1
  "$root/scripts/check-log.sh" "$dir/build/$name" || return 1
}

if [[ "${1:-}" == "--list" ]]; then
  discover
  exit 0
fi

if [[ $# -gt 0 ]]; then
  docs=("$@")
else
  docs=()
  while IFS= read -r doc; do docs+=("$doc"); done < <(discover)
fi
[[ ${#docs[@]} -gt 0 ]] || { echo "build: no document found" >&2; exit 1; }

for doc in "${docs[@]}"; do
  build "$doc" || { echo "build: FAILED $doc" >&2; exit 1; }
done
