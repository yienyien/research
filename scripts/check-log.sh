#!/usr/bin/env bash
# Fail if a LaTeX build left undefined references/citations, missing files,
# or biber warnings/errors.
# Usage: scripts/check-log.sh <build/NAME>   (reads NAME.log and NAME.blg)
set -euo pipefail

base="${1:?usage: check-log.sh <build/NAME>}"
log="$base.log"
blg="$base.blg"

if [[ ! -f "$log" ]]; then
  echo "check-log: $log not found" >&2
  exit 2
fi

status=0
if grep -nE "(Reference|Citation) .* undefined|There were undefined (references|citations)|File .* not found|multiply defined" "$log"; then
  echo "check-log: unresolved references, citations or files in $log" >&2
  status=1
fi
if [[ -f "$blg" ]] && grep -nE " (WARN|ERROR) - " "$blg"; then
  echo "check-log: biber reported problems in $blg" >&2
  status=1
fi
exit "$status"
