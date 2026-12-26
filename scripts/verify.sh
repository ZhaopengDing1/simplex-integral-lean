#!/usr/bin/env bash
# Usage: bash scripts/verify.sh [--clean]
# LEAN_PACKAGE_MAP is optional for builders with a prepared dependency cache.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || (${1:-} != "" && ${1:-} != "--clean") ]]; then
  echo 'Usage: bash scripts/verify.sh [--clean]' >&2
  exit 2
fi

lean --version
lake --version
if [[ "${1:-}" == "--clean" ]]; then
  if [[ -L .lake ]]; then
    echo "Refusing to clean a symlinked .lake directory." >&2
    exit 1
  fi
  rm -rf -- .lake/build
  echo "Clean build: no local project artifacts retained."
fi

builder=(lake)
if [[ -n "${LEAN_PACKAGE_MAP:-}" ]]; then
  echo "Using a local Lake package map with prepared dependencies."
  builder+=("--packages=$LEAN_PACKAGE_MAP")
else
  # Restrict the Mathlib download to our imports and their dependencies.
  modules=()
  while IFS= read -r module; do
    modules+=("$module")
  done < <(awk '/^import Mathlib\./ {print $2}' ./*.lean | LC_ALL=C sort -u)
  [[ ${#modules[@]} -gt 0 ]] || { echo "No Mathlib imports found." >&2; exit 1; }
  lake exe cache get "${modules[@]}"
fi

echo "=== lake --no-ansi --wfail build Theorem2 ==="
"${builder[@]}" --no-ansi --wfail build Theorem2
for input in Examples.lean Verify.lean; do
  echo "=== lake env lean -DwarningAsError=true $input ==="
  "${builder[@]}" env lean -DwarningAsError=true "$input"
  echo "PASS $input"
done
echo "Build, examples, and axiom audit passed."
