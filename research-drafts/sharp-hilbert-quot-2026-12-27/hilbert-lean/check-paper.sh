#!/usr/bin/env bash
# Compare the release with an independent build. All intermediates stay in .build.
set -euo pipefail
cd "$(dirname "$0")/.."
export TZ=UTC SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1
work="$PWD/hilbert-lean/.build/paper"
mkdir -p "$work"
latexmk -pdf -g -halt-on-error -interaction=nonstopmode -outdir="$work" Hilbert-Quot.tex >"$work/build.log" 2>&1 ||
  { tail -n 40 "$work/build.log"; exit 1; }
if grep -En 'Warning:|Overfull|Underfull|undefined references' "$work/Hilbert-Quot.log"; then exit 1; fi
pdfinfo "$work/Hilbert-Quot.pdf" >"$work/pdfinfo"
grep -E '^Author: +Jason Gray and Nick Etz$' "$work/pdfinfo"
grep -E '^Title: +The asymptotic dimension of Hilbert and Quot schemes of points$' "$work/pdfinfo"
grep -E '^Pages:' "$work/pdfinfo"
pdftotext -layout "$work/Hilbert-Quot.pdf" "$work/replay.txt"
grep -F '28 December 2026' "$work/replay.txt"
if grep -F '??' "$work/replay.txt"; then exit 1; fi
if [[ ${1-} == --install ]]; then
    cp "$work/Hilbert-Quot.pdf" Hilbert-Quot.pdf
elif [[ $# -ne 0 ]]; then
    echo "usage: $0 [--install]" >&2
    exit 2
fi
if ! cmp -s "$work/Hilbert-Quot.pdf" Hilbert-Quot.pdf; then
    echo 'PDF bytes differ. Checking extracted text for a different TeX distribution.' >&2
    pdftotext -layout Hilbert-Quot.pdf "$work/tracked.txt"
    diff -u "$work/tracked.txt" "$work/replay.txt"
else
    echo 'Byte-identical PDF.'
fi
sha256sum Hilbert-Quot.{tex,pdf}
