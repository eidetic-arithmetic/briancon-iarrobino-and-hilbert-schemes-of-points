#!/usr/bin/env bash
# Standalone release wrapper; original verify-geometry.sh is preserved byte-for-byte.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
shared="$(cd "${HILBERT_MATHLIB:-../../../Lean}" && pwd -P)"
cmp lean-toolchain "$shared/lean-toolchain"
python3 - "$shared/lake-manifest.json" <<'PY'
import json, sys
manifest = json.load(open(sys.argv[1]))
pin = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
assert pin == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", pin
PY
if [[ ${1:-} == --cache ]]; then
    [[ $# -eq 1 ]]
    (cd "$shared" && lake exe cache get Mathlib.RingTheory.Nullstellensatz Mathlib.RingTheory.KrullDimension.NonZeroDivisors Mathlib.RingTheory.KrullDimension.Polynomial Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.LinearAlgebra.Dimension.Constructions)
elif [[ $# -ne 0 ]]; then
    echo "Usage: bash replay-public-geometry.sh [--cache]" >&2
    exit 2
fi
command -v leanchecker >/dev/null || { echo "Matching leanchecker for Lean 4.36.0 is required." >&2; exit 1; }
cd "$here"
HILBERT_MATHLIB="$shared" bash verify-geometry.sh
