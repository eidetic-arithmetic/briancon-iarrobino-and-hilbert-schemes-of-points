#!/usr/bin/env bash
# Run from anywhere in the repository. Use only the shared pinned Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
if command -v leancap-run >/dev/null && [[ -z "${LEANCAP_ACTIVE:-}" ]]; then
    exec leancap-run bash verify-geometry.sh "$@"
fi
shared="${HILBERT_MATHLIB:-../../../tools/lean}"
cmp lean-toolchain "$shared/lean-toolchain"
bash verify.sh
export LEAN_PATH="$PWD/.build:$(cd "$shared" && lake env printenv LEAN_PATH)"
python3 -B module-order.py > .build/geometry-modules
echo "Geometry modules in dependency order"
cat .build/geometry-modules
while read -r -u 3 name; do
    out=".build/$name.olean"
    stamp=".build/$name.verified"
    dirty=0
    if [[ ! -f "$out" || ! -f "$stamp" || "$name.lean" -nt "$out" || "$out" -nt "$stamp" ||
          lean-toolchain -nt "$out" || "$shared/lake-manifest.json" -nt "$out" ||
          verify-geometry.sh -nt "$out" || "$name" = GeometryAudit ]]; then
        dirty=1
    fi
    while read -r dep; do
        if [[ "$dep" = Mathlib.* ]]; then
            upstream="$shared/.lake/packages/mathlib/.lake/build/lib/lean/${dep//.//}.olean"
        else
            upstream=".build/$dep.olean"
        fi
        if [[ ! -f "$upstream" ]]; then
            echo "Missing $upstream. See the cache instructions in README.md." >&2
            exit 1
        fi
        if [[ "$upstream" -nt "$out" ]]; then dirty=1; fi
    done < <(awk '$1=="import" {print $2}' "$name.lean")
    if [[ "$dirty" = 1 ]]; then
        echo "Checking $name"
        rm -f "$stamp"
        lean -DwarningAsError=true -o ".build/$name.new.olean" "$name.lean"
        mv ".build/$name.new.olean" "$out"
        leanchecker "$name"
        touch "$stamp"
    fi
done 3< .build/geometry-modules
