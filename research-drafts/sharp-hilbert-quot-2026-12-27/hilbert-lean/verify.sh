#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
export LEAN_PATH="$PWD/.build${LEAN_PATH:+:$LEAN_PATH}"
lean --version | grep -F 'version 4.36.0,'
check() {
  local name="$1" out=".build/$1.olean" stamp=".build/$1.verified" dep
  shift
  local dirty=0
  if [[ ! -f "$out" || ! -f "$stamp" || "$name.lean" -nt "$out" || "$out" -nt "$stamp" || lean-toolchain -nt "$out" || verify.sh -nt "$out" ]]; then dirty=1; fi
  for dep in "$@"; do
    if [[ ".build/$dep.olean" -nt "$out" ]]; then dirty=1; fi
  done
  if [[ $dirty = 1 || "$name" = Audit ]]; then
    echo "Checking $name"
    rm -f "$stamp"
    lean -DwarningAsError=true -o ".build/$name.new.olean" "$name.lean"
    mv ".build/$name.new.olean" "$out"
    leanchecker "$name"
    touch "$stamp"
  fi
}
for f in Band Sandwich Flags Assignment Frames Support Lower; do check "$f"; done
check Aggregate Frames Support
check Limits Aggregate
check Squeeze Limits Lower
check Line
check Dimension
check Chart Dimension Line
check Jets Chart Lower
check Standard Jets
check Relations Standard
check GeometricLower Relations
check Monomial GeometricLower
check Transfer Monomial
check Audit Band Sandwich Flags Assignment Squeeze Transfer

