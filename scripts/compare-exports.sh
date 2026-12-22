#!/usr/bin/env bash
# Optional export and con-ron comparison for a trusted project already compiled with Lake.
# Use in the project root. This leaves the source tree untouched.
set -euo pipefail
[[ -f comparator.json && -f lake-manifest.json ]] || { echo 'Run from the project root.' >&2; exit 1; }
toolbin="$(lean --print-prefix)/bin"
for name in leanexport con-ron; do
  [[ -x "$toolbin/$name" ]] || { echo "Missing $name for this platform." >&2; exit 1; }
done
work="$(mktemp -d)"
trap 'rm -f "$work/Challenge.ndjson" "$work/Solution.ndjson"; rmdir "$work"' EXIT
export LEAN_NUM_THREADS=1
for mod in Challenge Solution; do
  echo "Exporting $mod"
  lake env "$toolbin/leanexport" "$mod" -- Quot Quot.mk Quot.lift Quot.ind Review.theorem11 Review.theorem12 Review.theorem21 propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > "$work/$mod.ndjson"
done
"$toolbin/con-ron" --verified --jobs=3 --progress=20s --compare "$work/Challenge.ndjson" "$work/Solution.ndjson"
