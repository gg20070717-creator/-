#!/bin/sh
# Run from any directory in a checkout with the pinned Lean toolchain.
set -eu
cd "$(dirname "$0")/.."
case "${1-}" in
  ''|--fresh) ;;
  *) echo "usage: sh scripts/verify.sh [--fresh]" >&2; exit 2 ;;
esac
lake build
audit=$(lake env lean SixLink.lean)
printf '%s\n' "$audit"
for name in SixLink.Poly.three_linked SixLink.coordinate_linkage SixLink.six_polytopes_are_three_linked SixLink.k_six
do
  expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
  if ! printf '%s\n' "$audit" | grep -Fq "$expected"
  then
    echo "Unexpected axiom report for $name" >&2
    exit 1
  fi
done
if [ "${1-}" = "--fresh" ]
then
  lake env leanchecker --fresh SixLink
else
  lake env leanchecker SixLink
fi
echo 'SixLink verification passed.'
