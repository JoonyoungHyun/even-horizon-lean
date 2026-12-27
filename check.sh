#!/usr/bin/env bash
# Run under "lake env bash check.sh" once dependencies are present.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/EvenProof"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for file in Barrier Window Bellman Polys Gains Killed Gradient Differences Small Grid Survival Threshold High Result Walk Convergence; do
  echo "Checking $file"
  lean -o "$out/EvenProof/$file.olean" "EvenProof/$file.lean"
done
lean EvenProof.lean
