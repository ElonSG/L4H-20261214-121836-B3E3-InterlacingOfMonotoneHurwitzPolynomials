#!/bin/sh
set -eu
src_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
topic_root=$(CDPATH= cd -- "$src_dir/../../.." && pwd)
target="$topic_root/lean/targets/proposition/Target.lean"
expected=bf4f04f6d8419de96645f7e5e37785d06424cb62648a7340d02682895c3df07a
actual=$(LC_ALL=C shasum -a 256 "$target" | awk '{print $1}')
test "$actual" = "$expected"
(
  cd "$topic_root"
  LC_ALL=C shasum -a 256 -c "$src_dir/predecessors.sha256"
)
env_dir="$topic_root/lean/environment"
if [ -n "${HURWITZ_LEAN_ENV:-}" ]
then
  env_dir=$(CDPATH= cd -- "$HURWITZ_LEAN_ENV" && pwd)
fi
for lock in lakefile.toml lake-manifest.json lean-toolchain
do
  cmp "$topic_root/lean/environment/$lock" "$env_dir/$lock"
done
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/hurwitz-nine-unit-parts.XXXXXX")
trap 'rm -rf -- "$work_dir"' EXIT
cp "$target" "$src_dir/NinePartStep.lean" "$work_dir/"
while read -r digest predecessor
do
  cp "$topic_root/$predecessor" "$work_dir/"
done < "$src_dir/predecessors.sha256"
cd "$env_dir"
export LEAN_PATH="$work_dir"
lake env lean --version
for module in Target OrderedRealRoots MobiusTransfer PlanarPhaseOrder SectorCriterion NinePartStep
do
  lake env lean -DwarningAsError=true --root="$work_dir" \
    -o "$work_dir/$module.olean" "$work_dir/$module.lean"
done
lake env leanchecker PlanarPhaseOrder
lake env leanchecker SectorCriterion
lake env leanchecker NinePartStep
rustc --version
cd "$work_dir"
rustc --edition=2021 -C overflow-checks=yes -D warnings -O "$src_dir/GenerateTerms.rs" -o generate
./generate > terms.rs
cp "$src_dir/ReduceX.rs" "$src_dir/ReduceH.rs" "$src_dir/NinePartDiscrete.rs" .
rustc --edition=2021 -C overflow-checks=yes -D warnings -O ReduceX.rs -o reduce-x
rustc --edition=2021 -C overflow-checks=yes -D warnings -O ReduceH.rs -o reduce-h
./reduce-x > reduced-x.rs
./reduce-h > reduced-h.rs
cat reduced-x.rs reduced-h.rs > terms.rs
rustc --edition=2021 -C overflow-checks=yes -D warnings -O NinePartDiscrete.rs -o certify
./certify 34 sample
printf '%s\n' finite tail | xargs -n 1 -P 2 ./certify 34
