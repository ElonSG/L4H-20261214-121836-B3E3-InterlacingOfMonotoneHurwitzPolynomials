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
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/hurwitz-ten-parts-units.XXXXXX")
trap 'rm -rf -- "$work_dir"' EXIT
cp "$target" "$src_dir/NormalizedStep.lean" "$work_dir/"
while read -r digest predecessor
do
  cp "$topic_root/$predecessor" "$work_dir/"
done < "$src_dir/predecessors.sha256"
cd "$env_dir"
export LEAN_PATH="$work_dir"
lake env lean --version
for module in Target OrderedRealRoots MobiusTransfer PlanarPhaseOrder SectorCriterion NormalizedStep
do
  lake env lean -DwarningAsError=true --root="$work_dir" \
    -o "$work_dir/$module.olean" "$work_dir/$module.lean"
done
lake env leanchecker PlanarPhaseOrder
lake env leanchecker SectorCriterion
lake env leanchecker NormalizedStep
rustc --version
cd "$work_dir"
rustc --edition=2021 -C overflow-checks=yes -D warnings -O "$src_dir/GenerateTerms.rs" -o generate
./generate > terms.rs
cp "$src_dir/ReduceX.rs" "$src_dir/ReduceH.rs" "$src_dir/TenPartDiscrete.rs" .
rustc --edition=2021 -C overflow-checks=yes -D warnings -O ReduceX.rs -o reduce-x
rustc --edition=2021 -C overflow-checks=yes -D warnings -O ReduceH.rs -o reduce-h
./reduce-x > reduced-x.rs
./reduce-h > reduced-h.rs
cat reduced-x.rs reduced-h.rs > reduced.rs
rustc --edition=2021 -C overflow-checks=yes -D warnings -O TenPartDiscrete.rs -o certify
./certify 24 sample
./certify 24 finite
