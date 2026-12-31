#!/bin/sh
set -eu
src_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
topic_root=$(CDPATH= cd -- "$src_dir/../../.." && pwd)
target="$topic_root/lean/targets/proposition/Target.lean"
test "$(LC_ALL=C shasum -a 256 "$target" | awk '{print $1}')" = bf4f04f6d8419de96645f7e5e37785d06424cb62648a7340d02682895c3df07a
env_dir="$topic_root/lean/environment"
if [ -n "${HURWITZ_LEAN_ENV:-}" ]
then
  env_dir=$(CDPATH= cd -- "$HURWITZ_LEAN_ENV" && pwd)
fi
for lock in lakefile.toml lake-manifest.json lean-toolchain
do
  cmp "$topic_root/lean/environment/$lock" "$env_dir/$lock"
done
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/hurwitz-deletion-convex.XXXXXX")
trap 'rm -rf -- "$work_dir"' EXIT
(cd "$topic_root" && LC_ALL=C shasum -a 256 -c "$src_dir/predecessors.sha256")
while read -r digest predecessor
do
  cp "$topic_root/$predecessor" "$work_dir/"
done < "$src_dir/predecessors.sha256"
cp "$src_dir/JacobiDiagonal.lean" "$src_dir/SharedBrackets.lean" "$src_dir/SeparatedSizes.lean" "$work_dir/"
cd "$env_dir"
export LEAN_PATH="$work_dir"
lake env lean --version
for module in SlotDerivative OrderedRealRoots JacobiDiagonal SharedBrackets SeparatedSizes
do
  lake env lean -DwarningAsError=true --root="$work_dir" \
    -o "$work_dir/$module.olean" "$work_dir/$module.lean"
done
lake env leanchecker JacobiDiagonal
lake env leanchecker SharedBrackets
lake env leanchecker SeparatedSizes
rustc -Dwarnings -C overflow-checks=yes --edition=2021 "$src_dir/BridgeControl.rs" -o "$work_dir/bridge-control"
"$work_dir/bridge-control"
