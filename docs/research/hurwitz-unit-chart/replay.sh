#!/bin/sh
set -eu
src_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
topic_root=$(CDPATH= cd -- "$src_dir/../../.." && pwd)
target="$topic_root/lean/targets/proposition/Target.lean"
expected=bf4f04f6d8419de96645f7e5e37785d06424cb62648a7340d02682895c3df07a
actual=$(LC_ALL=C shasum -a 256 "$target" | awk '{print $1}')
test "$actual" = "$expected"
env_dir="$topic_root/lean/environment"
if [ -n "${HURWITZ_LEAN_ENV:-}" ]
then
  env_dir=$(CDPATH= cd -- "$HURWITZ_LEAN_ENV" && pwd)
fi
for lock in lakefile.toml lake-manifest.json lean-toolchain
do
  cmp "$topic_root/lean/environment/$lock" "$env_dir/$lock"
done
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/hurwitz-unit-chart.XXXXXX")
trap 'rm -rf -- "$work_dir"' EXIT
cp "$target" "$src_dir/UnitChart.lean" "$work_dir/"
cd "$env_dir"
export LEAN_PATH="$work_dir"
lake env lean --version
for module in Target UnitChart
do
  lake env lean -DwarningAsError=true --root="$work_dir" \
    -o "$work_dir/$module.olean" "$work_dir/$module.lean"
done
lake env leanchecker UnitChart
rustc --version
rustc --edition=2021 -C overflow-checks=yes -D warnings -O \
  "$src_dir/ChartReplay.rs" -o "$work_dir/chart-replay"
"$work_dir/chart-replay"
