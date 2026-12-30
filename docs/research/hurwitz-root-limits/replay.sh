#!/bin/sh
set -eu

src_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
if [ -z "${HURWITZ_TOPIC_ROOT:-}" ]
then
  printf '%s\n' 'Set HURWITZ_TOPIC_ROOT to the frozen topic checkout.' >&2
  exit 2
fi
topic_root=$(CDPATH= cd -- "$HURWITZ_TOPIC_ROOT" && pwd)
expected=bf4f04f6d8419de96645f7e5e37785d06424cb62648a7340d02682895c3df07a
actual=$(LC_ALL=C shasum -a 256 "$topic_root/lean/targets/proposition/Target.lean" | awk '{print $1}')
test "$actual" = "$expected"
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/hurwitz-root-limits.XXXXXX")
trap 'rm -rf "$work_dir"' EXIT HUP INT TERM
lean_env="$topic_root/lean/environment"
if [ -n "${HURWITZ_LEAN_ENV:-}" ]
then
  lean_env=$(CDPATH= cd -- "$HURWITZ_LEAN_ENV" && pwd)
fi
for lock in lakefile.toml lake-manifest.json lean-toolchain
do
  cmp "$topic_root/lean/environment/$lock" "$lean_env/$lock"
done
cp "$src_dir/LimitAlgebra.lean" "$src_dir/SizeSixLimits.lean" "$work_dir/"
cd "$lean_env"
export LEAN_PATH="$work_dir"
lake env lean --version
for module in LimitAlgebra SizeSixLimits
do
  lake env lean -DwarningAsError=true --root="$work_dir" \
    -o "$work_dir/$module.olean" "$work_dir/$module.lean"
  lake env leanchecker "$module"
done
