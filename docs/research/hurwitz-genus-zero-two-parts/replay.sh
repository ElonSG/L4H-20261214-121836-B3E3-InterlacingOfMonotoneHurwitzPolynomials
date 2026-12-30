#!/bin/sh
set -eu
src_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
topic_root=$(CDPATH= cd -- "$src_dir/../../.." && pwd)
expected=bf4f04f6d8419de96645f7e5e37785d06424cb62648a7340d02682895c3df07a
actual=$(LC_ALL=C shasum -a 256 "$topic_root/lean/targets/proposition/Target.lean" | awk '{print $1}')
test "$actual" = "$expected"
lean_env="$topic_root/lean/environment"
if [ -n "${HURWITZ_LEAN_ENV:-}" ]
then
  lean_env=$(CDPATH= cd -- "$HURWITZ_LEAN_ENV" && pwd)
fi
for lock in lakefile.toml lake-manifest.json lean-toolchain
do
  cmp "$topic_root/lean/environment/$lock" "$lean_env/$lock"
done
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/hurwitz-genus-zero-two-parts.XXXXXX")
trap 'rm -rf -- "$work_dir"' EXIT
cp "$src_dir/MobiusTransfer.lean" "$work_dir/"
cp "$topic_root/lean/targets/proposition/Target.lean" "$work_dir/"
cd "$lean_env"
export LEAN_PATH="$work_dir"
lake env lean --version
lake env lean -DwarningAsError=true --root="$work_dir" \
  -o "$work_dir/Target.olean" "$work_dir/Target.lean"
lake env lean -DwarningAsError=true --root="$work_dir" \
  -o "$work_dir/MobiusTransfer.olean" "$work_dir/MobiusTransfer.lean"
lake env leanchecker MobiusTransfer
