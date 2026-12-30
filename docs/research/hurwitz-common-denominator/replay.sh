#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    printf '%s\n' 'Usage: sh replay.sh TOPIC_MATHLIB_ENV' >&2
    exit 2
fi
source_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
topic_dir=$(CDPATH= cd -- "$source_dir/../../.." && pwd -P)
lean_env=$(CDPATH= cd -- "$1" && pwd -P)
expected=bf4f04f6d8419de96645f7e5e37785d06424cb62648a7340d02682895c3df07a
actual=$(LC_ALL=C shasum -a 256 "$topic_dir/lean/targets/proposition/Target.lean" | awk '{print $1}')
test "$actual" = "$expected"
for lock in lakefile.toml lake-manifest.json lean-toolchain; do
    cmp "$topic_dir/lean/environment/$lock" "$lean_env/$lock"
done
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/hurwitz-denominator.XXXXXXXX")
trap 'for f in "$work_dir"/*; do if [ -f "$f" ]; then unlink "$f"; fi; done; rmdir "$work_dir"' EXIT
cp "$source_dir/HurwitzDenominator.lean" "$source_dir/PrefixReconstruction.lean" "$work_dir/"
cd "$lean_env"
lake env sh -ec '
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    lean --version
    for module in HurwitzDenominator PrefixReconstruction; do
        lean --root="$1" --trust=0 -DwarningAsError=true \
            -o "$1/$module.olean" "$1/$module.lean"
        leanchecker -v "$module"
    done
' sh "$work_dir"
