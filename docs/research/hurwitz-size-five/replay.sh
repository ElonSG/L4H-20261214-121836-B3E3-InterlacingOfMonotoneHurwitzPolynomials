#!/bin/sh
set -eu
src_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
if [ -z "${HURWITZ_TOPIC_ROOT:-}" ] || [ -z "${HURWITZ_SIZE_FOUR_FILES:-}" ] || [ -z "${HURWITZ_SIZE_THREE_FILES:-}" ]
then
  printf '%s\n' 'Set the topic and both prior certificate directories.' >&2
  exit 2
fi
topic_root=$(CDPATH= cd -- "$HURWITZ_TOPIC_ROOT" && pwd)
size_three=$(CDPATH= cd -- "$HURWITZ_SIZE_THREE_FILES" && pwd)
size_four=$(CDPATH= cd -- "$HURWITZ_SIZE_FOUR_FILES" && pwd)
target="$topic_root/lean/targets/proposition/Target.lean"
expected=bf4f04f6d8419de96645f7e5e37785d06424cb62648a7340d02682895c3df07a
actual=$(LC_ALL=C shasum -a 256 "$target" | awk '{print $1}')
test "$actual" = "$expected"
(
  cd "$size_three"
  LC_ALL=C shasum -a 256 -c "$src_dir/size-three.sha256"
)
(
  cd "$size_four"
  LC_ALL=C shasum -a 256 -c "$src_dir/size-four.sha256"
)
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/hurwitz-size-five.XXXXXX")
trap 'for f in "$work_dir"/*; do [ ! -f "$f" ] || unlink "$f"; done; rmdir "$work_dir"' EXIT
cp "$target" "$work_dir/Target.lean"
for module in AllGenusSeries FixedSizeElimination QuadraticExpansion AllGenusInterlacing
do
  cp "$size_three/$module.lean" "$work_dir/$module.lean"
done
for module in SizeFiveSeries SizeFourInterlacing
do
  cp "$size_four/$module.lean" "$work_dir/$module.lean"
done
for module in SeriesPositiveTail SizeFiveInterlacing
do
  cp "$src_dir/$module.lean" "$work_dir/$module.lean"
done
lean_env="$topic_root/lean/environment"
if [ -n "${HURWITZ_LEAN_ENV:-}" ]
then
  lean_env=$(CDPATH= cd -- "$HURWITZ_LEAN_ENV" && pwd)
fi
for lock in lakefile.toml lake-manifest.json lean-toolchain
do
  cmp "$topic_root/lean/environment/$lock" "$lean_env/$lock"
done
(
  cd "$lean_env"
  export LEAN_PATH="$work_dir"
  lake env lean --version
  for module in Target AllGenusSeries FixedSizeElimination QuadraticExpansion \
    AllGenusInterlacing SizeFiveSeries SizeFourInterlacing SeriesPositiveTail SizeFiveInterlacing
  do
    lake env lean -DwarningAsError=true --root="$work_dir" \
      -o "$work_dir/$module.olean" "$work_dir/$module.lean"
  done
  for module in SeriesPositiveTail SizeFiveInterlacing
  do
    lake env leanchecker "$module"
  done
)
rustc --edition 2021 -D warnings -C overflow-checks=yes -C opt-level=2 "$src_dir/CertifySizeFive.rs" \
  -o "$work_dir/CertifySizeFive"
"$work_dir/CertifySizeFive"
rustc --edition 2021 -D warnings -C overflow-checks=yes -C opt-level=2 "$src_dir/replay_size_six.rs" \
  -o "$work_dir/replay_size_six"
"$work_dir/replay_size_six"
