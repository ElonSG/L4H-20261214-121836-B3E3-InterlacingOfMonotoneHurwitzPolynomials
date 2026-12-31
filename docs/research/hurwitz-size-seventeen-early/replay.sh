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
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/hurwitz-size-seventeen.XXXXXX")
trap 'rm -rf -- "$work_dir"' EXIT
cp "$target" "$work_dir/Target.lean"
while read -r digest predecessor
do
  cp "$topic_root/$predecessor" "$work_dir/"
done < "$src_dir/predecessors.sha256"
cp "$src_dir/OddEvenGamma.lean" "$work_dir/"
cp "$src_dir/GammaRows.lean" "$work_dir/"
cp "$src_dir/UnitMerge.lean" "$work_dir/"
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
    AllGenusInterlacing SizeFiveSeries SizeFourInterlacing SeriesPositiveTail \
    SizeFiveInterlacing SizeSixInterlacing SizeSevenInterlacing \
    SizeEightInterlacing SizeNineInterlacing SizeTenInterlacing OrderedRealRoots \
    SizeElevenInterlacing SturmRootTransport SizeTwelveInterlacing \
    SizeThirteenInterlacing ReciprocalRootInterlacing SizeFourteenInterlacing \
    GammaReciprocalTransform OddEvenReciprocal SizeFifteenInterlacing OddEvenGamma GammaRows \
    UnitMerge
  do
    lake env lean --trust=0 -DwarningAsError=true --root="$work_dir" \
      -o "$work_dir/$module.olean" "$work_dir/$module.lean"
  done
  lake env leanchecker OddEvenGamma GammaRows UnitMerge
)
rustup run 1.95.0 rustc --version
if [ "${1:-}" = all-genus ]
then
  shift
  test "$#" -eq 0
  CARGO_TARGET_DIR="$work_dir/cargo-target" RUSTFLAGS=-Dwarnings \
    rustup run 1.95.0 cargo run --release --locked --manifest-path "$src_dir/tail/Cargo.toml"
  exit
fi
CARGO_TARGET_DIR="$work_dir/cargo-target" RUSTFLAGS=-Dwarnings \
  rustup run 1.95.0 cargo run --release --locked \
  --manifest-path "$src_dir/../hurwitz-size-sixteen/Cargo.toml" -- early-size-seventeen "$@"
