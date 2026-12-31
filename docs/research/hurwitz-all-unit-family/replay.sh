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
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/hurwitz-all-unit.XXXXXX")
trap 'rm -rf -- "$work_dir"' EXIT
(cd "$topic_root" && LC_ALL=C shasum -a 256 -c "$src_dir/predecessors.sha256")
cp "$target" "$src_dir/AllUnitChart.lean" "$src_dir/AllUnitChain.lean" \
  "$src_dir/SmallExcess.lean" "$src_dir/MixedBackground.lean" "$src_dir/SecondOrder.lean" \
  "$src_dir/ThirdOrder.lean" "$src_dir/BackgroundDeterminant.lean" \
  "$src_dir/AlternatingIntervals.lean" "$src_dir/FourthOrder.lean" "$work_dir/"
while read -r digest predecessor
do
  cp "$topic_root/$predecessor" "$work_dir/"
done < "$src_dir/predecessors.sha256"
cd "$env_dir"
export LEAN_PATH="$work_dir"
lake env lean --version
for module in Target OrderedRealRoots MobiusTransfer ThreePartLegendre AllUnitChart \
  AllUnitChain SmallExcess MixedBackground SecondOrder ThirdOrder BackgroundDeterminant \
  AlternatingIntervals FourthOrder
do
  lake env lean -DwarningAsError=true --root="$work_dir" \
    -o "$work_dir/$module.olean" "$work_dir/$module.lean"
done
lake env leanchecker AllUnitChart
lake env leanchecker AllUnitChain
lake env leanchecker SmallExcess
lake env leanchecker MixedBackground
lake env leanchecker SecondOrder
lake env leanchecker ThirdOrder
lake env leanchecker BackgroundDeterminant
lake env leanchecker AlternatingIntervals
lake env leanchecker FourthOrder
rustup run 1.95.0 rustc -Dwarnings -C overflow-checks=yes --edition=2021 "$src_dir/DeletionControl.rs" -o "$work_dir/deletion-control"
"$work_dir/deletion-control"
CARGO_TARGET_DIR="$work_dir/cargo" RUSTFLAGS=-Dwarnings \
  rustup run 1.95.0 cargo run --release --locked --manifest-path "$src_dir/Cargo.toml" -- "$@"
