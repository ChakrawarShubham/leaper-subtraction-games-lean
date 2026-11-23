#!/usr/bin/env bash
# One-time setup (user-level, no sudo). Heavy artifacts go to $WORK (default /mnt/gamedata2/test_math_work).
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
source "$HERE/env.sh"
mkdir -p "$WORK"/{elan,lean}
# Lean toolchain manager
if [ ! -x "$ELAN_HOME/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$WORK/elan-init.sh"
  bash "$WORK/elan-init.sh" -y --no-modify-path --default-toolchain none
fi
# Python venv via uv (python3-venv is not installed system-wide on this host)
if [ ! -x "$WORK/uvbin/uv" ]; then
  curl -LsSf https://astral.sh/uv/install.sh -o "$WORK/uv-install.sh"
  env UV_INSTALL_DIR="$WORK/uvbin" INSTALLER_NO_MODIFY_PATH=1 sh "$WORK/uv-install.sh"
fi
[ -d "$WORK/venv" ] || "$WORK/uvbin/uv" venv --python 3.12 "$WORK/venv"
source "$WORK/venv/bin/activate"
"$WORK/uvbin/uv" pip install -r "$HERE/requirements.txt"
# Lean project (Lean v4.36.0 + Mathlib v4.36.0) with precompiled Mathlib cache
P="$WORK/lean/GameProof"
mkdir -p "$P/GameProof"
cp "$HERE"/lean/src/{lean-toolchain,lakefile.toml,lake-manifest.json} "$P/"
cp "$HERE"/lean/src/Leaper*.lean "$HERE"/lean/src/TwoMove.lean "$HERE"/lean/src/Three*.lean "$HERE"/lean/src/VecTwoMove.lean "$P/GameProof/"
# (ThreeInst_*.lean certificates other than 1_3, 1_4, 1_5 are not part of the default build: see scripts/verify_three_instances.sh)
cp "$HERE"/lean/src/GameProof.lean "$P/GameProof.lean"
ln -sfn "$P" "$HERE/lean/GameProof"
(cd "$P" && lake exe cache get && lake build)
echo "setup complete"
