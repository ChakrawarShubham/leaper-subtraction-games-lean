#!/usr/bin/env bash
# Formal verification: build the library, check the standalone Proof.lean, audit tokens and axioms.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
source "$HERE/env.sh"
echo "== toolchain"; (cd "$HERE/lean/GameProof" && lean --version && grep -A2 'name = "mathlib"' lakefile.toml | grep rev)
echo "== forbidden-token audit (sorry/admit/axiom/unsafe/native_decide/implemented_by/extern)"
if grep -nE '\bsorry\b|\badmit\b|^\s*axiom\b|\bunsafe\b|native_decide|implemented_by|@\[extern' \
     "$HERE/Proof.lean" "$HERE"/lean/src/*.lean; then echo "FOUND forbidden token"; exit 1; else echo "none found"; fi
echo "== lake build"; (cd "$HERE/lean/GameProof" && lake build 2>&1 | tail -1)
echo "== checking standalone Proof.lean (errors would be printed below)"
(cd "$HERE/lean/GameProof" && lake env lean "$HERE/Proof.lean" 2>&1 | grep -E "error|depends on axioms" )
echo "== three-move game (multi-file, lean/src/Three*.lean): statements and axioms"
(cd "$HERE/lean/GameProof" && lake env lean "$HERE/demo/ThreeAxioms.lean" 2>&1 | grep -E "error|depends on axioms" )
echo "== two-move game in any dimension (lean/src/VecTwoMove.lean)"
(cd "$HERE/lean/GameProof" && lake env lean "$HERE/demo/VecAxioms.lean" 2>&1 | grep -E "error|depends on axioms|^\[" )
echo "== three-move game, linear regimes: reduction theorem and certified instances (1,3), (1,4), (1,5)"
(cd "$HERE/lean/GameProof" && lake env lean "$HERE/demo/ThreeCertAxioms.lean" 2>&1 | grep -E "error|depends on axioms" )
echo "== every main theorem in one file (demo/AllTheorems.lean)"
(cd "$HERE/lean/GameProof" && lake env lean "$HERE/demo/AllTheorems.lean" 2>&1 | grep -E "error|depends on axioms" )
echo "== OK"
