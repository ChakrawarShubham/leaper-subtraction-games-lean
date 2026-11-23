#!/usr/bin/env bash
# Re-check the certified instances of the three-move game: linear regimes (ThreeInst_a_b) and quadratic regimes (ThreeQInst_a_b).
# usage: verify_three_instances.sh [a b]...   (default: every lean/src/ThreeInst_*.lean and ThreeQInst_*.lean; large ones need ~10 min and ~80 GB RAM each)
set -uo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"; source "$HERE/env.sh"
P="$HERE/lean/GameProof"; cp "$HERE"/lean/src/Three{Defs,Reduce,Cert,ReduceD}.lean "$P/GameProof/"
(cd "$P" && lake build GameProof.ThreeReduceD 2>&1 | tail -1)
files=("$HERE"/lean/src/ThreeInst_*.lean "$HERE"/lean/src/ThreeQInst_*.lean)
if [ $# -ge 2 ]; then files=(); while [ $# -ge 2 ]; do f="$HERE/lean/src/ThreeInst_$1_$2.lean"; [ -f "$f" ] || f="$HERE/lean/src/ThreeQInst_$1_$2.lean"; files+=("$f"); shift 2; done; fi
ok=0; bad=0
for f in "${files[@]}"; do n=$(basename "$f" .lean); cp "$f" "$P/GameProof/"
  if (cd "$P" && lake env lean "GameProof/$n.lean" 2>&1 | grep -q error); then echo "FAIL $n"; bad=$((bad+1)); else echo "ok   $n"; ok=$((ok+1)); fi
done
echo "verified $ok, failed $bad"
