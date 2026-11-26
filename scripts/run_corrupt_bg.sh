#!/usr/bin/env bash
# Sanity test, detached: change one leaf of one tree in memory and rerun the mex check; at least one case must say "sat".
#   start:  setsid nohup bash scripts/run_corrupt_bg.sh a3_near2 walls 7 > /dev/null 2>&1 &
set -u
HERE="$(cd "$(dirname "$0")/.." && pwd)"; cd "$HERE"; source env.sh
FAM="$1"; W="$2"; LEAF="$3"; PART=$([ "$W" = walls ] && echo mex_walls || echo mex_rest); D="logs/fam_${FAM}_corrupt"; mkdir -p "$D"
seq 0 31 | FAM_CORRUPT="$W,$LEAF" xargs -P 32 -I{} bash -c "python scripts/fam_uniform.py $FAM $PART {}/32 > $D/${W}_{}.log 2>&1"
S=$(cat "$D"/${W}_*.log | grep -c ': sat'); U=$(cat "$D"/${W}_*.log | grep -c ': unsat')
echo "$FAM, leaf $LEAF of the $W tree changed: $S cases sat (wrong table caught), $U unsat. $([ "$S" -ge 1 ] && echo CAUGHT || echo NOT-CAUGHT)" > "$D/${W}_summary.log"
git add "$D" && git commit -q -m "Sanity test $FAM $W: $S sat

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>" && git push -q origin main
