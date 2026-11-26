#!/usr/bin/env bash
# Run the long Z3 check "mex rule on band and above" for one family as 32 independent cases, fully detached:
# it keeps running after the Claude session or the terminal closes, writes a summary, and pushes the logs to GitHub.
#   start:   setsid nohup bash scripts/run_family_bg.sh a2_near > /dev/null 2>&1 &
#   status:  bash scripts/status.sh
set -u
HERE="$(cd "$(dirname "$0")/.." && pwd)"; cd "$HERE"; source env.sh
FAM="$1"; PART="${2:-mex_rest}"   # second argument: mex_rest (band and above, default) or mex_walls
if [ "$PART" = mex_rest ]; then TAG=mex; WHERE="on the band and above"; else TAG=walls; WHERE="on the walls"; fi
OUT="logs/fam_${FAM}_${TAG}_split.log"; D="logs/fam_${FAM}_${TAG}_parts"; mkdir -p "$D"
echo "started $(date -u +%FT%TZ): family $FAM, $PART, 32 cases" > "$OUT"
seq 0 31 | xargs -P 32 -I{} bash -c "python scripts/fam_uniform.py $FAM $PART {}/32 > $D/case_{}.log 2>&1"
U=$(cat "$D"/case_*.log | grep -c ': unsat'); S=$(cat "$D"/case_*.log | grep -c ': sat'); K=$(cat "$D"/case_*.log | grep -c ': unknown')
{ echo "finished $(date -u +%FT%TZ): $U of 32 cases unsat, $S sat, $K unknown"
  if [ "$U" = 32 ]; then echo "RESULT $FAM: the mex rule holds $WHERE for all m (no counterexample in any of the 32 cases)";
  else echo "RESULT $FAM: NOT established"; cat "$D"/case_*.log | grep -A1 ': sat' | head -20; fi; } >> "$OUT"
git add "$OUT" "$D" && git commit -q -m "Background run: $FAM, mex rule $WHERE, 32 cases: $U unsat, $S sat

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>" && git push -q origin main
