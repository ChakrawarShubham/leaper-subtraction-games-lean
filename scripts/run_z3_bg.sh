#!/usr/bin/env bash
# All solver checks for one family whose candidate trees exist, detached:
#   start:  setsid nohup bash scripts/run_z3_bg.sh a3_near1 82,94,106 > /dev/null 2>&1 &
# numeric comparison on the given b, then conv, h1, h2, h3, and the two mex checks in 32 cases each. Every part pushes itself.
set -u
HERE="$(cd "$(dirname "$0")/.." && pwd)"; cd "$HERE"; source env.sh
FAM="$1"; BS="$2"
python scripts/fam_uniform.py "$FAM" numeric "$BS" > "logs/fam_${FAM}_numeric.log" 2>&1 &
for part in conv h1 h2 h3; do python scripts/fam_uniform.py "$FAM" $part > "logs/fam_${FAM}_z3_${part}.log" 2>&1 & done
bash scripts/run_family_bg.sh "$FAM" mex_walls &
bash scripts/run_family_bg.sh "$FAM" mex_rest &
wait
git add logs/fam_${FAM}_* 2>/dev/null; git commit -q -m "Background run: family $FAM, numeric and Z3 parts finished

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>" && git push -q origin main
