#!/usr/bin/env bash
# Fit and refine the candidate trees (walls, band) for one family, detached; then numeric check and the quick Z3 parts.
#   start:  setsid nohup bash scripts/run_fit_bg.sh a3_near1 46 52,58,64,70 > /dev/null 2>&1 &
# The result is only a candidate until all Z3 parts (conv, mex_walls, mex_rest, h1, h2, h3) say unsat.
set -u
HERE="$(cd "$(dirname "$0")/.." && pwd)"; cd "$HERE"; source env.sh
FAM="$1"; BMAX="$2"; EXTRA="$3"
python scripts/fam_uniform.py "$FAM" forms > "logs/fam_${FAM}_forms.log" 2>&1
python scripts/fam_uniform.py "$FAM" refine walls "$BMAX" "$EXTRA" > "logs/fam_${FAM}_refine_walls.log" 2>&1 &
python scripts/fam_uniform.py "$FAM" refine band  "$BMAX" "$EXTRA" > "logs/fam_${FAM}_refine_band.log" 2>&1 &
wait
git add logs/fam_${FAM}_* data/fam_${FAM}_tree_* 2>/dev/null
git commit -q -m "Background fit: family $FAM, candidate trees (not a proof)

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>" && git push -q origin main
