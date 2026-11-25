#!/usr/bin/env bash
# What is running in the background, and what has finished.   bash scripts/status.sh
cd "$(dirname "$0")/.."
echo "== running now"
ps -eo etimes,args | awk '$2=="python" && $3 ~ /^(scripts|experiments)\// {t=$1; k=$3" "$4" "$5; c[k]++; if (t>m[k]) m[k]=t} END {n=0; for (k in c) {printf "  %3d process(es), longest running %4d min: %s\n", c[k], m[k]/60, k; n++} if (n==0) print "  nothing"}'
echo "== background runs"
for f in logs/fam_*_mex_split.log; do [ -f "$f" ] || continue
  d="${f%_mex_split.log}_mex_parts"; echo "  $(basename "$f" _mex_split.log): $(cat "$d"/case_*.log 2>/dev/null | grep -c 'all m') of 32 cases answered (no counterexample: $(cat "$d"/case_*.log 2>/dev/null | grep -c ': unsat'), counterexample: $(cat "$d"/case_*.log 2>/dev/null | grep -c ': sat'))"
  sed 's/^/     /' "$f"
done
echo "== saved?"; git status -sb | head -1; git log --oneline -1 | cut -c1-90
