#!/usr/bin/env bash
# Generate and check quadratic-regime certificates; one line per game in logs/three_quad.log
cd /home/ubuntu/shubham/test_math && source env.sh
P=lean/GameProof
run() { a=$1; b=$2
  python scripts/gen_three_cert_quad.py $a $b > /dev/null
  cp lean/src/ThreeQInst_${a}_${b}.lean $P/GameProof/
  s=$(date +%s)
  if (cd $P && lake env lean GameProof/ThreeQInst_${a}_${b}.lean 2>&1 | grep -q error); then st=FAIL; else st=ok; fi
  echo "$st $a $b $(( $(date +%s) - s ))s" >> logs/three_quad.log; }
export -f run; export P
printf '%s\n' "$@" | xargs -P 4 -n 2 bash -c 'run "$@"' _
echo DONE >> logs/three_quad.log
