#!/usr/bin/env bash
cd /home/ubuntu/shubham/test_math && source env.sh
for m in "$@"; do
  python experiments/three_symbolic_gen.py $m 7 19 2>&1 | grep -E 'cut points|end point|FAIL' >> logs/symbolic.log
  ( /usr/bin/time -f "m=$m wall %es" python scripts/check_symbolic.py $m 2>&1 | grep -E 'RESULT|wall|can fail|not ' ) >> logs/symbolic.log 2>&1
done
echo DONE >> logs/symbolic.log
