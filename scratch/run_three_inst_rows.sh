#!/bin/bash
# usage: run_three_inst.sh a b   -> generates, compiles, logs to logs/inst_a_b.log
source /home/ubuntu/shubham/test_math/env.sh
R=/home/ubuntu/shubham/test_math; a=$1; b=$2; n=ThreeInst_${a}_${b}
cd $R && python scripts/gen_three_cert.py $a $b --rows > logs/inst_${a}_${b}.log 2>&1 || exit 1
cp lean/src/$n.lean $WORK/lean/GameProof/GameProof/
cd $WORK/lean/GameProof
/usr/bin/time -f "$n wall=%es rss=%MKB" lake env lean -o .lake/build/lib/lean/GameProof/$n.olean GameProof/$n.lean >> $R/logs/inst_${a}_${b}.log 2>&1
echo "$n exit=$?" >> $R/logs/inst_${a}_${b}.log
