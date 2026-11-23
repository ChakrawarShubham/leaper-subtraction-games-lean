#!/bin/bash
# waits for the detached build, then audits; everything goes to logs/three_audit.log
source /home/ubuntu/shubham/test_math/env.sh
R=/home/ubuntu/shubham/test_math
until grep -q 'build exit=' $R/logs/three_build.log; do sleep 5; done
cd $WORK/lean/GameProof
echo "== build =="; tail -n 5 $R/logs/three_build.log
echo "== forbidden tokens (expect none) =="; grep -nE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' GameProof/Three*.lean
echo "== axioms =="; lake env lean $R/scratch/ThreeAxioms.lean
echo "audit done exit=$?"
