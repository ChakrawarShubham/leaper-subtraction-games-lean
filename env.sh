# Source this file: `source env.sh`
# Heavy files (Lean toolchain, Mathlib build, Python venv) live in $WORK.  Set WORK yourself to choose the place;
# otherwise the original data disk is used if it exists, else ~/test_math_work.
if [ -z "${WORK:-}" ]; then
  if [ -d /mnt/gamedata2 ]; then export WORK=/mnt/gamedata2/test_math_work; else export WORK=$HOME/test_math_work; fi
fi
export ELAN_HOME=$WORK/elan
export PATH=$ELAN_HOME/bin:$PATH
export HF_HOME=$WORK/hf
export PIP_CACHE_DIR=$WORK/pipcache
[ -f $WORK/venv/bin/activate ] && source $WORK/venv/bin/activate

export UV_CACHE_DIR=$WORK/uvcache
export PATH=$WORK/uvbin:$PATH
true
