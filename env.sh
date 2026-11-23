# Source this file: `source env.sh`
export WORK=/mnt/gamedata2/test_math_work
export ELAN_HOME=$WORK/elan
export PATH=$ELAN_HOME/bin:$PATH
export HF_HOME=$WORK/hf
export PIP_CACHE_DIR=$WORK/pipcache
[ -f $WORK/venv/bin/activate ] && source $WORK/venv/bin/activate

export UV_CACHE_DIR=$WORK/uvcache
export PATH=$WORK/uvbin:$PATH
true
