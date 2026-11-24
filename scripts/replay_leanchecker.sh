#!/usr/bin/env bash
# Independent replay of the compiled proofs with `leanchecker` (the stand-alone kernel re-checker shipped with Lean).
# Builds every certificate module, then replays each module of the project; Mathlib is taken from its compiled files.
# Output: logs/leanchecker.log  (one line per module: "OK <module> <seconds>s" or "FAIL <module>").
set -uo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
source "$HERE/env.sh"
P="$HERE/lean/GameProof"; LOG="$HERE/logs/leanchecker.log"
cp "$HERE"/lean/src/Three*.lean "$P/GameProof/"
cd "$P"
MODS=$(ls GameProof/*.lean | sed 's/\.lean$//; s/\//./')
{ echo "== leanchecker replay, $(date -u +%Y-%m-%dT%H:%MZ), $(lean --version)"; echo "== building all modules"; } > "$LOG"
lake build $MODS >> "$LOG.build" 2>&1; echo "build exit $?" >> "$LOG"
export P
echo $MODS | tr ' ' '\n' | xargs -P 12 -I{} bash -c 's=$(date +%s); if (cd "$P" && lake env leanchecker {} >/dev/null 2>&1); then echo "OK {} $(( $(date +%s)-s ))s"; else echo "FAIL {}"; fi' >> "$LOG"
echo "== done: $(grep -c '^OK' "$LOG") OK, $(grep -c '^FAIL' "$LOG") FAIL, $(date -u +%H:%MZ)" >> "$LOG"
