#!/usr/bin/env bash
# Restore the Claude Code session (transcripts + memory) and the large symbolic tables from the `session-backup`
# branch, so that `claude --resume` works in this clone.  Run from anywhere inside the clone.  See RESUME.md.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
cd "$HERE"
git fetch -q origin session-backup
# Claude Code keeps sessions in ~/.claude/projects/<absolute path with every non-alphanumeric character replaced by '-'>
SLUG="$(printf '%s' "$HERE" | sed 's/[^A-Za-z0-9]/-/g')"
DEST="$HOME/.claude/projects/$SLUG"
TMP="$(mktemp -d)"
git archive origin/session-backup | tar -x -C "$TMP"
mkdir -p "$DEST"
cp -an "$TMP/claude-project/." "$DEST/"            # -n: never overwrite a newer local session file
for f in "$TMP"/large-data/*.json.gz; do
  out="data/$(basename "${f%.gz}")"
  [ -f "$out" ] || gunzip -c "$f" > "$out"
done
rm -rf "$TMP"
echo "session files restored to $DEST"
echo "sessions available:"; ls "$DEST"/*.jsonl | sed 's/.*\//  /; s/\.jsonl$//'
echo "resume the main session with:  cd $HERE && claude --resume $(cat "$DEST/MAIN_SESSION" 2>/dev/null || echo '<id>')"
