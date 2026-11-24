#!/usr/bin/env bash
# Resume the main Claude Code session of this project without having to remember its id.
# Restores the session files from the `session-backup` branch first if they are not on this machine.  See RESUME.md.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
ID=cb458d96-dd92-4ec9-817a-1d20984ea3c5        # main research session ("leaper-games-math")
SLUG="$(printf '%s' "$HERE" | sed 's/[^A-Za-z0-9]/-/g')"
[ -f "$HOME/.claude/projects/$SLUG/$ID.jsonl" ] || bash "$HERE/scripts/restore_session.sh"
cd "$HERE"
exec claude --resume "$ID"
