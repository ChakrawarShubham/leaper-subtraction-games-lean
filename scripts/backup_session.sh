#!/usr/bin/env bash
# Refresh the `session-backup` branch of the private backup repository (git remote `backup`) with the current Claude Code session files of this clone and the
# large symbolic tables.  The branch always holds ONE commit (it is replaced, not appended to).  See RESUME.md.
# Usage: bash scripts/backup_session.sh [main-session-id]
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
cd "$HERE"
R="${BACKUP_REMOTE:-backup}"      # git remote of the PRIVATE repository that holds the session backup
git remote get-url "$R" >/dev/null 2>&1 || { echo "no git remote named $R: add the private backup repository with  git remote add $R <url>"; exit 1; }
SLUG="$(printf '%s' "$HERE" | sed 's/[^A-Za-z0-9]/-/g')"
SRC="$HOME/.claude/projects/$SLUG"
[ -d "$SRC" ] || { echo "no session folder $SRC"; exit 1; }
MAIN="${1:-$(ls -S "$SRC"/*.jsonl | head -1 | sed 's/.*\///; s/\.jsonl$//')}"     # default: the largest transcript
# refuse to push anything that looks like a credential
if grep -rqE 'ghp_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{30,}|sk-ant-[A-Za-z0-9_-]{20,}|AKIA[0-9A-Z]{16}|hf_[A-Za-z0-9]{30,}|-----BEGIN [A-Z ]*PRIVATE KEY-----' "$SRC"; then
  echo "credential-like string found in $SRC: not pushing"; exit 1
fi
TMP="$(mktemp -d)"; export GIT_INDEX_FILE="$TMP/index"; W="$TMP/tree"
mkdir -p "$W/claude-project" "$W/large-data"
cp -a "$SRC/." "$W/claude-project/"
printf '%s\n' "$MAIN" > "$W/claude-project/MAIN_SESSION"
for f in data/three_symbolic_m8.json data/three_symbolic_m9.json data/three_symbolic_m1[0-9].json; do
  [ -f "$f" ] && gzip -c "$f" > "$W/large-data/$(basename "$f").gz"
done
cat > "$W/README.md" <<EOT
# Session backup (not part of the paper or the code)

Snapshot of $(date -u +%Y-%m-%dT%H:%MZ), taken at commit $(git rev-parse --short HEAD) of \`main\`.
Claude Code session files (\`claude-project/\`, main session \`$MAIN\`) and the symbolic tables too large for
\`main\` (\`large-data/\`).  To restore: check out \`main\` and follow \`RESUME.md\` (\`bash scripts/restore_session.sh\`).

This branch must stay in a private repository: it contains the whole working conversation.
EOT
git --work-tree="$W" add -A
TREE="$(git write-tree)"
C="$(git commit-tree "$TREE" -m "Session backup $(date -u +%Y-%m-%dT%H:%MZ)

Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>")"
unset GIT_INDEX_FILE; rm -rf "$TMP"
git update-ref refs/heads/session-backup "$C"
git push -q --force "$R" session-backup
echo "session-backup -> $C (main session $MAIN)"
