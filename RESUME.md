# Resuming this work on another machine

This repository holds the code, Lean proofs, paper, explainer, logs and data. Steps 1 and 2 are all that is needed to
rebuild and re-check everything.

The Claude Code session that produced the work (transcripts and memory notes) is not public. The author keeps it on the
branch `session-backup` of a separate private repository; steps 3 and 4 are for the author and need access to it:

```
git remote add backup <url of the private repository>
```

## 1. Clone

```
mkdir -p /home/ubuntu/shubham
git clone git@github.com:ChakrawarShubham/leaper-subtraction-games-lean.git /home/ubuntu/shubham/test_math
cd /home/ubuntu/shubham/test_math
```

Use this exact path if you can. Any other path also works for the code; for resuming the session see the note in step 3.

## 2. Rebuild the environment (about 10–20 minutes, mostly downloading the Mathlib cache)

Needs: Linux, `git`, `curl`, about 10 GB of free disk. No `sudo`.

```
export WORK=$HOME/test_math_work     # optional: where the Lean toolchain, Mathlib build and Python venv go
bash scripts/setup.sh
source env.sh
```

`scripts/setup.sh` installs the Lean toolchain manager (elan), Lean 4.36.0 with Mathlib v4.36.0, a Python 3.12 venv
with the packages of `requirements.txt`, copies `lean/src` into a Lean project, and builds it. If `WORK` is not set,
it defaults to `/mnt/gamedata2/test_math_work` when `/mnt/gamedata2` exists and to `~/test_math_work` otherwise.
If you set `WORK` yourself, export it in every new shell before `source env.sh`.

Check that it worked:

```
bash scripts/verify_lean.sh           # builds the Lean project and audits the axioms
python scripts/check_symbolic.py 2    # re-proves the m = 2 symbolic certificate with Z3 (seconds)
```

Building the paper additionally needs `pdflatex` (TeX Live): `cd paper && for i in 1 2 3 4; do pdflatex paper.tex; done`.

## 3. Restore and resume the Claude Code session

Needs Claude Code installed and logged in (`claude`).

```
bash scripts/resume.sh
```

That one command restores the session files if they are missing and opens the main session, so there is no id to
remember. It is the same as:

```
bash scripts/restore_session.sh
claude --resume cb458d96-dd92-4ec9-817a-1d20984ea3c5
```

The session is also named `leaper-games-math` (set with `/rename`), so it can be picked by name from the list that
plain `claude --resume` shows.

`restore_session.sh` fetches the backup from the remote `backup`, copies the session files to `~/.claude/projects/<folder>` and unpacks the tables for
m = 8, 9, 10 into `data/`. `<folder>` is the absolute path of the clone with every character other than a letter or
digit replaced by `-`; the script computes it from where the clone actually is.

Note on paths: Claude Code looks sessions up by working directory, and the transcript refers to files under
`/home/ubuntu/shubham/test_math`. Resuming at the same path is the safe case. At a different path the
session should still open, but this has not been tried, and file paths mentioned earlier in the conversation will
point to the old location.

If resuming fails for any reason, nothing is lost: start a new session in the clone and ask it to read
`research_log.md`, `results.md`, `conjectures.md` and `paper/what_we_proved.md`, which record what was done, what is
proved and what is open. The raw conversation is the file `cb458d96-….jsonl` in the restored folder.

## 4. Keeping the backup current

The backup is a snapshot. Before shutting a machine down:

```
git push                              # the work itself
bash scripts/backup_session.sh        # the session (replaces the single commit on session-backup of the remote `backup`)
```

`backup_session.sh` refuses to push if the session files contain something that looks like an API key or private key.

## Not in the repository

- The symbolic tables for m = 8, 9, 10 (14-30 MB each): regenerate them with `bash scratch/run_symbolic.sh`, which
  also re-runs the Z3 check; the log of the original run is `logs/symbolic.log`.
- Downloaded literature PDFs (`data/lit/`): re-download from arXiv (identifiers are in `novelty_report.md` and the
  paper's references).
- The Lean build cache and the Mathlib cache: rebuilt by `scripts/setup.sh`.
