# Reproducing the checks

[Overview](../README.md) · [Verification archive](README.md) · [Recorded environment](evidence/environment.json)

## 1. Inspect the saved results offline

From the repository root, with Python 3.11 or later, run

```sh
python -X utf8 -B verify.py
```

This standard-library check reads [SHA256SUMS](../SHA256SUMS), compares the local Lean sources with both audit inventories, checks the replay logs, and follows the 74 claim mappings and their dependencies. It also checks the hashes of the revised sections associated with the mapped statements. Expect the final line to begin with `PASS 74 mapped claims`. This command does not invoke Lean. If a file has been edited, use a clean checkout for the archived comparison.

## 2. Compile and replay the proofs

Use Linux or WSL, Python 3.11+, Git and Lean via elan. The recorded run used Lean 4.34.0-rc2 with mathlib at `15fe1e4eb92a37c66db923a0fa96596d7b504a35`. Allow several hours and substantial memory. Use a directory outside the checkout for run outputs.

For a new dependency installation, start in the repository root. This step needs network access. The mathlib checkout supplies the pinned transitive dependency manifest.

```bash
set -eu
cd verification
PKG="$(mktemp -d)"
git clone https://github.com/leanprover-community/mathlib4.git "$PKG/mathlib"
git -C "$PKG/mathlib" checkout --detach 15fe1e4eb92a37c66db923a0fa96596d7b504a35
(cd "$PKG/mathlib" && lake exe cache get)
for dep in "$PKG/mathlib"/.lake/packages/*; do
  if [ -d "$dep" ]; then ln -s "$dep" "$PKG/$(basename "$dep")"; fi
done
```

If the matching packages have already been built, enter `verification/` and set `PKG` to their absolute parent directory instead. It must contain mathlib and the eight dependencies as siblings. The environment check verifies all nine revisions. In the same shell run

```bash
python3 -B tools/environment.py --packages "$PKG"
RUN="$(mktemp -d)"
python3 -B tools/check.py --packages "$PKG" --out "$RUN" --jobs 3 --threads 3 --checker-threads 3
python3 -B tools/validate_run.py dev4210 "$RUN"
```

The build uses a new object directory, audits declarations and transitive axioms, and invokes `leanchecker --verbose PL01 Family Papers`. The last command compares the fresh results with dev4210. You can reduce concurrency on smaller machines. The historical build and replay are documented in [ACCEPTANCE.md](ACCEPTANCE.md).

## 3. Optional second pass over the complete imported environment

From `verification/`, in the same Bash session after a successful build, run

```bash
(
  cd formal
  unset LEAN_SRC_PATH
  export LEAN_NUM_THREADS=1
  export LEAN_PATH="$RUN/olean"
  for dir in "$PKG"/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$dir"; done
  leanchecker --verbose --fresh Papers
)
```

The [historical fresh pass](evidence/fresh/trial28/result.json) used objects from trial28. Both replay modes use Lean's own kernel implementation. The [scope record](evidence/scope-trial28.json) identifies filtered compiler wrappers. No theorem was excluded.

## 4. Rebuild a paper

From a paper's directory under [papers/source](../papers/source/), run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` three times with a full LaTeX installation. Check the log for unresolved references. The included PDFs are ready to read. Byte hashes of freshly typeset PDFs can vary by installation and time.
