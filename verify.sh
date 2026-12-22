#!/bin/sh
# Build every proof from source. An unsuccessful command ends the run.
set -eu
cd "$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)"
if [ "$#" -ne 0 ]; then
    echo 'Usage: ./verify.sh  (set LEAN_JOBS to limit parallel workers)' >&2
    exit 2
fi
for tool in lean lake python3 git curl zstd; do
    command -v "$tool" >/dev/null 2>&1 || { echo "Missing required program: $tool" >&2; exit 1; }
done
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_JOBS="${LEAN_JOBS:-3}"
export PYTHONUNBUFFERED=1
python3 -c 'import os, sys
if sys.version_info < (3, 9): sys.exit("Use Python 3.9 or later")
jobs = os.environ["LEAN_JOBS"]
if not jobs.isdecimal() or int(jobs) < 1: sys.exit("LEAN_JOBS must be a positive integer")'
version=$(lean --version)
echo "$version"
case "$version" in
    *"version 4.34.1,"*"5045d0056413266e57c625dcd7c365b10e377c52"*) ;;
    *) echo "Use the toolchain specified in lean-toolchain." >&2; exit 1 ;;
esac
mkdir -p .lake
work=$(mktemp -d "$PWD/.lake/verification.XXXXXXXX")
inputs="$PWD/.lake/project11-inputs"
echo "Fresh build in $work"
echo "[1/5] Fetching the locked packages and the Mathlib build cache"
lake --no-cache exe cache get
python3 - <<'PY'
import json, pathlib, subprocess
manifest = json.loads(pathlib.Path("lake-manifest.json").read_text())
for dep in manifest["packages"]:
    path = pathlib.Path(manifest["packagesDir"]) / dep["name"]
    rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if rev != dep["rev"]:
        raise SystemExit(f"Wrong revision for {dep['name']}: {rev}")
    print(dep["name"], rev)
PY

echo "[2/5] Fetching and checking the pinned Project 11 inputs"
python3 lean/checks/build_weak_abc.py fetch --cache "$work/replay" --inputs "$inputs"
echo "[3/5] Replaying the Project 11 export and checking weak many-term abc"
lake --no-cache env python3 lean/checks/build_weak_abc.py replay --cache "$work/replay" --inputs "$inputs"
echo "[4/5] Building all other modules and auditing the paper's declarations"
lake --no-cache env python3 lean/checks/build_remaining.py "$work"
printf '%s\n' "$work" > .lake/last-success
echo "Verification passed. The full audit is in $work/audit.log"
