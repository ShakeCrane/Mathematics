"""Cross-platform verification of the Mathematics-Goldbach research snapshot (standard library)."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = Path("tools/SHA256SUMS")
p = argparse.ArgumentParser()
p.add_argument("--git", action="store_true", help="check committed HEAD blobs")
p.add_argument("--experiments", action="store_true")
p.add_argument("--lean", action="store_true")
args = p.parse_args()

def blob(name):
    return subprocess.check_output(["git", "cat-file", "blob", "HEAD:" + name], cwd=ROOT)

manifest = blob(str(MANIFEST)).decode() if args.git else (ROOT / MANIFEST).read_text()
count = 0
for line in manifest.splitlines():
    if not line.strip():
        continue
    digest, name = line.split("  ", 1)
    data = blob(name) if args.git else (ROOT / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit("SHA256 mismatch: " + name)
    count += 1
print(f"SHA256 PASS: {count} files", flush=True)

if args.experiments:
    for f in sorted((ROOT / "preprints").glob("*/support/*.py")):
        print("Experiment:", f.relative_to(ROOT), flush=True)
        subprocess.run([sys.executable, str(f)], cwd=f.parent, check=True, timeout=180)

if args.lean:
    subprocess.run(["lake", "build", "Conjectures.OddPerfect.BlueFiveStartRadicalPrefix"],
                   cwd=ROOT / "lean", check=True, timeout=300)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for f in sorted((ROOT / "lean" / "auxiliary").glob("*/*.lean")):
        result = subprocess.run(
            ["lake", "env", "lean", str(f)],
            cwd=ROOT / "lean",
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=600,
        )
        print(result.stdout, end="")
        if result.returncode != 0 or "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
            raise SystemExit("Lean failed: " + str(f.relative_to(ROOT)))
        ax = re.findall(r"depends on axioms: \[(.*?)\]", result.stdout)
        if len(ax) < 1 or any(set(x.split(", ")) - allowed for x in ax):
            raise SystemExit("Axiom audit failed: " + str(f.relative_to(ROOT)))
        print(f"Lean PASS: {f.parent.name}/{f.name} ({len(ax)} audited declaration)", flush=True)
