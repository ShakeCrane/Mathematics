"""Cross-platform verification of the research snapshot (standard library)."""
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
    expected = {"Cutoff-for-": 3, "Exact-Fourier-": 5, "Sharp-Localization-": 18, "Sharp-Window-": 17}
    for f in sorted((ROOT / "lean" / "auxiliary").glob("*/*.lean")):
        n = next(n for prefix, n in expected.items() if f.parent.name.startswith(prefix))
        result = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT / "lean", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace", timeout=240)
        print(result.stdout, end="")
        if result.returncode != 0 or "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
            raise SystemExit("Lean failed: " + f.name)
        ax = re.findall(r"depends on axioms: \[(.*?)\]", result.stdout)
        if len(ax) != n or any(set(x.split(", ")) - {"propext", "Classical.choice", "Quot.sound"} for x in ax):
            raise SystemExit("Axiom audit failed: " + f.name)
        print(f"Lean PASS: {f.parent.name} ({n} printed declarations)", flush=True)
    subprocess.run(["lake", "build", "CriticalScaleSquareEnergy"], cwd=ROOT / "lean", check=True, timeout=600)
    main_thm = ROOT / "lean" / "CriticalScaleSquareEnergy" / "MainTheorem.lean"
    result = subprocess.run(["lake", "env", "lean", str(main_thm)], cwd=ROOT / "lean", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace", timeout=240)
    print(result.stdout, end="")
    if result.returncode != 0 or "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
        raise SystemExit("Lean failed: CriticalScaleSquareEnergy/MainTheorem.lean")
    ax = re.findall(r"depends on axioms: \[(.*?)\]", result.stdout)
    if len(ax) != 10 or any(set(x.split(", ")) - {"propext", "Classical.choice", "Quot.sound"} for x in ax):
        raise SystemExit("Axiom audit failed: CriticalScaleSquareEnergy/MainTheorem.lean")
    print("Lean PASS: Critical-Scale-Additive-Energy-of-Squares-December-8-2026 (10 printed declarations, full top-line theorem)", flush=True)
