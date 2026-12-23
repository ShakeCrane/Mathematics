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

manifest = blob(str(MANIFEST)).decode() if args.git else (ROOT / MANIFEST).read_text(encoding="utf-8")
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
    wd = ROOT / "lean"
    subprocess.run(["lake", "build", "Conjectures.OddPerfect.BlueFiveStartRadicalPrefix"],
                   cwd=wd, check=True, timeout=300)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for f in sorted((wd / "auxiliary").glob("*/*.lean")):
        result = subprocess.run(
            ["lake", "env", "lean", str(f)],
            cwd=wd,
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

    # Family 006: Audit Conjectures.CenterManuscripts (13 frozen declarations + axiom audit)
    namespace = "Conjectures.CenterManuscripts"
    family = wd / "Conjectures" / "CenterManuscripts"
    targets = set("""FractionClassification PyramidNeighbourParity BookCommonNeighbours
        BookCriticalFailure CriticalNumeratorBound DistanceJoinColors LargestDistinctUnique
        TreeParityFraction TreeResidualTestBound TreeConditionalTest GlobalCellMass
        EliminationTransverse MordellModelSearch""".split())
    entry = family.with_suffix(".lean")
    imports = re.findall(r"^import Conjectures\.CenterManuscripts\.(\w+)$", entry.read_text(encoding="utf-8"), re.M)
    if len(imports) != len(targets) or set(imports) != targets:
        raise SystemExit("Incomplete CenterManuscripts library")
    for f in [entry, *family.glob("*.lean")]:
        if re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|opaque|unsafe|partial|implemented_by|extern)\b", f.read_text(encoding="utf-8")):
            raise SystemExit("Review Lean source: " + f.name)
    subprocess.run(["lake", "build", namespace], cwd=wd, check=True, timeout=900)
    statements = family / "StatementCheck.lean"
    examples = re.findall(r" := Conjectures\.CenterManuscripts\.(\w+)$", statements.read_text(encoding="utf-8"), re.M)
    if len(examples) != len(targets) or set(examples) != targets:
        raise SystemExit("Missing or duplicate CenterManuscripts statement check")
    subprocess.run(["lake", "env", "lean", str(statements.relative_to(wd))], cwd=wd, check=True, timeout=240)
    print(f"Lean PASS: {namespace} ({len(examples)} frozen task types)", flush=True)
    audit = family / "AxiomAudit.lean"
    result = subprocess.run(["lake", "env", "lean", str(audit.relative_to(wd))], cwd=wd,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", timeout=240, check=True)
    print(result.stdout, end="")
    seen = re.findall(r"'Conjectures\.CenterManuscripts\.(\w+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", result.stdout)
    if len(seen) != len(targets) or {name for name, _ in seen} != targets:
        raise SystemExit("Missing or duplicate CenterManuscripts audit target")
    for name, deps in seen:
        if deps and {a.strip() for a in deps.split(",")} - allowed:
            raise SystemExit("Unexpected axiom: " + name)
    print(f"Lean PASS: {namespace} ({len(seen)} checked results)", flush=True)
