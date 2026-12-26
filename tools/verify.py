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
p.add_argument("--forest-only", action="store_true", help="limit requested reproductions to Family 008")
args = p.parse_args()
if args.forest_only and not (args.lean or args.experiments):
    p.error("--forest-only requires --lean or --experiments")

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

publication_check = [sys.executable, str(ROOT / "tools" / "verify_publications.py")]
if args.git:
    publication_check.append("--git")
subprocess.run(publication_check, cwd=ROOT, check=True)

if args.experiments:
    for f in sorted((ROOT / "preprints").glob("*/support/*.py")):
        if args.forest_only and not f.parents[1].name.startswith("Induced-Forests-and-Path-Covers-"):
            continue
        print("Experiment:", f.relative_to(ROOT), flush=True)
        subprocess.run([sys.executable, str(f)], cwd=f.parent, check=True, timeout=180)
if args.lean and not args.forest_only:
    expected = {"Cutoff-for-": 3, "Exact-Fourier-": 5, "Sharp-Localization-": 18, "Sharp-Window-": 17, "Two-Point-": 22}
    for f in sorted((ROOT / "lean" / "auxiliary").glob("*/*.lean")):
        n = next(n for prefix, n in expected.items() if f.parent.name.startswith(prefix))
        result = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT / "lean", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace", timeout=240)
        print(result.stdout, end="")
        if result.returncode != 0 or "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
            raise SystemExit("Lean failed: " + f.name)
        ax = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
        if len(ax) != n or any({name.strip() for name in x.split(",")} - {"propext", "Classical.choice", "Quot.sound"} for x in ax):
            raise SystemExit("Axiom audit failed: " + f.name)
        print(f"Lean PASS: {f.parent.name} ({n} printed declarations)", flush=True)
    subprocess.run(["lake", "build", "CriticalScaleSquareEnergy"], cwd=ROOT / "lean", check=True, timeout=600)
    top_line_files = [("MainTheorem.lean", 10), ("Regularity.lean", 3)]
    total_ax = 0
    for fname, exp_n in top_line_files:
        fpath = ROOT / "lean" / "CriticalScaleSquareEnergy" / fname
        result = subprocess.run(["lake", "env", "lean", str(fpath)], cwd=ROOT / "lean", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace", timeout=240)
        print(result.stdout, end="")
        if result.returncode != 0 or "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
            raise SystemExit(f"Lean failed: CriticalScaleSquareEnergy/{fname}")
        ax = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
        if len(ax) != exp_n or any({name.strip() for name in x.split(",")} - {"propext", "Classical.choice", "Quot.sound"} for x in ax):
            raise SystemExit(f"Axiom audit failed: CriticalScaleSquareEnergy/{fname}")
        total_ax += len(ax)
    print(f"Lean PASS: Critical-Scale-Additive-Energy-of-Squares-December-8-2026 ({total_ax} printed declarations, full paper formalized)", flush=True)
    frege = list((ROOT / "preprints").glob("Explicit-Symbol-Size-*/support/experiment.py"))
    if len(frege) != 1:
        raise SystemExit("Expected one Family 006 verifier")
    subprocess.run([sys.executable, str(frege[0]), "--lean"], cwd=ROOT, check=True, timeout=900)

    lib = ROOT / "lean" / "QuartileTwoDomination"
    audit = lib / "AxiomAudit.lean"
    required = set()
    for module in lib.glob("*.lean"):
        if module == audit:
            continue
        src = module.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|opaque)\b", src):
            raise SystemExit("Forbidden proof shortcut in " + module.name)
        namespace = re.search(r"^namespace ([\w.]+)", src, re.M)[1]
        required.update(namespace + "." + x for x in re.findall(r"^(?:theorem|lemma) (\w+)", src, re.M))
    targets = re.findall(r"^#print axioms ([\w.]+)$", audit.read_text(encoding="utf-8"), re.M)
    if len(targets) != 297 or set(targets) != required:
        raise SystemExit("QuartileTwoDomination audit inventory mismatch")
    subprocess.run(["lake", "build", "QuartileTwoDomination"], cwd=lib.parent, check=True, timeout=1200)
    result = subprocess.run(["lake", "env", "lean", "QuartileTwoDomination/AxiomAudit.lean"],
                            cwd=lib.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", timeout=300)
    print(result.stdout, end="")
    result.check_returncode()
    seen = re.findall(r"'([\w.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                      result.stdout)
    if len(seen) != len(required) or {name for name, _ in seen} != required:
        raise SystemExit("QuartileTwoDomination missing audit output")
    for name, deps in seen:
        if deps and set(map(str.strip, deps.split(","))) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected axioms for " + name)
    print(f"Lean PASS: QuartileTwoDomination ({len(seen)} public lemmas and theorems)", flush=True)

if args.lean:
    import runpy

    lib = ROOT / "lean" / "ForestCover"
    audit = lib / "AxiomAudit.lean"
    paper, = (ROOT / "preprints").glob("Induced-Forests-and-Path-Covers-*")
    scan = runpy.run_path(str(paper / "support" / "experiment.py"))
    required = {}
    for module in [lib.with_suffix(".lean"), *sorted(lib.glob("*.lean"))]:
        src = scan["code"](module.read_text(encoding="utf-8"))
        if re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|opaque|unsafe)\b", src):
            raise SystemExit("Forbidden proof shortcut in " + module.name)
        for name in scan["names"](src):
            if name in required:
                raise SystemExit("Duplicate declaration " + name)
            required[name] = module.stem
    targets = re.findall(r"^#print axioms (\S+)$", audit.read_text(encoding="utf-8"), re.M)
    if len(targets) != 405 or len(set(targets)) != len(targets) or set(targets) != required.keys():
        raise SystemExit("ForestCover audit inventory mismatch")
    tex = (paper / "build" / "source" / "main.tex").read_text(encoding="utf-8")
    rows = re.findall(r"^\\entryrow\{([^}]+)\}.*?\}\{(\w+)\}\{([^}]+)\}$", tex, re.M)
    labels = re.findall(r"\\begin\{(?:theorem|lemma|prop)\}\\label\{([^}]+)\}", tex)
    if (len(rows) != 35 or len({r[2] for r in rows}) != len(rows)
            or [r[0] for r in rows] != labels
            or any(required.get(name) != stem for _, stem, name in rows)):
        raise SystemExit("ForestCover theorem-to-source table mismatch")
    subprocess.run(["lake", "build", "ForestCover"], cwd=lib.parent, check=True)
    result = subprocess.run(["lake", "env", "lean", "ForestCover/AxiomAudit.lean"],
                            cwd=lib.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", timeout=300)
    print(result.stdout, end="")
    result.check_returncode()
    seen = re.findall(r"^'([^ \n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                      result.stdout, re.M)
    if len(seen) != len(required) or {name for name, _ in seen} != required.keys():
        raise SystemExit("Missing ForestCover audit output")
    for name, deps in seen:
        if deps and set(map(str.strip, deps.split(","))) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected axioms for " + name)
    print(f"Lean PASS: ForestCover ({len(seen)} public declarations, {len(rows)} paper entries)", flush=True)

if args.lean and not args.forest_only:
    lib = ROOT / "lean" / "RedBValuationLoad"
    audit = lib / "AxiomAudit.lean"
    paper, = (ROOT / "preprints").glob("Valuation-Load-Reductions-*")
    modules = {}
    inventory = set()
    for source in [lib.with_suffix(".lean"), *sorted(lib.glob("*.lean"))]:
        src = source.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|opaque|unsafe)\b", src):
            raise SystemExit("Forbidden proof shortcut in " + source.name)
        if source in (lib.with_suffix(".lean"), audit):
            continue
        ns = re.search(r"^namespace (\w+)", src, re.M)[1]
        modules[source.stem] = ns
        inventory.update(ns + "." + n for n in re.findall(r"^(?:lemma|theorem) (\w+)", src, re.M))
    imports = re.findall(r"^public import RedBValuationLoad\.(\w+)$",
                         lib.with_suffix(".lean").read_text(encoding="utf-8"), re.M)
    targets = re.findall(r"^#print axioms (\S+)$", audit.read_text(encoding="utf-8"), re.M)
    if (len(modules) != 8 or set(imports) != modules.keys() or len(targets) != 43
            or len(inventory) != len(targets) or set(targets) != inventory):
        raise SystemExit("RedBValuationLoad audit inventory mismatch")
    tex = (paper / "build" / "source" / "main.tex").read_text(encoding="utf-8")
    rows = re.findall(r"^\\maprow\{(.*)\}\{(\w*)\}\{(\w+)\}$", tex, re.M)
    labels = re.findall(r"\\begin\{(?:lemma|theorem|proposition)\}\\label\{([^}]+)\}", tex)
    mapped = set()
    stem = ""
    for _, module, name in rows:
        stem = module or stem
        mapped.add(modules[stem] + "." + name)
    if (len(labels) != 8 or len(mapped) != len(rows) or len(rows) != 24 or not mapped <= inventory
            or [m for label, _, _ in rows for m in re.findall(r"\\ref\{((?:lem|thm|prop):[^}]+)\}", label)] != labels):
        raise SystemExit("RedBValuationLoad paper-to-module mapping mismatch")
    subprocess.run(["lake", "build", lib.name], cwd=lib.parent, check=True, timeout=1200)
    result = subprocess.run(["lake", "env", "lean", "RedBValuationLoad/AxiomAudit.lean"],
                            cwd=lib.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", timeout=300)
    print(result.stdout, end="")
    result.check_returncode()
    seen = re.findall(r"^'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                      result.stdout, re.M)
    if len(seen) != len(inventory) or {name for name, _ in seen} != inventory:
        raise SystemExit("Missing RedBValuationLoad audit output")
    for name, deps in seen:
        if deps and set(map(str.strip, deps.split(","))) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected axioms for " + name)
    print(f"Lean PASS: {lib.name} ({len(seen)} public lemmas and theorems, {len(labels)} paper results)",
          flush=True)
