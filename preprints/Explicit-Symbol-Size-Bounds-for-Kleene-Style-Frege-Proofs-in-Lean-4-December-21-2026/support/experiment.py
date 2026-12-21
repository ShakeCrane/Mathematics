"""Family 006 structural and cost checks. Add --lean to require kernel checking."""
import argparse
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", action="store_true")
args = parser.parse_args()
paper = Path(__file__).resolve().parents[1]
root = paper if (paper / "lean").exists() else paper.parents[1]
lib = root / "lean" / "PureKleeneFrege"


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


modules = set("""AxiomAudit BigAndConsIntro BigOrMemIntro BigOrTailIntro
ConjunctionStep Core DeductionCore DisjunctionIntro DisjunctiveSyllogism
ExcludedMiddle ListConjunction OrComm OrIdempotence Soundness Weakening""".split())
targets = set("""weakening disjunctionIntro orIdempotence bigOrTailIntro bigOrMemIntro
bigAndConsIntro orComm excludedMiddle liftProof conjunctionStep listConjunction
disjunctiveSyllogism excludedMiddleWitness soundness sizeLowerBound
disjunctiveSyllogismBound conjunctionStepBound""".split())
files = {f.stem:f for f in lib.glob("*.lean")}
require(set(files)==modules, "Missing or unexpected Lean modules: "+str(sorted(modules ^ set(files))))
entry = lib.with_suffix(".lean")
require(entry.is_file(), "Missing Lean library entry point")
for f in [*files.values(), entry]:
    require(not re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^\s*(?:public\s+)?axiom\b",
                          re.sub(r"/-.*?-/", "", f.read_text(encoding="utf8"), flags=re.S), re.M), "Review source: "+f.name)
audit = files["AxiomAudit"].read_text(encoding="utf8")
require(set(re.findall(r"^#print axioms OG\.(\w+)", audit, re.M))==targets, "Audit target mismatch")
require(audit.count("#check OG.")==12, "Missing legacy checks")
print("Source inventory:",len(files),"modules plus entry point,",len(targets),"audit targets")

# Compute affine costs directly from the explicit list of excluded-middle lines.
src = files["ExcludedMiddle"].read_text(encoding="utf8")
cost = {"A":(1,0)}
for name, op, operands in re.findall(r"let (\w+) : Formula V := (not|or|imp) (.+)",src):
    xs = operands.split()
    require(len(xs)==(1 if op=="not" else 2), "Unknown term shape")
    cost[name] = (sum(cost[x][0] for x in xs), 1+sum(cost[x][1] for x in xs))
lines = re.search(r"have h29 : IsProof \[([^]]+)\]",src)[1].split(", ")
total = tuple(map(sum,zip(*(cost[x] for x in lines))))
require(len(lines)==29 and total==(183,315), "Witness cost mismatch")
print("Excluded middle:",len(lines),"lines, affine coefficients",total)

# Reconstruct the 29 added lines of the syllogism proof independently of hsize_exact.
ds = files["DisjunctiveSyllogism"].read_text(encoding="utf8")
cost = {"A":(1,0,0),"B":(0,1,0)}
for name, term in re.findall(r"let (\w+) : Formula V := (.+)",ds):
    tokens = term.replace("(","").replace(")","").split()
    def parse():
        x = tokens.pop(0)
        if x in cost:
            return cost[x]
        require(x in ("Formula.imp","Formula.or","Formula.not"),"Unknown node "+x)
        a = parse()
        b = (0,0,0) if x=="Formula.not" else parse()
        return (a[0]+b[0],a[1]+b[1],a[2]+b[2]+1)
    cost[name] = parse()
    require(not tokens, "Unparsed tokens")
terms = re.findall(r"let L(\d+) : List \(Formula V\) := (\w+) :: L(\d+)",ds)
require(len(terms)==29 and all(int(i)==j==int(h)+1 for j,(i,_,h) in enumerate(terms,1)),
        "Unexpected syllogism derivation")
total = tuple(map(sum,zip(*(cost[x] for _,x,_ in terms))))
require(total==(55,91,202), "Syllogism cost mismatch")
print("Syllogism overhead:",len(terms),"lines, affine coefficients",total)
for a in range(1,65):
    for b in range(1,65):
        charge = (2*a+2*b+3)+(a+2*b+2)+(a+b+1)
        require(charge==4*a+5*b+6<=5*(a+b)+6, "Conjunction mismatch")
        require(6*b*b+charge<=6*(a+b+1)**2, "List bound mismatch")
        require(2*a+3*b+3<=3*(a+b+1), "Disjunction budget mismatch")
print("Finite budget checks: 4096 size pairs in [1,64]^2")
if args.lean:
    wd = root / "lean"
    subprocess.run(["lake","build","PureKleeneFrege","PureKleeneFrege.AxiomAudit"],
                   cwd=wd, check=True)
    result = subprocess.run(["lake","env","lean","PureKleeneFrege/AxiomAudit.lean"],
                            cwd=wd, text=True, capture_output=True, check=True)
    report = result.stdout+result.stderr
    print(report,end="")
    seen = re.findall(r"'OG\.(\w+)' depends on axioms: \[([^]]*)\]",report)
    require(len(seen)==len(targets) and {x for x,_ in seen}==targets, "Incomplete kernel audit")
    for n,deps in seen:
        require({dep.strip() for dep in deps.split(",")} <= {"propext","Classical.choice","Quot.sound"}, n)
    print("Lean audit passed for",len(seen),"declarations.")
else:
    print("Lean not run in this mode. Use --lean for compilation and the axiom audit.")
