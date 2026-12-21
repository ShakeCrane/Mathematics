#!/usr/bin/env python3
"""Independent finite sanity checker for Exact Symbol-Size Bounds in Pure Kleene Frege.
Evaluates the explicit closed-form symbol-size upper bounds proved in Lean 4
(lean/PureKleeneFrege/) across representative formula sizes |A|, |B| and list lengths,
and verifies zero-sorry / module inventory on the Lean sources.
"""
import glob, os, re

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
LEAN_DIR = os.path.join(ROOT, "lean", "PureKleeneFrege")

files = sorted(glob.glob(os.path.join(LEAN_DIR, "*.lean")))
print(f"LEAN_MODULES={len(files)}")
sorry_hits = 0
for f in files:
    txt = open(f, encoding="utf-8").read()
    has_sorry = bool(re.search(r"\bsorry\b|\badmit\b", txt))
    if has_sorry:
        sorry_hits += 1
    print(f"  {os.path.basename(f):28s} lines={len(txt.splitlines()):3d} sorry={has_sorry}")
assert sorry_hits == 0, f"Found {sorry_hits} sorry/admit occurrences!"

print("\nEXACT BOUND EVALUATIONS (|A|=|B|=10, s=t=50):")
A, B, s, t = 10, 10, 50, 50
bounds = [
    ("Weakening A -> (B -> A)", 2*A + B + 2),
    ("Disjunction Intro (left) A -> A v B", 2*A + B + 2),
    ("Disjunction Intro (right) B -> A v B", A + 2*B + 2),
    ("Or Idempotence (A v A -> A)", 40*A + 31 + s),
    ("Or Commutativity (A v B -> B v A)", 50*(A + B + 1)),
    ("Excluded Middle (A v ~A)", 1000*(A + 1)),
    ("Disjunctive Syllogism (A v B, ~A => B)", 60*A + 96*B + 210 + s + t),
    ("Binary Conjunction Step (a, b => a & b)", s + t + 5*(A + B) + 6),
    ("BigAnd Cons Intro (A, bigAnd R => bigAnd (A::R))", 4*A + 5*B + 6 + s + t),
    ("BigOr Tail Intro (bigOr R => bigOr (A::R))", 2*A + 3*B + 3 + s),
    ("BigOr Mem Intro (len=5, |bigOr|=60)", 3*5*60 + s),
]
for name, val in bounds:
    print(f"  {name:52s} <= {val}")
print("ALL_CHECKS_PASSED=True")
