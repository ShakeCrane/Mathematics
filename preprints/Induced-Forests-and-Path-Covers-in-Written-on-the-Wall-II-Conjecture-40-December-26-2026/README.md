# Induced Forests and Path Covers in Written on the Wall II, Conjecture 40

**Shaoxun Fang and AI Assistant**
Westlake University · 26 December 2026 · Version 1.0 (independently audited)

Repository preprint, unreviewed and unsubmitted. Family 008.

[Paper](article.pdf) · [LaTeX](build/source/main.tex) · [BibTeX](citation.bib) · [Submission guide](../../submission/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40/submission-guide.md)

## Scope

For finite connected simple graphs of order at least two (with no bound on graph order $n$), the paper proves $p+b+1\le 2f$ unconditionally whenever the largest induced forest has at most five vertices (`Theorem 1.1`) and whenever $p\ge 2$ and $f\le p+2$ (`Theorem 1.2`, forcing $b\le p+3$). Consequently, every counterexample satisfies $p\ge 2$ and $f\ge p+3$, every two-path failure requires $b=2k$ and $f=k+1$ with $k\ge 5$, and the minimal remaining forest order $f=6$ reduces to $(p,b)\in\{(2,10),(3,9),(3,10)\}$.

A third unconditional result (`Theorem 1.3`) establishes a Hamiltonian path in every connected bipartite graph with bipartition sizes $4$ and $5$ and forest order at most $6$ (sharp at $f=7$). Section 4 also retains specialized eight-vertex core certificates, Section 5 gives direct seven-vertex absorption theorems, and Section 7 proves unconditional traceability for graphs with $\alpha\le k$ containing an induced $K_{k,k}$ plus nine local attachment obstructions at gap $f-p=3$.

Conjecture 40 remains open in general (starting at $f=6$).

## Proofs and checks

- [Lean entry](../../lean/ForestCover.lean) and [axiom audit](../../lean/ForestCover/AxiomAudit.lean) use the shared Lean 4.36.0 project (37 proof modules, 405 audited declarations). The appendix pairs all 35 numbered results 1-to-1 with their files and full declarations.
- [Verification and prior work](support/verification.md) distinguishes the frozen source snapshot from the proofs as built. The [inventory](support/inventory.tsv) records names, source digests, coverage and log evidence.
- [Finite checks and inventory program](support/experiment.py) · [Output](support/experiment.log) · [Lean build and audit](support/lean.log).

Original article and documentation are licensed under CC BY 4.0. The code and Lean proofs use Apache 2.0. See the [repository notice](../../LICENSE).
