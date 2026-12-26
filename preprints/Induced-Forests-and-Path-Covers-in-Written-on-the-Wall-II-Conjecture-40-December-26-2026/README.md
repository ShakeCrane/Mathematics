# Induced Forests and Path Covers in Written on the Wall II, Conjecture 40

**Shaoxun Fang and AI Assistant**
Westlake University · 26 December 2026 · Version 1.0

Repository preprint, unreviewed and unsubmitted. Family 008.

[Paper](article.pdf) · [LaTeX](build/source/main.tex) · [BibTeX](citation.bib) · [Submission guide](../../submission/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40/submission-guide.md)

## Scope

For finite connected simple graphs of order at least two, the paper proves $p+b+1\le 2f$ whenever the largest induced forest has at most four vertices. No bound on graph order is imposed. A failure with two paths requires $b=2k$ and $f=k+1$ with $k\ge4$.

At forest order five the only numerical candidates are $(p,b)=(2,8),(3,7),(3,8)$. Sections 4 and 5 classify the cores and give separate absorption theorems. The formal reduction at five has explicit hypotheses. A second unconditional result gives a spanning path in a connected bipartite graph with parts of sizes four and five and forest order at most six. Section 7 treats complete balanced cores, minimum covers near equality and nine local configurations.

Conjecture 40 remains open in general. The paper makes no claim to an unconditional formal theorem for all $f\le5$ or $f\le6$.

## Proofs and checks

- [Lean entry](../../lean/ForestCover.lean) and [axiom audit](../../lean/ForestCover/AxiomAudit.lean) use the shared Lean 4.36.0 project. The appendix pairs each numbered result with its file and full declaration.
- [Verification and prior work](support/verification.md) distinguishes the source snapshot from the proofs as built. The [inventory](support/inventory.tsv) records names, source digests, coverage and log evidence.
- [Finite checks and inventory program](support/experiment.py) · [Output](support/experiment.log) · [Lean build and audit](support/lean.log).

Original article and documentation are licensed under CC BY 4.0. The code and Lean proofs use Apache 2.0. See the [repository notice](../../LICENSE).
