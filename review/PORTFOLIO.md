# Top-9 research portfolio

**Snapshot:** 8 December 2026, repository version 0.3.2.

This is a quality-ranked research portfolio, not a quota. Six candidates survive an initial screening. Slots 7–9 are deliberately vacant. The ranking is provisional and is not a peer-review or originality verdict.

## Ranking

| Rank | Manuscript / direction | Current status | Why it remains on the list | Main unresolved risk |
|---:|---|---|---|---|
| 1 | Sharp Window Variance, Range Topology, and Continuity of the Limiting Law for Multiplicative Singular Series | Public alphaXiv preprint | Broadest theorem package: random-squarefree-modulus representation, atomless limiting law, separated range bands, and explicit finite-sample bound | Top-line analytic theorems remain paper proofs; independent review of atomlessness and the secondary range gap is still needed |
| 2 | Critical-Scale Additive Energy of Short Intervals of Squares | New manuscript candidate | Claims a divisor-sum leading coefficient and an (O_\lambda(X)) error for mean nontrivial energy above the known square Sidon threshold | The endpoint-strip estimate, uniform lattice-sum error, and ordered-energy multiplicity require independent proof audit; priority search incomplete |
| 3 | Exact Fourier Extremizers of Periodic Doubling Orbits | Existing research note | Exact modular extremizer classification, period-four exception, sharp gap, and asymptotic | Finite certificate through period 56 is computer-assisted; priority versus doubling-map ergodic optimization remains open |
| 4 | Cutoff for Directed Dyadic Random Walks on Mersenne Cycles | Existing research note | Directed nonlazy walk on Mersenne moduli gives a distinct model from the prime-cycle result | Hough (2017), Theorem 6 has the same leading constant for a symmetric lazy power-of-two walk on prime cycles; model extension may be too modest and overlaps technically with rank 3 |
| 5 | Sharp Localization Thresholds for Four-Term Cubic Collisions | Existing research note | Sharp (sqrt{3/2}) threshold for the restricted unequal-linear-sum four-versus-four problem, with an explicit separated family | Restricted collision notion may have limited independent value; equal-linear-sum case is not resolved |
| 6 | Eventual Polynomial Rigidity of Positive Tuples from Their Lower Moments | New general-(m) manuscript candidate | Explicit threshold and a concise generating-function factorization for eventual multiset rigidity | May be a useful lemma rather than a paper; the general proof is paper-only and equivalent prior results have not been ruled out |

## Deliberately vacant positions

| Rank | Direction retained as a research lead | Why it is not currently a paper |
|---:|---|---|
| 7 | Quartic local rigidity in short intervals | A local lemma without a sufficiently broad theorem or independent paper-scale contribution |
| 8 | Low-support polynomial collision encoding | Currently an encoding/counting bound, not an independently motivated theorem |
| 9 | Inverse-window middle-moment and signed Mertens-transfer routes | The inverse-window route lacks its central middle-frequency second-moment estimate; the Mertens route depends on upstream inputs and is not originality-cleared |

## Portfolio notes

1. Ranks 3 and 4 share binary-orbit/Fourier techniques. Gemini should decide whether they are genuinely separate contributions or belong in one paper.
2. Rank 1 is publicly posted at [alphaXiv](https://www.alphaxiv.org/pdf/2612.multiplicative-singular-series-window-variance). It is a public preprint, not peer-reviewed acceptance.
3. Rank 2 does not claim to improve the square Sidon threshold of Garaev–Garayev–Konyagin (2026). Its proposed contribution is the average-energy asymptotic above that threshold.
4. Rank 6 may be better treated as a reusable lemma. Do not preserve it as a paper merely to fill a slot.
5. No manuscript should be promoted to submission-ready solely because its LaTeX compiles or an auxiliary Lean file compiles.

## Verification ledger

- **Rank 1:** archived exact Python checks and auxiliary Lean declarations; top-line analytic theorems are not Lean formalized.
- **Rank 2:** archived finite integer enumeration and output for selected (lambda,X); no independent rerun or independent proof audit is claimed in this maintenance revision. The asymptotic is paper-only.
- **Rank 3:** finite certificate and auxiliary Lean checks are archived; the full extremizer theorem is not Lean formalized.
- **Rank 4:** auxiliary Lean checks only; the cutoff theorem is paper-only.
- **Rank 5:** 18 auxiliary Lean declarations; the limiting threshold statement is paper-only.
- **Rank 6:** general-(m) theorem is paper-only. A separate triple-case Lean development is mentioned in the draft but is not archived here.

A vacant position is preferable to a derivative or unsupported paper.
