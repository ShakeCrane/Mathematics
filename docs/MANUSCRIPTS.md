# Manuscript catalogue

Six manuscript records in five result families (collection version 0.3.4).
This catalogue describes the main-branch contents and current evidential status; it is
not a ranking or a publication verdict. For the consolidated list of all seven public alphaXiv
preprints across main and the separate goldbach-proof-society release branch, see
[PUBLICATIONS.md](PUBLICATIONS.md) and [PUBLICATIONS.bib](PUBLICATIONS.bib).

## Family 002 — Public number-theory preprint

- **[Sharp window variance, range topology, and continuity of the limiting law for multiplicative singular series](../preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/README.md)** — Public alphaXiv preprint, not peer-reviewed. General multiplicative Ramanujan random-modulus law, sharp unattained extrema, atomlessness and concentration bound for the limiting law, three-band range separation for the Goldbach singular series, and a uniform finite-sample bound. [PDF](../preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/article.pdf), [source](../preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/build/source/main.tex), [verification scope](../preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/support/verification.md), [public alphaXiv preprint](https://www.alphaxiv.org/abs/2612.multiplicative-singular-series-window-variance).

## Family 001 — Analysis and probability research notes

- **[Exact Fourier extremizers of periodic doubling orbits](../preprints/Exact-Fourier-Extremizers-of-Periodic-Doubling-Orbits-December-4-2026/README.md)** — Research note. Exact modular Fourier extremizers, the period-four exception, a sharp uniform gap and asymptotic. The period-at-most-56 certificate is computer-assisted; the complete theorem is not Lean formalized. [PDF](../preprints/Exact-Fourier-Extremizers-of-Periodic-Doubling-Orbits-December-4-2026/article.pdf), [source](../preprints/Exact-Fourier-Extremizers-of-Periodic-Doubling-Orbits-December-4-2026/build/source/main.tex), [verification](../preprints/Exact-Fourier-Extremizers-of-Periodic-Doubling-Orbits-December-4-2026/support/verification.md).
- **[Cutoff for directed dyadic random walks on Mersenne cycles](../preprints/Cutoff-for-Directed-Dyadic-Random-Walks-on-Mersenne-Cycles-December-4-2026/README.md)** — Research note. Directed nonlazy walk on Mersenne moduli; its leading constant agrees with Hough's symmetric lazy prime-cycle model. The novelty of the model extension remains a mathematical question. [PDF](../preprints/Cutoff-for-Directed-Dyadic-Random-Walks-on-Mersenne-Cycles-December-4-2026/article.pdf), [source](../preprints/Cutoff-for-Directed-Dyadic-Random-Walks-on-Mersenne-Cycles-December-4-2026/build/source/main.tex), [verification](../preprints/Cutoff-for-Directed-Dyadic-Random-Walks-on-Mersenne-Cycles-December-4-2026/support/verification.md).

## Family 003 — Diophantine localization research note

- **[Sharp localization thresholds for four-term cubic collisions](../preprints/Sharp-Localization-Thresholds-for-Four-Term-Cubic-Collisions-December-4-2026/README.md)** — Research note. Elementary unequal-linear-sum (S_1 != 0) variant with a sharp square-root threshold and an explicit separated family. It does not settle the equal-linear-sum case. [PDF](../preprints/Sharp-Localization-Thresholds-for-Four-Term-Cubic-Collisions-December-4-2026/article.pdf), [source](../preprints/Sharp-Localization-Thresholds-for-Four-Term-Cubic-Collisions-December-4-2026/build/source/main.tex), [verification](../preprints/Sharp-Localization-Thresholds-for-Four-Term-Cubic-Collisions-December-4-2026/support/verification.md).

## Family 004 — Additive energy of polynomial sequences

- **[Critical-scale additive energy of short intervals of squares](../preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/README.md)** — Public alphaXiv preprint, version 0.3 (not peer-reviewed). Proves an explicit divisor-sum asymptotic for the dyadic-block mean nontrivial additive energy above the known square Sidon threshold, with an O_lambda(X) error. Every theorem, lemma, and proposition in the manuscript (Theorem 5.1, Lemmas 2.1, 2.2, 3.1, 3.2, and 4.1, vanishing below sqrt(8), positivity of C(lambda), and Proposition 5.2) is formally verified in Lean 4 (`lean/CriticalScaleSquareEnergy/`, 8 modules, 13 axiom-audited declarations, zero `sorry`, standard axioms only). [PDF](../preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/article.pdf), [LaTeX source](../preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/build/source/main.tex), [Lean 4 proof](../lean/CriticalScaleSquareEnergy.lean), [experiment](../preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/support/experiment.py), [verification boundary](../preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/support/verification.md), [public alphaXiv preprint](https://www.alphaxiv.org/abs/2612.critical-scale-square-additive-energy).

## Family 005 — Algebraic moment rigidity

- **[Eventual polynomial rigidity of positive tuples from their lower moments](../preprints/Polynomial-Moment-Rigidity-of-Positive-Tuples-December-8-2026/README.md)** — General-(m) theorem candidate. The manuscript gives a generating-function proof with an explicit coefficient threshold. The general theorem is paper-only; a separately mentioned triple-case Lean development is not archived here and is not part of the repository's verified Lean results. [LaTeX source](../preprints/Polynomial-Moment-Rigidity-of-Positive-Tuples-December-8-2026/build/source/main.tex), [verification boundary](../preprints/Polynomial-Moment-Rigidity-of-Positive-Tuples-December-8-2026/support/verification.md). No PDF is included.

## Formalization scope

The Lean directory contains one full top-line formalization (`CriticalScaleSquareEnergy`, Family 004, Theorem 5.1) and auxiliary declarations associated with four other manuscripts. See [the Lean documentation](../lean/README.md) for the exact scope.
