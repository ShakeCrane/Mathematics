# Mathematics

An AI-assisted mathematical research collection by Shaoxun Fang and AI Assistant.

The main branch contains eleven manuscript records across nine result families. Two manuscripts are publicly available as alphaXiv preprints: *Sharp Window Variance* (Family 002) and *Critical-Scale Additive Energy of Short Intervals of Squares* (Family 004). Family 004 has 100% of its theorems, lemmas, and propositions formally verified in Lean 4 (lean/CriticalScaleSquareEnergy/, zero sorry, standard axioms only). Family 006 has a Lean library covering the stated proof budgets and soundness. Family 007 (v2.0, 26 December 2026) proves the conditional regular-graph obstruction, closes `q <= 3`, `q >= 18` (all `a >= 0`), `q >= 16, a >= 1`, and `a >= 5` for the ceiling rank (no `4 | n`), introduces a `d = 15` finite-pivot truncation at `q = 5` (`m >= 43`), and caps `a >= 2` failures at `n <= 232`, all verified in Lean 4 (35 modules, 297 audited declarations). Family 008 proves Written on the Wall II, Conjecture 40 unconditionally for forest order at most five and for $p\ge 2, f\le p+2$, plus $(4,5)$-bipartite traceability at $f\le 6$, all verified in Lean 4 (405 audited declarations across 37 modules). Family 009 gives conditional valuation bounds and a local obstruction (v1.1, 8 pages, 8 proof modules, 43 audited public lemmas and theorems). For an odd perfect number $N$ with $3\nmid N$, four exact squares (at $5,11,2801,17351$) force $41\nmid N$ and $v_{21787}(N)\ge6$. The general bound $11\omega(N)\le4\Omega(N)+8$ remains open. Five manuscripts have auxiliary Lean files. The separate goldbach-proof-society release branch contains five additional community-authored alphaXiv preprints. The [consolidated publications index](docs/PUBLICATIONS.md) links all seven public preprints to their source and Lean records. No claim to have proved the binary Goldbach conjecture is made.

## License

This repository uses a dual-license structure (see [LICENSE](LICENSE)):
- **Code, Lean 4 proofs, and scripts** (`lean/`, `tools/`, `preprints/*/support/*.py`): [Apache License 2.0](LICENSE-APACHE) (`Apache-2.0`)
- **Original manuscripts, LaTeX sources, PDFs, and documentation**: [CC BY 4.0](LICENSE-CC-BY-4.0) (`CC-BY-4.0`)
- **Third-party and community-derived content** (including community-sourced branches such as `goldbach-proof-society`): remains governed by its original upstream licenses and copyright holders.

All agents and contributors must read [AGENTS.md](AGENTS.md) before working in this repository.

## Browse

- [Manuscript catalogue](docs/MANUSCRIPTS.md)
- [Consolidated public-preprint index (7 alphaXiv records)](docs/PUBLICATIONS.md)
- [Machine-readable seven-preprint registry](docs/publications.json)
- [Publication versioning and provenance policy](docs/PUBLICATION_VERSIONING.md)
- [BibTeX citations for all 7 public preprints](docs/PUBLICATIONS.bib)
- [Manuscripts and supporting evidence](preprints/)
- [Lean 4 proof library](lean/README.md)
- [Submission package — Family 002 (Goldbach Singular Series)](submission/Sharp-Window-Variance-of-the-Goldbach-Singular-Series/submission-guide.md)
- [Submission package — Family 004 (Critical-Scale Square Energy)](submission/Critical-Scale-Additive-Energy-of-Squares/submission-guide.md)
- [Submission package — Family 006 (Explicit Symbol-Size Bounds for Kleene-Style Frege Proofs in Lean 4)](submission/Explicit-Symbol-Size-Bounds-for-Kleene-Style-Frege-Proofs-in-Lean-4/submission-guide.md)
- [Family 007 — Quartile Bounds for Two-Domination and Rings of Regular Graphs](preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026/README.md) · [PDF](preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026/article.pdf) · [Submission package](submission/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs/submission-guide.md)
- [Family 008 — Induced Forests and Path Covers in Written on the Wall II, Conjecture 40](preprints/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40-December-26-2026/README.md) · [PDF](preprints/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40-December-26-2026/article.pdf) · [Submission package](submission/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40/submission-guide.md)
- [Family 009 — Valuation-Load Reductions for Odd Perfect Numbers Not Divisible by Three](preprints/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three-December-26-2026/README.md) · [PDF](preprints/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three-December-26-2026/article.pdf) · [Submission package](submission/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three/submission-guide.md)
- [Reproducibility](docs/REPRODUCIBILITY.md)

Cite a specific manuscript and version using the citation information in its directory. Repository-level citation metadata is provided in [CITATION.cff](CITATION.cff).
