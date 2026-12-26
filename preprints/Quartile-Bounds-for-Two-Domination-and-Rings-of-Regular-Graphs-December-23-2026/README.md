# Quartile Bounds for Two-Domination and Rings of Regular Graphs

**Shaoxun Fang and AI Assistant**

Westlake University · 26 December 2026 · Version 2.0 · Family 007

This is Version 2.0, a major revision of the public alphaXiv v1 preprint [`2612.quartile-bounds-two-domination-regular-graphs`](https://www.alphaxiv.org/abs/2612.quartile-bounds-two-domination-regular-graphs) (23 December 2026, `doi:10.83249/yv41-6240`). It is not peer-reviewed. The exact-rank (`4 | n`, `d_{n/4}`) and ceiling-rank (`d_{ceil(n/4)}`) statements of Written on the Wall II Conjecture 389a both remain open in general; the floor-rank variant (`d_{max(1, floor(n/4))}`) is externally disproved on 11 vertices (Thesis Unit 3007; J. Oliver, `PALOMAR-2026-12-15-000020-v1`).

## Results

* **Regular-graph obstruction (Theorem 1.1, preserved from v1).** A cyclic edge switch preserves degrees and loses at most one unit of two-domination per block, identifying `c*_conn(d)` with a supremum of finite ratios and forcing `sum_{d=3}^{4q-6} c*_conn(d) <= q` for every `q >= 4`. Benchmark sums `M_q` from Bujtás–Jaskó Table 1 and one-sample Bernoulli expectations exceed `q` precisely on `5 <= q <= 8`, and `c*_conn(3) = c*_conn(4) = 1/2` are exact.
* **Complete closure of `q <= 3` (Theorem 1.2, Theorem 3.2).** Hypergeometric 7-subset averaging eliminates the sole v1 boundary tuple `(q, m, a, n) = (3, 2, 4, 24)` (`gamma_2 <= 13 < 14`), closing all weakly admissible graphs with `q_ceil <= 3`.
* **Divisibility-free Hub+MIS+Bernoulli coupling and end-range closure (Theorem 1.2, Theorem 4.1).** Dropping `4 | n` so every bound covers the ceiling rank `q_ceil`, the general `(p, D, K)` coupling closes `q >= 18` for all `m >= 2, a >= 0` (resolving v1's open `q = 18, a = 0`), closes `q >= 16, a >= 1` for all `m >= 2` (with hypergeometric alteration closing `q + a >= 17` with `q >= 14` at `m = 2`, including `q = 17, m = 2, a = 0` and the three ceiling neighbours `n = 115, 111, 107`), closes `q >= 15, a >= 2` and `q >= 14, a >= 3`, and closes all `a >= 5`.
* **Finite-pivot truncation at `q = 5` and global `a >= 2` order caps (Theorem 1.3, Proposition 4.2).** Truncating the `K = 6, p = 0.33, D = 3` bound at `d = 15` reduces the `q = 5, a >= 1` threshold 88-fold within v2 (`m >= 3805` to `m >= 43`) and proves `q = 5, a >= 3, m >= 3`. Combined with middle-quartile `K = 5` thresholds, any ceiling-rank failure with `a >= 2` satisfies `4 <= q <= 14`, `a <= 4`, `m <= 8`, and `n <= 232` (down from `n <= 620` in v1; `a = 3` caps at `n <= 120`, `a = 4` forces `m = 2, n <= 104`).

## Evidence and files

[Article](article.pdf) · [Authoritative TeX](build/source/main.tex) · [BibTeX](citation.bib) · [Submission guide](../../submission/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs/submission-guide.md)

[Lean entry](../../lean/QuartileTwoDomination.lean) · [Audit](../../lean/QuartileTwoDomination/AxiomAudit.lean) · [Build and axiom log](support/lean.log) · [Experiment](support/experiment.py) · [Output](support/experiment.log) · [Proof map, references and limitations](support/verification.md)

Theorems 1.1, 1.2, and 1.3 all have status `TOP_LINE_COMPLETE` in Lean 4.36.0 (**35 modules, 297 audited public declarations**, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only). The two archived PDFs carry the repository byline; the arXiv source archive changes the byline and PDF author metadata to Shaoxun Fang while retaining the AI assistance disclosure.
