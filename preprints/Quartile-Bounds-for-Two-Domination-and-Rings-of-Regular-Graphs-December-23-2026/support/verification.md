# Verification record for Quartile Bounds for Two-Domination and Rings of Regular Graphs

Version 2.0, 26 December 2026 (revises v1.0, 23 December 2026, alphaXiv `2612.quartile-bounds-two-domination-regular-graphs`, `doi:10.83249/yv41-6240`). [Paper](../article.pdf) · [Lean modules](../../../lean/QuartileTwoDomination/) · [Build and axiom output](lean.log) · [Finite calculations](experiment.log)

## Scope of the proof

`TOP_LINE_COMPLETE` covers Theorems 1.1, 1.2, and 1.3 (including Proposition 4.2, Theorem 3.2, and Theorem 4.1). Theorem 1.1 retains the exact-rank (`4 | n`, `q = d_{n/4}`) regular-graph obstruction, whose implication `S_q <= q` also follows from the ceiling-rank conjecture. Theorems 1.2 and 1.3 remove `4 | n` and establish all bounds for the ceiling rank `ceilDeg G = d_{ceil(n/4)}` on every connected simple graph with `n > 2`, with exact-rank specializations via `Ceiling.exactRank`.

Both `conjecture389a` (`4 | n`) and `conjecture389a.variants.ceil` remain open in general. The floor variant `conjecture389a.variants.floor` is externally disproved on 11 vertices (Thesis Unit 3007; J. Oliver, `PALOMAR-2026-12-15-000020-v1`). The Lean namespace is `WrittenOnTheWall.QuartileTwoDomination` (except `QuartileQ3Boundary` and `QuartileQ3Balanced`, which retain their upstream namespaces).

## Proof map (35 source modules, 297 audited declarations)

| Source module | Public results | Main role |
|---|---:|---|
| [Bad1Alter](../../../lean/QuartileTwoDomination/Bad1Alter.lean) | 3 | Alteration dropping `bad1` vertices adjacent to `bad0 ∪ (bad1 \ K)` |
| [Bands](../../../lean/QuartileTwoDomination/Bands.lean) | 5 | v1 reciprocal multiplicity caps and order bounds for `a = 2` |
| [BernUniversalClosed](../../../lean/QuartileTwoDomination/BernUniversalClosed.lean) | 6 | Universal pure Bernoulli `(p, 1-p, C)` bounds including `q = 4, m >= 5, a >= 1` (`p = 37/100`) |
| [Ceiling](../../../lean/QuartileTwoDomination/Ceiling.lean) | 7 | Divisibility-free ceiling rank `ceilDeg = d_{ceil(n/4)}`, counts (3.1), `exactRank`, and `low` (`q <= 3`) |
| [Core](../../../lean/QuartileTwoDomination/Core.lean) | 21 | Definitions, max-cut Lemma 3.1, small quartiles, and v1 `q >= 19` threshold |
| [Density](../../../lean/QuartileTwoDomination/Density.lean) | 10 | Replication, feasible orders, supremum formula (1.2), approximation (1.3), and conditional `obstruction` |
| [Double](../../../lean/QuartileTwoDomination/Double.lean) | 11 | Packed hypergeometric `m = 2` bands (`B = 34, 36`) and ceiling-neighbour dispatch `near1..3` |
| [ForcedVertex](../../../lean/QuartileTwoDomination/ForcedVertex.lean) | 3 | v1 leaf-forcing repair and `q = 16, a = 1, m <= 9` bound |
| [HubMisK6Closed](../../../lean/QuartileTwoDomination/HubMisK6Closed.lean) | 5 | `K = 6, p = 33/100, D = 3` Hub+MIS bound, infinite tail (`m >= 3805`), and `d = 15` finite pivot (`m >= 43`) |
| [HubMisMidClosed](../../../lean/QuartileTwoDomination/HubMisMidClosed.lean) | 4 | Mid-`q` `K = 5` Hub+MIS bounds (`p = 0.24, 0.22, 0.19` with slack) |
| [HubMisP16Closed](../../../lean/QuartileTwoDomination/HubMisP16Closed.lean) | 5 | Universal `p = 1/6, D = 9, K = 5` Hub+MIS bound closing `q >= 18` (all `a >= 0`) and `q >= 17, a >= 1` |
| [HubMisParamClosed](../../../lean/QuartileTwoDomination/HubMisParamClosed.lean) | 29 | Parametric `K = 5` Hub+MIS engine (with/without slack) and `p = 0.20, 0.19, 0.18` instances |
| [HubMisSlackClosed](../../../lean/QuartileTwoDomination/HubMisSlackClosed.lean) | 6 | Slack-enabled `K = 5` Hub+MIS bounds (`p = 0.34, 0.27, 0.25, 0.23, 0.21`) closing `a >= 4, m >= 3` |
| [Hypergeom](../../../lean/QuartileTwoDomination/Hypergeom.lean) | 3 | Fixed-size `k`-subset hypergeometric averaging kernel `gH` and `universal_hypergeom_gamma2_lt` |
| [HypergeomRat](../../../lean/QuartileTwoDomination/HypergeomRat.lean) | 10 | Rational upper-recurrence hypergeometric checks for `q = 17, 18` |
| [M2B34Closed](../../../lean/QuartileTwoDomination/M2B34Closed.lean) | 14 | `checkM2B34` pool alteration and unconditional `B = 34` endpoint theorems (`n = 120, 116, 112, 108`) |
| [OneLeaf](../../../lean/QuartileTwoDomination/OneLeaf.lean) | 3 | v1 single forced-leaf saving and `q = 17, a = 2` support degree `>= 36` |
| [P16Band](../../../lean/QuartileTwoDomination/P16Band.lean) | 10 | Parameter-band corollaries from `p = 1/6` rational sampling |
| [PoolDom](../../../lean/QuartileTwoDomination/PoolDom.lean) | 8 | Local domination bounds for `bad0`/`bad1` with `e >= 1` pool neighbours |
| [PoolExclude](../../../lean/QuartileTwoDomination/PoolExclude.lean) | 1 | Pool-exclusion reduction on maximal independent prefix `U` |
| [PrefixSat](../../../lean/QuartileTwoDomination/PrefixSat.lean) | 14 | Prefix-saturation dichotomy (`n_3 = ... = n_7 = 2` or `gamma_2 < B`) |
| [Profile](../../../lean/QuartileTwoDomination/Profile.lean) | 4 | Sorted quartile upper bound and exact regular-ring degree profile |
| [Q16Q17Closed](../../../lean/QuartileTwoDomination/Q16Q17Closed.lean) | 5 | Exact-rank `q = 16, a >= 2` and `q = 17, a >= 1` closures |
| [Q17Q18Closed](../../../lean/QuartileTwoDomination/Q17Q18Closed.lean) | 10 | Natural-arithmetic hypergeometric closures for `q = 17, 18` |
| [Q18A0InfClosed](../../../lean/QuartileTwoDomination/Q18A0InfClosed.lean) | 29 | Foundational `p = 1/6` Hub+MIS helpers and `uBad`/`pBad` definitions |
| [Q3Balanced](../../../lean/QuartileTwoDomination/Q3Balanced.lean) | 1 | Balanced max-cut existence (`|S| = 12`) on hypothetical `(3,2,4,24)` boundary |
| [Q3Boundary](../../../lean/QuartileTwoDomination/Q3Boundary.lean) | 13 | Exact low-degree and high-side max-cut structure on `(3,2,4,24)` |
| [Q3Closed](../../../lean/QuartileTwoDomination/Q3Closed.lean) | 2 | 7-subset hypergeometric closure (`gamma_2 <= 13`) eliminating `(3,2,4,24)` |
| [Rational](../../../lean/QuartileTwoDomination/Rational.lean) | 9 | v1 rational-parameter Bernoulli sampling for `q = 16, 17, a = 2` |
| [Reciprocal](../../../lean/QuartileTwoDomination/Reciprocal.lean) | 14 | v1 finite weighted sums for `p = 1/k` and integer inequality (3.4) |
| [Reductions](../../../lean/QuartileTwoDomination/Reductions.lean) | 2 | v1 `large_quartile` and `order_cap` (`n <= 620`) |
| [Revision](../../../lean/QuartileTwoDomination/Revision.lean) | 10 | v2 top-line dispatcher: `double_band`, `end_ranges`, `middle`, `a_ge_five_closed`, `order_cap*`, `exact_*` |
| [SumBridge](../../../lean/QuartileTwoDomination/SumBridge.lean) | 5 | Degree-packing monotonicity `sum_gH_le_range_foldl` |
| [Switch](../../../lean/QuartileTwoDomination/Switch.lean) | 10 | Non-bridge choice, cyclic adjacency, connectedness, degree bijection, loss `<= 1` per block |
| [TwoLeaves](../../../lean/QuartileTwoDomination/TwoLeaves.lean) | 5 | v1 simultaneous two-leaf repair and support bounds `37, 41` |

Separately, a read-only audit snapshot of the 100-module working proof tree from which the v2 modules were distilled compiled with `EXIT=0` and standard axioms only. The v2 repository library integrates the minimal closed-loop 35-module subset into `lean/QuartileTwoDomination.lean` with full transitive closure and zero `sorry`, `admit`, `sorryAx`, `native_decide`, `axiom`, or `opaque`.

## Reproduction

From the repository root with the pinned toolchain (Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

```sh
(cd lean && lake build QuartileTwoDomination && lake env lean QuartileTwoDomination/AxiomAudit.lean)
python3 tools/verify.py --lean
python3 tools/verify.py --experiments
python3 tools/verify.py --git
```

The audit (`lean/QuartileTwoDomination/AxiomAudit.lean`) queries all 297 public lemmas and theorems with `#print axioms`. Every dependency lies in `{propext, Classical.choice, Quot.sound}`. See [lean.log](lean.log) for the complete authentic build and verifier output.

Run `python3 experiment.py` in `support/` to reproduce [experiment.log](experiment.log). Using only the Python standard library with exact integer and rational arithmetic, the script checks: (i) all v1 reciprocal caps, leaf/support bounds, telescoping identities, Bujtás–Jaskó + Bernoulli benchmark `M_q` for `4 <= q <= 9`, switched `K_4`/`K_{4,4}` sharpness rings, and five circulant rings (32,768 local repair tests on the order-96 ring); (ii) Oliver's 11-vertex graph under floor vs. ceiling rank (`q_floor = 1` bound `5 < 6`; `q_ceil = 3` bound `9 >= 6`, slack `3`); (iii) all 12 `K = 5` Hub+MIS rational configurations (including `HubMisP16` at `p = 1/6`), exact-rational assertions for every region claim in Table 2, the `BernUniversal` `p = 37/100` check at `(q, m, a) = (4, 5, 1)`, and `K = 6` infinite-tail (`m >= 3805`) vs. `d = 15` finite-pivot (`m >= 43`) compression; (iv) the `q = 3` boundary inequality (`1,066,648 < 1,085,280`); (v) all seven packed hypergeometric `m = 2` bands, all seven saturated prefix + pool-domination checks, and a diagnostic check for the open `(13, 4, 2)` corner (`n = 103, 104`: packed `34.196, 34.395 > 34`, prefix-deleted `j = 18` at most `33.689, 33.882 < 34`, and `pool_check` at `k = 17` at most `33.767, 33.970 < 34`); and (vi) the v2 failure caps (`a = 2: m <= 8, n <= 232`; `a = 3: m <= 3, n <= 120`; `a = 4: m = 2, n <= 104`). No exhaustive graph search up to order 232 was performed.

## Prior work and search boundary

In addition to the v1 prior-art records (DeLaViña WOWII, Formal Conjectures, Fink–Jacobson 1985, Caro–Roditty 1990, Hansberg–Volkmann 2009, Chellali–Favaron–Hansberg–Volkmann 2012, Bujtás–Jaskó 2018 / `arXiv:1612.08301v1`, Hoppen–Mansan 2022), v2 adds and verifies:

* Our v1 public alphaXiv preprint: S. Fang and AI Assistant (23 December 2026), `2612.quartile-bounds-two-domination-regular-graphs`, `doi:10.83249/yv41-6240`.
* Formal Conjectures raw Lean source (`WrittenOnTheWallII/GraphConjecture389a.lean`) distinguishing `conjecture389a` (`4 | n`), `variants.floor`, and `variants.ceil`.
* External `floor`-variant refutation: Thesis.org Unit 3007 (14 December 2026, `https://thsis.org/board/3007`, 11-vertex counterexample) and J. Oliver (15 December 2026, `PALOMAR-2026-12-15-000020-v1`, also summarized on Wolfram MathWorld `DominationNumber.html`).
* Adjacent conjecture background (not conflated with 389a): Jun Qing (28 July 2026), *The 2-Domination Number and the Upper Median Degree: A Proof of Graffiti.pc Conjecture 387*, `arXiv:2607.27246v1`.

Paywalled databases and MathSciNet were not exhaustively covered; this review cannot certify priority.

## Typesetting and distribution

Both editions compile with Tectonic 0.17.0 (`SOURCE_DATE_EPOCH=1798246800`) to **14 A4 pages** with **zero errors, zero warnings, zero overfull/underfull boxes**, pure ASCII LaTeX, 1 TikZ figure, 5 tables, and 12 bibliography entries. All 14 rendered pages were visually checked via `pdftoppm` PNG exports; every table, equation, and diagram fits cleanly within the 28 mm margins. The arXiv source archive (`source.tar.gz`) contains only the human-author `main.tex` (changing solely the visible byline and `pdfauthor` to `Shaoxun Fang`, retaining the AI assistance disclosure). No file has been submitted to a preprint service.
