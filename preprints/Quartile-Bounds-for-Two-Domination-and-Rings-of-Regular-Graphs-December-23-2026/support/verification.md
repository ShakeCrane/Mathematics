# Verification record for Quartile Bounds for Two-Domination and Rings of Regular Graphs

Version 1.0, 23 December 2026. [Paper](../article.pdf) · [Lean modules](../../../lean/QuartileTwoDomination/) · [Build and axiom output](lean.log) · [Finite calculations](experiment.log)

## Scope of the proof

`TOP_LINE_COMPLETE` covers Theorems 1.1 and 1.2. The question (Q) concerns connected simple graphs on more than two vertices with order divisible by four. The sorted degree list is ascending, the rank is one-based, the multiplicity is the largest size of a degree class, and only vertices outside the chosen set need two neighbours in it. On connected graphs here the low-degree count is the sum of the numbers of leaves and degree-two vertices.

The Lean namespace is `WrittenOnTheWall.QuartileTwoDomination`. The core uses the infimum of attainable natural cardinalities. `Switch.minimum` proves attainment from the witness consisting of every vertex. Failure of (Q) means that the two-domination number is at least the product. The results constrain hypothetical failures. There is no universal proof or counterexample to (Q).

## Proof map

| Source module | Public results | Main role |
|---|---:|---|
| [Core](../../../lean/QuartileTwoDomination/Core.lean) | 21 | Definitions, multiplicity, sorted rank, max cut, small quartiles and the threshold 19 |
| [Reciprocal](../../../lean/QuartileTwoDomination/Reciprocal.lean) | 14 | Finite weighted sums for `p = 1/k` and the integer inequality (3.4) |
| [Bands](../../../lean/QuartileTwoDomination/Bands.lean) | 5 | Per-quartile multiplicity caps and order inequalities for `a = 2` |
| [ForcedVertex](../../../lean/QuartileTwoDomination/ForcedVertex.lean) | 3 | The order-independent cap at `(16,1)` and single-vertex repair |
| [Rational](../../../lean/QuartileTwoDomination/Rational.lean) | 9 | General rational weights, strict upper bound, order 120 and the forced leaf count |
| [OneLeaf](../../../lean/QuartileTwoDomination/OneLeaf.lean) | 3 | Saving at a support and the lower bound 36 |
| [TwoLeaves](../../../lean/QuartileTwoDomination/TwoLeaves.lean) | 5 | Simultaneous repair and support bounds 37 and 41 |
| [Reductions](../../../lean/QuartileTwoDomination/Reductions.lean) | 2 | `large_quartile` for every positive low-degree count and `order_cap` giving 620 |
| [Switch](../../../lean/QuartileTwoDomination/Switch.lean) | 10 | Non-bridge choice, explicit cyclic adjacency, connectedness, degree bijection and loss at most one per block |
| [Profile](../../../lean/QuartileTwoDomination/Profile.lean) | 4 | Sorted quartile upper bound and the exact connected regular ring profile |
| [Density](../../../lean/QuartileTwoDomination/Density.lean) | 10 | Replication, feasible orders, supremum formula, simultaneous approximation and conditional obstruction |

The first seven modules integrate the seven reduction proofs with named imports and namespaces. They are built from source. No compiled object from another project is needed. The proof of Theorem 1.2 is distributed across the audited case statements. Its principal entries include `Core.theorem_q_le_two`, `Core.theorem_q_eq_three_of_ne_boundary`, `Core.theorem_q_ge_nineteen`, `Reciprocal.q16_q17_a1_mult_caps`, `ForcedVertex.q16_a1_mult_le_nine`, the two `Reductions` results and the end results in the three leaf and rational modules.

The integer parameter in `Barrier.regular_ring` and `Barrier.transfer` is `t = q − 2`. The type `Fin (4*t)` indexes degrees `i.val + 3`, ending at `4q − 6`. Each block has order `m`. The lower bound is written additively over natural numbers to avoid truncated subtraction. In `Switch.restrict` a single incoming endpoint is inserted in the local set. Its mate regains a neighbour on restoring the edge. This also implies the weaker bound with cost two per block.

`Barrier.cStar` is the infimum of tail suprema over feasible graph orders. Including the zeroth tail repeats the first tail, since the order is required to be positive. `Barrier.finite_formula` subtracts one before normalizing by the order. `Barrier.transfer` allows any lower cutoff for the common order and has error `(4*t+1)ε`. Taking `ε = η/(4*t+1)` gives (1.3). `Barrier.obstruction` is an implication with the full `QuartileInequality` as hypothesis. This avoids any interchange of independent upper limits.

## Reproduction

From the repository root with the pinned toolchain and Mathlib cache available, run

```sh
(cd lean && lake build && lake env lean QuartileTwoDomination/AxiomAudit.lean)
python3 tools/verify.py --lean
python3 tools/verify.py --experiments
python3 tools/verify.py --git
```

Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. The [audit](../../../lean/QuartileTwoDomination/AxiomAudit.lean) checks all 86 public lemmas and theorems. The verifier checks their names and transitive axiom lists against `propext`, `Classical.choice` and `Quot.sound`. Private helpers are checked through their callers. See [lean.log](lean.log) for the actual build, declaration output and selected repository checks.

Run `python3 experiment.py` here to reproduce [experiment.log](experiment.log). Python uses integers and fractions. The script checks the caps, the two high-quartile order lists, three exact comparisons for the support degrees, and the telescoping identity at 896 test points. It extends the benchmark enclosure to `q = 9` (`M_9 < 9`), checks the exact two-domination numbers of switched `K_4`-rings (`r = 2, 3`) and the switched `K_{4,4}`-ring (`r = 2`), and constructs five circulant rings. For the smallest, each of the eight blocks has 12 vertices. All 32,768 local subsets are checked using the graph with the edge removed, allowing both exterior neighbours to contribute. The uncut graph is used separately for the exact block minima and for the repaired set.

The probability proof in Lean uses rational parameters, integer weights and finite sums. The elementary real-parameter presentation, the differentiation, interval comparison (including `q = 9`), and `c*_conn(3) = c*_conn(4) = 1/2` sharpness remark in Section 5, bibliographic data, and the explicit ring experiments are outside the Lean audit. None is needed as an input to either main theorem. No search over all graphs up to order 620 was performed.

## Prior work and search boundary

Searches on 23 December 2026 covered the conjecture number, rank conventions, minimum degree, two-domination in regular graphs, and probabilistic bounds. The following comparisons use the original list, formal statements, a preprint, journal records and a public counterexample record.

* [DeLaVina's list](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) supplies the question. The [Formal Conjectures entry](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture389a/) distinguishes the divisible-order problem from floor and ceiling variants. [Oliver's record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000020-v1.json) treats the floor extension on eleven vertices.
* [Hansberg and Volkmann](https://doi.org/10.1016/j.dam.2008.10.011) obtain probabilistic upper bounds for general k-domination. Here exact degree counts enter a telescoping sum and forcing one or two leaves changes the selected-neighbour probabilities.
* Fink and Jacobson (1985) introduced `k`-domination (see also the survey of [Chellali, Favaron, Hansberg and Volkmann (2012)](https://doi.org/10.1007/s00373-011-1040-3), *Graphs Combin.* 28 (2012), 1–55), and [Caro and Roditty (1990)](https://doi.org/10.1155/S016117129000031X) proved `gamma_2(G) <= n/2` for minimum degree at least three.
* [Bujtás and Jaskó](https://doi.org/10.1016/j.dam.2017.05.014) (*Discrete Appl. Math.* 242 (2018), 4–15; preprint [arXiv:1612.08301v1](https://arxiv.org/abs/1612.08301v1)) recall the max-cut argument in Section 1.3 and develop a changing-weight method in Theorem 1. Table 1 of `arXiv:1612.08301v1` supplies the printed inputs in our comparison. We use a separate one-sample Bernoulli optimization. We did not rerun their linear programs or treat their rounded decimals as exact optimal constants.
* [Hoppen and Mansan](https://doi.org/10.1016/j.dam.2022.01.002) give bounds in random regular and sufficiently large girth settings. Our switch treats arbitrary connected regular blocks and relates their independent worst-case densities to a single degree quartile.

The optimized expectations are enclosed by 56 rational bisections per degree, with outward rounding only at display. The intervals in Table 2 correspond to fixed printed inputs. The aggregate exceeds the target for quartiles 5 through 8 even with a downward perturbation of 0.00001 in each of the five active entries. This comparison does not certify a world record or imply that the actual extremal sum exceeds the target.

The search included primary records from WOWII (`conjectures.json` and `definitions.json`), the raw Lean source in Google DeepMind's Formal Conjectures, Oliver's Palomar Registry JSON, Crossref and OpenAlex citation records (for Caro–Roditty 1990, Hansberg–Volkmann 2009, Chellali–Favaron–Hansberg–Volkmann 2012, Bujtás–Jaskó 2018, and Hoppen–Mansan 2022), arXiv API queries, and public web searches. Paywalled full-text databases and MathSciNet were not exhaustively covered. The search cannot establish priority.

## Typesetting and distribution

Compile [the canonical source](../build/source/main.tex) with Tectonic 0.17.0 from the manuscript directory using `tectonic -X compile --keep-logs -o . build/source/main.tex` and rename the resulting `main.pdf` to `article.pdf`. The archive was built with `SOURCE_DATE_EPOCH=1797984000`. Check the [submission package](../../../submission/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs/submission-guide.md) separately. The two reference PDFs are byte-identical. The archived submission TeX has the human byline and matching PDF metadata, with the same mathematical text and AI disclosure. Both editions compiled to eight A4 pages with embedded fonts, zero warnings/overflows (verified by exact text bounding-box checks within the 28 mm margins), and nine bibliography entries. Pagination flows naturally without manual page breaks. No file has been submitted to a preprint service.
