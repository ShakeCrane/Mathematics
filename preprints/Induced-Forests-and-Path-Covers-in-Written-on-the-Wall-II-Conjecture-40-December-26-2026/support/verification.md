# Verification record for Induced Forests and Path Covers in Written on the Wall II, Conjecture 40

Version 1.0 (independently audited and tightened), 26 December 2026. [Paper](../article.pdf) · [Lean entry](../../../lean/ForestCover.lean) · [Lean modules](../../../lean/ForestCover/) · [Build and axiom output](lean.log) · [Finite calculations](experiment.log) · [Source inventory](inventory.tsv)

## Scope of the proof

`TOP_LINE_COMPLETE` covers all 35 numbered theorems, propositions, and lemmas stated in the manuscript (mapped 1-to-1 in Appendix A) and backed by 405 axiom-audited public lemmas and theorems across 37 proof modules in `lean/ForestCover/`.

Unconditional main results on finite connected simple graphs (with no upper bound on graph order $n$):

- **Theorem 1.1** (`ForestCover.forest_le_five`): $p(G) + b(G) + 1 \le 2f(G)$ unconditionally whenever $|V(G)| \ge 2$ and $f(G) \le 5$.
- **Theorem 1.2** (`ForestCover.near_equality_conjecture40`): if $p(G) \ge 2$ and $f(G) \le p(G) + 2$, then $b(G) \le p(G) + 3$ and $p(G) + b(G) + 1 \le 2f(G)$ (hence any failure satisfies $p(G) \ge 2$ and $f(G) \ge p(G) + 3$ via `ForestCover.failure_gap_three`).
- **Theorem 1.3** (`ForestCover.traceable_four_five`): every connected bipartite graph with bipartition sizes $4$ and $5$ and $f(G) \le 6$ has a Hamiltonian path (sharp at $f = 7$).
- **Theorem 4.6** (`ForestCover.hamiltonian_path_of_k44_forest_le_five`): any connected graph with $f(G) \le 5$ and disjoint independent four-sets $A, B$ has a Hamiltonian path (closing the $(2,8)$ tight case unconditionally via `cycle8_absorption`).
- **Propositions 4.7 & 4.8** (`ForestCover.two_path_obstruction_five`, `ForestCover.tight_six`): any $p = 2$ failure has $b = 2k, f = k+1$ with $k \ge 5$; at $f = 6$, any failure has $(p,b) \in \{(2,10),(3,9),(3,10)\}$.
- **Proposition 7.1** (`ForestCover.kkk_hamiltonian_of_indep_le`): unconditional traceability when $\alpha(G) \le k$ ($k \ge 1$) and $G$ contains an induced $K_{k,k}$.
- **Theorem 7.3** (`ForestCover.near_equality`): if $m = p(G) \ge 2$ and $f(G) \le m + 2$, the union of any two independent sets has size at most $m + 3$.

Explicit hypotheses and formal boundaries:

1. **Nontriviality**: $|V(G)| \ge 2$ follows *Formal Conjectures*, since $K_1$ has $p = b = f = 1$ and violates $p + b + 1 \le 2f$.
2. **Forest order five (closed unconditionally in `Closure.lean`)**: `ForestCover.forest_le_five` discharges all tight cases of `ForestCover.tight_five` (`(3,7)` and `(3,8)` via `ForestCover.near_equality_conjecture40`; `(2,8)` via `ForestCover.hamiltonian_path_of_k44_forest_le_five`, combining `k44_f_le_five_has_ham_cycle`, `exists_indep_pathCover_of_indep_le`, and `cycle8_absorption`). The earlier conditional reduction `ForestCoverBipartiteF5.forestCoverBipartite_of_forest_le_five_of_tight_cases` and the labelled-core certificates for $Q_3$, $K_{4,4}-P_3$ (exterior masks in $\mathcal{Q}$), $K_{4,4}-P_4$ (core degree $\ge 5$), and seven-vertex cores (explicit exterior-cover inputs) remain archived with their explicit hypotheses.
3. **Gap three**: `ForestCoverBipartiteK1D3Q2.r3_k1_d3_q2_no_extra_singleton` and `ForestCoverBipartiteK1D3Q1.r3_k1_d3_q1_s_sum_le_one` formalize the nine listed attachment configurations without claiming exhaustion of the $f \le p + 3$ range. General Conjecture 40 remains open.

## Source snapshot and proof map

Two distinct layers of evidence are kept strictly separate:

1. **Frozen upstream source snapshot** ([inventory.tsv](inventory.tsv), captured read-only on 26 December 2026 at `01:11:26 UTC`; no `README.md` was present in that workspace): 164 `.lean` files, 87,917 lines, 988 public theorem/lemma declarations, and zero forbidden proof-shortcut tokens (`sorry`, `admit`, `sorryAx`, `native_decide`, `axiom`, `opaque`, `unsafe`). Log matching recorded in `inventory.tsv` and [experiment.log](experiment.log):
   - `gb-pass`: 123 modules (56,587 lines, 572 public declarations, 543 audited axiom lines across 123 distinct SHA-256 pass logs), matching both Lean compile/axiom-whitelist PASS and static policy guard PASS; of these, 115 modules (50,899 lines, 463 declarations) print every public declaration.
   - `other`: 28 modules (21,733 lines, 336 public declarations, e.g. axiom-only `.ax` logs without full `gb-verify` wrapper lines).
   - `unresolved-axiom-name`: 6 modules (1,822 lines, 19 public declarations).
   - `unmatched`: 5 modules (4,747 lines, 28 public declarations).
   - `error`: 2 modules (3,028 lines, 33 public declarations), where older standalone logs hit identifier mismatches.
2. **Self-contained repository library** ([ForestCover.lean](../../../lean/ForestCover.lean) and 37 proof modules under `lean/ForestCover/`, 27,013 lines total, 405 public declarations audited by [AxiomAudit.lean](../../../lean/ForestCover/AxiomAudit.lean)): built from source in the shared Lake project under Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (with repaired `F4.lean` and `Reduction.lean`, and selective Mathlib imports replacing monolithic `import Mathlib`). During integration, `F5P3Close.lean` and `F5P4Close.lean` additionally imported `Mathlib.Data.Nat.Bitwise` and five `Nat.or_comm`/`Nat.or_left_comm` rewrite sites in `F5P3Close.lean` were replaced by bitwise `Nat.eq_of_testBit_eq` case splits. Every public declaration has zero `sorry`, zero `native_decide`, and depends only on `{propext, Classical.choice, Quot.sound}`.

| Source module | Lines | Public decls | Main role |
|---|---:|---:|---|
| [Base](../../../lean/ForestCover/Base.lean) | 12 | 0 | Shared Mathlib graph, Hall, and tactic imports |
| [Bounds](../../../lean/ForestCover/Bounds.lean) | 56 | 4 | Endpoint gap, small excess, `p = 2` obstruction, and `f = 5` tight pairs (Props. 2.3, 3.3, 4.1) |
| [Closure](../../../lean/ForestCover/Closure.lean) | 469 | 7 | Unconditional `f <= 5`, `f <= p + 2`, `4+4` path, `k >= 5` / `f = 6` bounds, and `K_{k,k}` wrapper (Thms. 1.1, 1.2, 4.6; Props. 4.7, 4.8, 7.1, 7.4) |
| [Cycle](../../../lean/ForestCover/Cycle.lean) | 107 | 1 | Uniform eight-cycle absorption theorem (Thm. 4.5) |
| [F4](../../../lean/ForestCover/F4.lean) | 1760 | 15 | Gallai--Milgram helper, `3+3` Hamiltonian path, unconditional `f <= 4` closure (Prop. 3.2, Lem. 2.2, 3.1) |
| [F5](../../../lean/ForestCover/F5.lean) | 1613 | 27 | Conditional `f = 5` reduction and exterior degree lower bounds (`Q_3`, `P_3`, `P_4`) |
| [F5B7](../../../lean/ForestCover/F5B7.lean) | 346 | 4 | Seven-vertex slot lower bounds and Hall tests for `K_{4,3}` and isolated-vertex cores |
| [F5B7Close](../../../lean/ForestCover/F5B7Close.lean) | 1415 | 23 | Seven-vertex absorption theorems producing `p <= 2` (Props. 5.2, 5.3) |
| [F5B8](../../../lean/ForestCover/F5B8.lean) | 1811 | 15 | Path gadgets and `Q_3` Hamiltonian-path certificate (Prop. 4.9) |
| [F5Closure](../../../lean/ForestCover/F5Closure.lean) | 1308 | 13 | Missing-edge dichotomy on `4+4` cores with no six-vertex forest (Lem. 4.2) |
| [F5Ext](../../../lean/ForestCover/F5Ext.lean) | 193 | 3 | Exterior path cover with pairwise nonadjacent starts (Lem. 2.1) |
| [F5K43](../../../lean/ForestCover/F5K43.lean) | 1552 | 10 | `4+3` core classification: spanning path, six-vertex forest, or isolated row (Lem. 5.1) |
| [F5K44All](../../../lean/ForestCover/F5K44All.lean) | 124 | 1 | All exterior vertices satisfy the `C_8` validity mask class `V` |
| [F5K44Close](../../../lean/ForestCover/F5K44Close.lean) | 448 | 3 | Two-vertex `(2,2)` mask containment and `H`-class forcing (Lem. 4.4) |
| [F5K44Hall](../../../lean/ForestCover/F5K44Hall.lean) | 570 | 7 | Mask trichotomy and exact Hall matching helpers on `C_8` |
| [F5K44HallClose](../../../lean/ForestCover/F5K44HallClose.lean) | 740 | 29 | Three finite `C_8` rules (`L_Q`, `L_H`, and `L_Q` three-position dichotomy) |
| [F5K44Ham](../../../lean/ForestCover/F5K44Ham.lean) | 288 | 1 | Hall matching assembly for `4+4` exterior path covers |
| [F5K44NoF6](../../../lean/ForestCover/F5K44NoF6.lean) | 327 | 3 | Two-vertex forest tests for nonadjacent and adjacent exterior pairs |
| [F5K44Valid](../../../lean/ForestCover/F5K44Valid.lean) | 222 | 3 | Exterior part-hitting and degree-two forest exclusions on `4+4` cores |
| [F5P3Close](../../../lean/ForestCover/F5P3Close.lean) | 1801 | 57 | Deleted-`P_3` core mask filter, finite slot checks, and certificate (Prop. 4.10) |
| [F5P4Close](../../../lean/ForestCover/F5P4Close.lean) | 1997 | 38 | Deleted-`P_4` core mask filter, finite slot checks, and certificate (Prop. 4.11) |
| [FourFive](../../../lean/ForestCover/FourFive.lean) | 75 | 1 | Unconditional traceability of connected `(4,5)`-bipartite graphs with `f <= 6` (Thm. 1.3) |
| [HalfClosure](../../../lean/ForestCover/HalfClosure.lean) | 308 | 7 | Forest-order-to-bipartite and `b <= f` half-closure helpers |
| [K1D3Q1](../../../lean/ForestCover/K1D3Q1.lean) | 236 | 11 | Nine Boolean attachment checks and `q = 1` local bound (Prop. 7.6) |
| [K1D3Q2](../../../lean/ForestCover/K1D3Q2.lean) | 184 | 11 | Nine Boolean attachment checks, `q = 2` bound, and seven-vertex forest lemma (Prop. 7.5, Lem. 7.7) |
| [K44F5HamCycle](../../../lean/ForestCover/K44F5HamCycle.lean) | 1019 | 3 | Hamiltonian cycle in `4+4` cores for `f <= 5` and leaf reduction for `4+5` (Lem. 4.3) |
| [K45HamFinal](../../../lean/ForestCover/K45HamFinal.lean) | 1784 | 20 | Matching repair with Hall complement and two-matching splice for `4+5` (Lem. 6.2, 6.3) |
| [KkkPath](../../../lean/ForestCover/KkkPath.lean) | 418 | 6 | Induced `K_{k,k}` core absorption with independent exterior ends (Prop. 7.1) |
| [R1Close](../../../lean/ForestCover/R1Close.lean) | 1135 | 8 | Near-equality bound on the union of two independent sets when `f <= m + 2` (Thm. 7.3) |
| [R1Reduction](../../../lean/ForestCover/R1Reduction.lean) | 1358 | 25 | Existence of a minimum cover with one nonsingleton path (Lem. 7.2) |
| [R1Struct](../../../lean/ForestCover/R1Struct.lean) | 649 | 10 | Consecutive common end-neighbour structure along the single long path |
| [R3Base](../../../lean/ForestCover/R3Base.lean) | 199 | 6 | Singleton/nonsingleton partition accounting for `f <= m + 3` |
| [Reduction](../../../lean/ForestCover/Reduction.lean) | 1143 | 18 | Star-forest bound, `p <= 1`, odd-`b`, and unconditional `f <= 3` closure (Prop. 2.4) |
| [StrongPairHall](../../../lean/ForestCover/StrongPairHall.lean) | 278 | 3 | Pair-neighbour Hall inequality `|{y in B : |N(y) inter S| >= 2}| >= |S|` (Lem. 2.5) |
| [UnbalDegTwo](../../../lean/ForestCover/UnbalDegTwo.lean) | 404 | 4 | Degree-two and Hall inequalities in unbalanced `f <= k + 2` bipartite graphs |
| [UnbalMatching](../../../lean/ForestCover/UnbalMatching.lean) | 394 | 4 | Delete-one-vertex and edge-extension matching properties for `4+5` cores |
| [UnbalStrongHall](../../../lean/ForestCover/UnbalStrongHall.lean) | 270 | 4 | Proper-subset Hall inequality in unbalanced bipartite graphs (Lem. 6.1) |
| **Total (37 proof modules)** | **27,013** | **405** | **All 35 numbered statements in Appendix A** |

## Reproduction

From the repository root with the pinned toolchain and Mathlib cache available, run:

```sh
(cd lean && lake build ForestCover && lake env lean ForestCover/AxiomAudit.lean)
python3 tools/verify.py --experiments --lean --forest-only
python3 tools/verify.py --git
(cd submission/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40 && sha256sum -c SHA256SUMS)
```

Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. `tools/verify.py --lean --forest-only` checks for forbidden proof shortcuts across `lean/ForestCover.lean` and all modules under `lean/ForestCover/`, confirms the 405-target exact match against `AxiomAudit.lean`, checks the 35-row theorem-to-declaration table in `build/source/main.tex` against all `\label` entries in order, runs `lake build ForestCover` and `AxiomAudit.lean`, and verifies that every printed axiom dependency is a subset of `{propext, Classical.choice, Quot.sound}`. See [lean.log](lean.log) for the full output.

Run `python3 experiment.py` from `support/` to reproduce [experiment.log](experiment.log). The script uses only the Python 3 standard library and checks: `inventory.tsv` counts and SHA-256 consistency; the `C_8` mask families `(36, 85, 37, 8, 129)` and minimum slot bounds on `16641`, `10965`, and `4773` pairs; `7225` cube pairs; local degree-five survivors `(61, 67, 49)`; deleted-`P_3` (`62` masks, `3844` ordered pairs) and deleted-`P_4` (`49` masks, `2401` ordered pairs) certificates; seven-vertex (`81` masks, `6561` pairs) and isolated-vertex (`44` masks, `1936` pairs) slot checks; all `4096` $4 \times 3$ incidence matrices (`[1695, 2190, 211]`); the nine attachment columns for `q = 1` and `q = 2`; the $K_1$ boundary ($p=b=f=1$, $3 > 2$), balanced $K_{k,k}$ sharpness for $k = 1, \dots, 5$, and the 9-vertex sharpness witness for Theorem 1.3 (connected $(4,5)$-bipartite, $f = 7$, no Hamiltonian path, $p = 2$). These finite checks are independent cross-checks and are not inputs to any Lean theorem.

## Prior work and search boundary

Literature checks on 26 December 2026 compared against primary conjecture lists, formalization registries, and public papers:

- **E. DeLaViña**, *Written on the Wall II: Conjectures of Graffiti.pc*, Conjecture 40 (announced 5 March 2004; 6 March 2004 comment on `p = 1`; [2026 compilation, p. 23](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=23)).
- **Google DeepMind Formal Conjectures**, [`WrittenOnTheWallII.GraphConjecture40.conjecture40`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean), establishing the nontriviality hypothesis $|V(G)| \ge 2$ and exact `sInf`/`sSup` definitions (`pathCoverNumber`, `largestInducedForestSize`, `largestInducedBipartiteSubgraphSize`) matching `lean/ForestCover/Bounds.lean`.
- **Thesis**, [problem and variant index](https://thsis.org/problems/written-on-the-wall-ii-graph-conjecture40), separating solved variants from the open general conjecture.
- **Y. Chen** (2026), *Formalized Results on Written on the Wall II, Erdős Problems 561 and 719, Tree Hitting-Time Asymmetry, and OEIS A217785 in Lean 4* ([`PALOMAR-2026-12-04-000016`, v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1), published 4 December 2026; bundle spans MSC `05C35`, `05C45`, `05C55`, `05C65`, `60J10`, `11C08`, `68V20`). Covers $b + 2 \le 2f$, traceable graphs, trees, unicyclic graphs, bipartite graphs with part sizes $s \le t$ and $p \le t - s + 1$, and all complete bipartite graphs $K_{m,n}$. Cited strictly as background and excluded from original claims.
- **C. Ozols** (August 2026), *The Graffiti.pc conjecture $f(G) \ge \lceil(p(G)+b(G)+1)/2\rceil$: an equivalent deficiency form, finite reductions, and computational verification* ([version 2](https://github.com/cozuya/wowii-conjecture-40/blob/main/paper/paper.tex); [version 1 Zenodo archive](https://doi.org/10.5281/zenodo.21778700)). Introduces the deficiency form $\ell + o \ge 2\tau + 1$, a conditional bipartite reduction, and exhaustive verification through order 11. In contrast, our proofs fix $f$ and leave graph order $n$ unrestricted, and Theorem 1.3 proves the stronger conclusion $p = 1$ on connected $(4,5)$-bipartite graphs with $f \le 6$ (where Conjecture 40 permits $p = 2$), while Theorem 1.1 closes $f \le 5$ unconditionally at arbitrary order.
- Classical inputs: **P. Hall** (1935), *On representatives of subsets*, J. London Math. Soc. **10**, 26–30; **T. Gallai and A. N. Milgram** (1960), *Verallgemeinerung eines graphentheoretischen Satzes von Rédei*, Acta Sci. Math. (Szeged) **21**, 181–186.

Paywalled databases and MathSciNet were not exhaustively covered; this review cannot establish priority beyond the public sources checked.

## Typesetting and distribution

Compile [the canonical source](../build/source/main.tex) with Tectonic to produce `article.pdf`. Both the repository PDF and the archived submission PDF carry the repository byline `Shaoxun Fang and AI Assistant` and are byte-identical (14 A4 pages, embedded fonts, zero warnings, zero undefined references, zero overfull/underfull boxes; SHA-256 `beef3c029939f74344e0e03fffa873a8b995891c21d4089938f528b9244143ac`). The [submission archive](../../../submission/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40/source.tar.gz) contains only `main.tex` with the human-author arXiv byline `Shaoxun Fang` and matching PDF author metadata, preserving the AI disclosure and identical mathematical text (compiling cleanly to 14 pages with identical body text). Check the [submission guide](../../../submission/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40/submission-guide.md) separately. No external submission or license selection has been made.
