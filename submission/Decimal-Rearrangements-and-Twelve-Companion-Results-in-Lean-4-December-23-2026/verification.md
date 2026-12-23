# Verification, attribution and reproducibility

**Decimal Rearrangements and Twelve Companion Results in Lean 4** · 23 December 2026 · [paper](article.pdf) · [LaTeX](../../preprints/Decimal-Rearrangements-and-Twelve-Companion-Results-in-Lean-4-December-23-2026/build/source/main.tex) · [Lean entry](../../lean/Conjectures/CenterManuscripts.lean)

This is an exposition with a worked construction and a checked correspondence between statements and proofs. Its scope is the two named theorems and eleven propositions in §6. The lemmas inside §2 explain the proof of Theorem 2.1. Counts in the experiments, attribution and comparisons of different problems are not additional formalized results.

## What was compared

1. For each task we matched the submitted Lean file against its stored SHA-256, the submission record and the kernel replay result. Each receipt reports `[LECK] ACCEPTED` for the fully qualified declaration and lists `propext`, `Classical.choice` and `Quot.sound`. The table records the UTC finish time on 23 December 2026 and the duration reported in seconds. It is a transcription, not a signed attestation. Private receipts and account identifiers are not redistributed.
2. The links below point to the [Goldbach Proofs](https://doi.org/10.5281/zenodo.25247742) task, its specified upstream source and a revision of the open [proof catalogue](https://github.com/CGandGameEngineLearner/goldbach-proofs). The project DOI identifies the collection, not the particular files. We compared the public type with the accepted source and checked the catalogue bytes against the [verified import index](https://www.goldbach.tech/verified-imports.json) on the date above. Live task pages and the index may change.
3. All thirteen proof files are byte-for-byte copies of the accepted local workspace submissions. Twelve coincide with published files in `CGandGameEngineLearner/goldbach-proofs` and `verified-imports.json`; the local tracking SQLite database (`research.sqlite3`) indexes other `center-manuscripts` attempts and does not contain rows for these thirteen tasks. For `MordellModelSearch`, kernel acceptance was followed by `superseded` with no publication revision for this submission. The public proof has a different digest for the same proposition. The link in that row is a comparison snapshot only. The task values total 2,605 (2,214 for the twelve matching published files plus 391 for the remaining task); they measure neither awarded points nor mathematical novelty.

## Statement and receipt map

Each declaration has prefix `Conjectures.CenterManuscripts.`. The first column numbers the paper, the second links the local file. Each task link includes its full public identifier. The final column links the published file or the comparison snapshot, abbreviated by Git revision. Every row has verdict `ACCEPTED`.

| Paper | Declaration | Task | Value | UTC | Seconds | Source named by task | Catalogue comparison |
|---|---|---|---:|---|---:|---|---|
| Thm. 2.1 | [FractionClassification](../../lean/Conjectures/CenterManuscripts/FractionClassification.lean) | [L-center-manuscripts-fraction-classification](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-fraction-classification) | 413 | 09:58:16 | 10.42 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/blob/846b13f23c0eaf4ed5303e6f6726056718a91dfd/Rearranging%20the%20digits%20of%20a%20fraction/Lean/Main.lean) | [9a620bd447](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9a620bd4472744ebd6c307c2586b691804be8c0d/lean/Conjectures/CenterManuscripts/FractionClassification.lean), same |
| Prop. 2.5 | [PyramidNeighbourParity](../../lean/Conjectures/CenterManuscripts/PyramidNeighbourParity.lean) | [L-center-manuscripts-pyramid-neighbour-parity](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-pyramid-neighbour-parity) | 43 | 08:58:56 | 9.36 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/blob/846b13f23c0eaf4ed5303e6f6726056718a91dfd/Counting%20prime%20pyramids/Lean/Main.lean) | [9da35687d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9da35687d36043a9c01d6764925e21042dcde5ec/lean/Conjectures/CenterManuscripts/PyramidNeighbourParity.lean), same |
| Prop. 3.1 | [BookCommonNeighbours](../../lean/Conjectures/CenterManuscripts/BookCommonNeighbours.lean) | [L-center-manuscripts-book-common-neighbours](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-book-common-neighbours) | 144 | 09:02:16 | 8.80 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/blob/846b13f23c0eaf4ed5303e6f6726056718a91dfd/Embedding%20finite%20graphs%20in%20the%20real%20line%20at%20the%20critical%20distance/Lean/Main.lean) | [9da35687d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9da35687d36043a9c01d6764925e21042dcde5ec/lean/Conjectures/CenterManuscripts/BookCommonNeighbours.lean), same |
| Thm. 3.2 | [BookCriticalFailure](../../lean/Conjectures/CenterManuscripts/BookCriticalFailure.lean) | [L-center-manuscripts-book-critical-failure](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-book-critical-failure) | 144 | 09:02:53 | 9.25 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/blob/846b13f23c0eaf4ed5303e6f6726056718a91dfd/Embedding%20finite%20graphs%20in%20the%20real%20line%20at%20the%20critical%20distance/Lean/Main.lean) | [9da35687d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9da35687d36043a9c01d6764925e21042dcde5ec/lean/Conjectures/CenterManuscripts/BookCriticalFailure.lean), same |
| Prop. 3.3 | [CriticalNumeratorBound](../../lean/Conjectures/CenterManuscripts/CriticalNumeratorBound.lean) | [L-center-manuscripts-critical-numerator-bound](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-critical-numerator-bound) | 144 | 09:01:03 | 8.82 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/blob/846b13f23c0eaf4ed5303e6f6726056718a91dfd/Embedding%20finite%20graphs%20in%20the%20real%20line%20at%20the%20critical%20distance/Lean/Main.lean) | [9da35687d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9da35687d36043a9c01d6764925e21042dcde5ec/lean/Conjectures/CenterManuscripts/CriticalNumeratorBound.lean), same |
| Prop. 3.4 | [DistanceJoinColors](../../lean/Conjectures/CenterManuscripts/DistanceJoinColors.lean) | [L-center-manuscripts-distance-join-colors](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-distance-join-colors) | 143 | 09:02:01 | 8.79 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/blob/846b13f23c0eaf4ed5303e6f6726056718a91dfd/Large%20distances%20on%20the%20vertices%20of%20a%20convex%20polytope/Lean/Main.lean) | [9da35687d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9da35687d36043a9c01d6764925e21042dcde5ec/lean/Conjectures/CenterManuscripts/DistanceJoinColors.lean), same |
| Prop. 3.5 | [LargestDistinctUnique](../../lean/Conjectures/CenterManuscripts/LargestDistinctUnique.lean) | [L-center-manuscripts-largest-distinct-unique](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-largest-distinct-unique) | 141 | 08:56:21 | 5.25 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/blob/846b13f23c0eaf4ed5303e6f6726056718a91dfd/Large%20distances%20on%20the%20vertices%20of%20a%20convex%20polytope/Lean/Main.lean) | [9da35687d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9da35687d36043a9c01d6764925e21042dcde5ec/lean/Conjectures/CenterManuscripts/LargestDistinctUnique.lean), same |
| Prop. 4.1 | [TreeParityFraction](../../lean/Conjectures/CenterManuscripts/TreeParityFraction.lean) | [L-center-manuscripts-tree-parity-fraction](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-tree-parity-fraction) | 142 | 08:59:21 | 8.95 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/blob/846b13f23c0eaf4ed5303e6f6726056718a91dfd/The%20parity%20of%20the%20diameter%20of%20unlabelled%20trees/Lean/Main.lean) | [9da35687d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9da35687d36043a9c01d6764925e21042dcde5ec/lean/Conjectures/CenterManuscripts/TreeParityFraction.lean), same |
| Prop. 4.2 | [TreeResidualTestBound](../../lean/Conjectures/CenterManuscripts/TreeResidualTestBound.lean) | [L-center-manuscripts-tree-residual-test-bound](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-tree-residual-test-bound) | 143 | 09:00:42 | 5.16 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/blob/846b13f23c0eaf4ed5303e6f6726056718a91dfd/The%20parity%20of%20the%20diameter%20of%20unlabelled%20trees/Lean/Main.lean) | [9da35687d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9da35687d36043a9c01d6764925e21042dcde5ec/lean/Conjectures/CenterManuscripts/TreeResidualTestBound.lean), same |
| Prop. 4.3 | [TreeConditionalTest](../../lean/Conjectures/CenterManuscripts/TreeConditionalTest.lean) | [L-center-manuscripts-tree-conditional-test](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-tree-conditional-test) | 142 | 08:59:07 | 9.03 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/blob/846b13f23c0eaf4ed5303e6f6726056718a91dfd/The%20parity%20of%20the%20diameter%20of%20unlabelled%20trees/Lean/Main.lean) | [9da35687d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9da35687d36043a9c01d6764925e21042dcde5ec/lean/Conjectures/CenterManuscripts/TreeConditionalTest.lean), same |
| Prop. 4.4 | [GlobalCellMass](../../lean/Conjectures/CenterManuscripts/GlobalCellMass.lean) | [L-center-manuscripts-global-cell-mass](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-global-cell-mass) | 144 | 08:55:16 | 5.13 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/1-plus-2/blob/75ae2d9415e1b3479328a7c26cc2467e7490e041/section4-completed-sources-20261207/baseline-numeric-project/lean/Section4/Final.lean) | [9da35687d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9da35687d36043a9c01d6764925e21042dcde5ec/lean/Conjectures/CenterManuscripts/GlobalCellMass.lean), same |
| Prop. 5.1 | [EliminationTransverse](../../lean/Conjectures/CenterManuscripts/EliminationTransverse.lean) | [L-center-manuscripts-elimination-transverse](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-elimination-transverse) | 471 | 10:33:08 | 5.12 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/deciding-rational-points-on-plane-curves/blob/6a1c1f1dbf69c4b209b966d2b3084c17f9f03487/tex/geometry.tex) | [a12250ac9e](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a12250ac9eb0dc753a22e7b42d86f2ef98c1aa64/lean/Conjectures/CenterManuscripts/EliminationTransverse.lean), same |
| Prop. 5.2 | [MordellModelSearch](../../lean/Conjectures/CenterManuscripts/MordellModelSearch.lean) | [L-center-manuscripts-mordell-model-search](https://www.goldbach.tech/problems/center-manuscripts/api/task?lemma=L-center-manuscripts-mordell-model-search) | 391 | 10:23:18 | 5.36 | [upstream](https://github.com/GFRIEND-Eunha-Yuju/deciding-rational-points-on-plane-curves/blob/6a1c1f1dbf69c4b209b966d2b3084c17f9f03487/tex/decision.tex) | [a04412b9d3](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a04412b9d39b5b2a0dea5e4824af175fec19684b/lean/Conjectures/CenterManuscripts/MordellModelSearch.lean), different; snapshot only |

<details>
<summary>Frozen task and proof SHA-256 values</summary>

The type digest uses the UTF-8 bytes of the decoded JSON `statement`, with no extra newline. Proof digests use the raw Lean file. The public digest is listed separately only when different.

```text
FractionClassification
  type    723d98561df2199b67d7a4905f718669724d8774e09320bd0f0d6426fd1ebb56
  proof   a9dbfa39e0704ed9a2051f79844ef5f65e8d486c18ec9922d22aad3e3546a789
PyramidNeighbourParity
  type    5d8b8c1f6ae8625797ab111e38c55f377c5b3a43c0383b2431d9e7d836c495e9
  proof   55f33d384fba180d14ea318747bc111073e03d7cd9b4dc780ace595bad356828
BookCommonNeighbours
  type    dc313e67af91afdb3e3bab6eb3526e540f3a54e94218b790e992ef5da495242b
  proof   388a9d2d5ba3c737941a4f9b0d6334352bb81bc1fac542a58fbd13c212ee6a99
BookCriticalFailure
  type    5ee4f94b56302f853bacce4084a7cbf10765affd4a1ca4d6e07b88a9c95d0a0a
  proof   64ea8805b2184dd9504f9384dcab8cf80a2360d5c9061db82968d2f36de205c2
CriticalNumeratorBound
  type    2145f222663bfbbdc15dec159b4a04dce4169c956e9ae733727f6afe1830c6bc
  proof   6c000fa296159f78938a3c72e1df4e366a0fe60acd58866faa0b6b5663a4e385
DistanceJoinColors
  type    2912c29e5435f269e0680d2bc2607c34e517fc1751b820e7d8c752baa2e38df9
  proof   daa7a4da67bfca135edc28e0ccca1b73f9343e1509c5c5e5edf4ce689418a793
LargestDistinctUnique
  type    3fbeaed1ca7db15e4fe07e4255ce2548ba7bca3e9a1fb527dfbdcf6bf17b32f8
  proof   d7fad45472ffb7f70ec29d745b37c4e2df72d2b45f8c39a9651cc3b763c24c71
TreeParityFraction
  type    862dec498262bba4f9c6b2c567d20c2602b5bdc714ac9e6e3d226b0e6e5daac0
  proof   ad5f6da68d356f293a8f81b383176ab1c0a7633b5e0eb106f82d3d8321916efa
TreeResidualTestBound
  type    183e79d543ac5a21e6ddda50a3958fd8d4b58fd784f7061e514483a8a5eb8e30
  proof   f184c6d7edfda1dc1cb0c0a262acb55d6a53bb3d0b57a2ebe51d24825382fea7
TreeConditionalTest
  type    1c54fd3d1e48413f2c16bd8c0d0691e2951950d7146b7956bfcb476e880d6454
  proof   c923b72b476e95e866e3fb08f64b3bd3610cdb4934d5f1d28aa38129a1ba0c14
GlobalCellMass
  type    28ab946122373cef294fc5cbb577e9d9d55c745fd0a66790626b4eb0d336e8f0
  proof   36cc0f982c44b7d0e39e5fca1147b8dc552d817ae6d47c8bdbbc4ed4d5eab79d
EliminationTransverse
  type    5de8f62552a1890bbc0d2e0c048f5ab10b9c667c7f22496cbf7966511756b174
  proof   36ecf51b2b6bed11946939f3637891669102f448b77eaa06b3bde33df1d9e12c
MordellModelSearch
  type    72a4830d78c43ec4adb64453505bc745b4a5ce875cac59d1e85b3b282a026870
  proof   71efd15295b6d36ca4d7e462edcebf99a2e79ab9cc54c52a97d585a8594dc35e
  public  3fa8f1ee70910098ce6f2e650934c39e8d62c3fe49b6f3ebcdfae6083b99b560
```

</details>

## Prior work and contribution

We read the Crux issues, the graph paper (including its [preprint](https://arxiv.org/abs/1001.0330)), the cited manuscripts and their relevant source trees, and the platform records. The search used the problem number and authors, digit rearrangement and terminating quotients, graph drawing and dilation parameters, and the titles and source links returned for these tasks. We checked publication details against the originals and used the DOI record for the graph article. This is a targeted comparison. It does not cover every language, private draft, subscription index or subsequent revision. No priority inference is made from a missing search result.

| Paper | Closest sources and overlap | What the article does |
|---|---|---|
| 2.1 | [Janous, problem 1575](https://cms.math.ca/wp-content/uploads/crux-pdfs/Crux_v16n08_Oct.pdf#page=19); [Israel, Solution I](https://cms.math.ca/wp-content/uploads/crux-pdfs/Crux_v17n09_Nov.pdf#page=30) gives families for 2 and 5, a congruence obstruction and a conjecture concerning odd powers; [Holt](https://arxiv.org/abs/2505.11414), *Integers* 25 (2025), #A111, Thm. 7 uses Eulerian circuits on digit multigraphs for permutiples. Neroli, *Rearranging the digits of a fraction*, Thm. 3.1 and Lemmas 2.1–2.2, gives the criterion and long-division argument. | Explains why one can cancel digit defects and how the carry identities give sufficiency (explicitly completing the Hierholzer/cyclic-rotation step and single-solution equivalence under $m/n\ge 1$). Instantiates the blocks in Neroli's Fig. 1 for $n=24$ ($L=10$ sharp) and locates the minimal unstructured solution $25011/24=1042.125$. The criterion and method are Neroli's. |
| 2.5 | R. K. Guy, *Prime pyramids*, *Crux Math.* 19 (1993), no. 4, 97–99 (Kenney's problem); Neroli, *Counting prime pyramids*. | Isolates the opposite-parity obstruction for adjacent entries in a row permutation of $\{1,\dots,N\}$ with prime adjacent sums. It does not count pyramids. |
| 3.1–3.3 | [Eggleton, Erdős and Skilton](https://doi.org/10.1016/0095-8956(85)90039-5), *J. Combin. Theory Ser. B* 39 (1985), 86–100 (p. 91 conjecture); Neroli's critical-distance manuscript, Thm. 1, treats rationality of the endpoint and the minimum order for general critical distances; [Milanič, Pisanski and Žitnik](https://doi.org/10.1007/s00605-013-0482-5), Thm. 11(i), allow nonadjacent vertices to coincide in the line dilation model. | Works out the three-page book at 2 with injectivity on all vertices and explains the reduced-numerator inequality. The distance restriction applies only to edges. Neither the general minimum nor the full classification follows from these three statements alone. |
| 3.4–3.5 | [Erdős, Lovász and Vesztergombi](https://doi.org/10.1007/BF02187746), *Discrete Comput. Geom.* 4 (1989), 541–549; Neroli's large-distances manuscript. | Separates the color count for a join from uniqueness of a top set of distinct values. No geometric realization or existence of a top set is asserted. |
| 4.1–4.3 | [Otter](https://doi.org/10.2307/1969046), *Ann. of Math.* 49 (1948), 583–599; Neroli's diameter-parity manuscript. | Separates the ratio limit, a finite signed test bound and recovery of two conditional limits (noting that boundedness of $p_n$ suffices algebraically). Counting estimates and probabilistic hypotheses must come from elsewhere. |
| 4.4 | [Our Proof Project, Li and Shen](https://doi.org/10.5281/zenodo.24603388), Section 4; the linked source uses `UniformAnalyticBounds`. | Proves the final real inequality conditional on the bounds, not the analytic estimates or a Goldbach conjecture. |
| 5.1–5.2 | Zhu, *Hilbert's Tenth Problem in Two Variables over the Rationals*, v7.2, §§2.1 and 4.2 (see the two TeX links above). | Gives a degree argument over the rationals and a partial recursive least-witness search under a promise. No effectiveness of the promise or decision procedure for rational points follows. |

**Attribution of proof text.** The Goldbach Proofs Contributors maintain the [Apache-2.0 catalogue](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/9a620bd4472744ebd6c307c2586b691804be8c0d). The platform is the source of the tasks and the distribution reference for the matching submissions. See the [participation instructions](https://www.goldbach.tech/join.txt). The mathematical and formal sources linked above have their own authors. In particular, `FractionClassification.lean` incorporates approximately 96.5% (658/682 non-import lines) of Ziyu Neroli's [eleven-file Lean development](https://github.com/GFRIEND-Eunha-Yuju/Some-conjectures/tree/846b13f23c0eaf4ed5303e6f6726056718a91dfd/Rearranging%20the%20digits%20of%20a%20fraction/Lean), combined into one file. Compare the long-division graph, inverse, quotient and sufficiency proofs. This is not an independent formalization of Neroli's theorem. As of 23 December 2026, `GFRIEND-Eunha-Yuju/Some-conjectures` contains no explicit `LICENSE` file; the Goldbach Proofs Apache-2.0 catalogue record does not independently establish an upstream license grant for Neroli's separate repository. Pursuant to Section 3 of the root [LICENSE](../../../LICENSE), the local [NOTICE](../../lean/Conjectures/CenterManuscripts/NOTICE) governs third-party provenance in `lean/Conjectures/CenterManuscripts/`. No ownership of the source manuscripts or upstream proofs is claimed.

## Lean boundary and replay

- The [toolchain](../../lean/lean-toolchain) is Lean 4.36.0. [Lake](../../lean/lakefile.lean) pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; the [manifest](../../lean/lake-manifest.json) pins its dependencies. Each proof imports Mathlib directly. No proof needs the database, a remote platform, an experiment, a manuscript, or an unproved result from another submission. The article reuses the common-neighbour argument conceptually; the book proof supplies its own.
- The [type checks](../../lean/Conjectures/CenterManuscripts/StatementCheck.lean) apply each declaration to its public target as an `example` with no intermediate proof. The public spelling `n%3` differs only by spaces from `n % 3` in the classification source. Together with inspection of the hypotheses, these checks address fidelity to the tasks. They do not mechanically check the prose.
- The [axiom audit](../../lean/Conjectures/CenterManuscripts/AxiomAudit.lean) prints dependencies of each top-level result, including dependencies via private lemmas. The [transcript](../../preprints/Decimal-Rearrangements-and-Twelve-Companion-Results-in-Lean-4-December-23-2026/support/lean.log) records a clean `Conjectures.CenterManuscripts` build, frozen-type check, `#print axioms` audit, and `python3 tools/verify.py --lean` run. The unmodified accepted proof files emit nonfatal Lean 4.36.0 warnings: `module` import notices across files, deprecated `push_neg` in `LargestDistinctUnique.lean` and `EliminationTransverse.lean`, deprecated `if_pos`/`if_neg` and unused simp/tactic hints in `FractionClassification.lean`, and `constructor`/unreachable-tactic hints in `BookCriticalFailure.lean`. The proof files were intentionally left byte-identical to the accepted submissions rather than edited to silence warnings.

From a fresh checkout with the pinned toolchain, run the following (the cache fetch can be omitted if Mathlib is already built). Do not run `lake update`.

```sh
cd lean
lake exe cache get
lake build Conjectures.CenterManuscripts
lake env lean Conjectures/CenterManuscripts/StatementCheck.lean
lake env lean Conjectures/CenterManuscripts/AxiomAudit.lean
cd ..
python3 tools/verify.py --lean
```

The verifier checks the set of imported declarations, rejects proof placeholders, checks the thirteen target assignments and compares the audited names and axiom lists with the expected sets. It uses the local Lean toolchain; this is not a new run of the platform's Leck service. The statement and proof digests above allow an independent comparison without relying on rankings or the article's table.

## Numerical checks and typesetting

From this support directory run `python3 experiment.py` and compare with [the recorded output](../../preprints/Decimal-Rearrangements-and-Twelve-Companion-Results-in-Lean-4-December-23-2026/support/experiment.log) (CPython 3.12.3; the version in the first line can vary). The [script](../../preprints/Decimal-Rearrangements-and-Twelve-Companion-Results-in-Lean-4-December-23-2026/support/experiment.py) uses only the standard library, with integer or rational arithmetic. A failed check raises an exception.

- The box `1 ≤ n ≤ 99, n ≤ m ≤ 10000` only finds 2, 32 and 72 as denominators, and a separate sub-unit check confirms zero leading-`0.` solutions with `m < n` for `2 ≤ n ≤ 99`. Extending the search for `n = 24` certifies that the smallest solution is `25011 / 24 = 1042.125`. For the two-block certificate `z = 44039625`, padding `L = 9` fails by carry overflow (`24z = 1056951000 >= 10^9`), while `L = 10..40` verify all ten digit counts, lengths and integer equality (`L = 10` gives `2410569510003 / 24 = 100440396250.125`). A separate graph check runs over denominators 2 through 99.
- The finite grid for common neighbours, ten instances of the book construction, 156 cases attaining the residual bound and 100 instances of the mixture identities test boundary behavior. They cannot establish the universal statements or prove limits.

From the preprint directory run `tectonic -X compile build/source/main.tex --outdir .`. The resulting `main.pdf` is the reading edition. Tectonic 0.17.0 compiled both this source and a fresh extraction of the [submission archive](source.zip) to ten A4 pages with zero TeX warnings, embedded fonts and resolved references (16 bibliography entries). All rendered pages and external links were checked. The archived [reading PDF](article.pdf) matches the preprint byte for byte. The [submission guide](submission-guide.md) documents the collective `Goldbach-proof-society` byline, upstream attribution, AI disclosure, and licensing checklist. PDF build metadata and installed TeX bundles may affect the bytes of subsequent builds.
