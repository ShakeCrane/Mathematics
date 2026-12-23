# Quartile Bounds for Two-Domination and Rings of Regular Graphs

**Shaoxun Fang and AI Assistant**

Westlake University · 23 December 2026 · Version 1.0 · Family 007

This is an unreviewed repository preprint. It studies the exact rank `n/4` for connected simple graphs of order `n > 2` divisible by four. The paper leaves Conjecture 389a unresolved. There is no arXiv or alphaXiv record associated with this release.

## Results

* A cyclic switch preserves the degree list and loses at most one unit of two-domination per block. Theorem 1.1 identifies the upper limiting density in connected regular graphs with a supremum of finite ratios. It proves that the conjecture would imply a sum bound over degrees 3 through `4q−6` for every `q ≥ 4`.
* Theorem 1.2 proves the proposed inequality for `q ≤ 2`, for `q = 3` off a single parameter tuple, for `q ≥ 19`, and for `q = 18` with at least one vertex of degree at most two. Any failure with exactly two such vertices has order at most 620. At `q = 17` it requires order 128, two leaves and large support degrees.
* The comparison in Table 2 uses the Bujtás–Jaskó Table 1 decimals and optimized one-sample Bernoulli expectations. Their sums exceed the target precisely on `q = 5, 6, 7, 8` (dropping below `9` at `q = 9`). Cyclic rings of `K_4` and `K_{4,4}` show that the first two entries `c*_conn(3) = c*_conn(4) = 1/2` are exact; for `d >= 5` Table 2 gives no lower bound for the extremal sum.

## Evidence and files

[Article](article.pdf) · [Authoritative TeX](build/source/main.tex) · [BibTeX](citation.bib) · [Submission guide](../../submission/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs/submission-guide.md)

[Lean entry](../../lean/QuartileTwoDomination.lean) · [Audit](../../lean/QuartileTwoDomination/AxiomAudit.lean) · [Build and axiom log](support/lean.log) · [Experiment](support/experiment.py) · [Output](support/experiment.log) · [Proof map, references and limitations](support/verification.md)

Both main theorems have status `TOP_LINE_COMPLETE` in Lean 4.36.0. This includes the conditional implication with its hypothesis explicit. The numerical comparison and the circulant example use exact Python computations. The Lean proofs use rational sampling parameters. The manuscript also explains the expectation for real parameters.

The two archived PDFs carry the repository byline. The arXiv source archive changes the byline and PDF author metadata to Shaoxun Fang, retaining the AI disclosure. Use the [source archive](../../submission/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs/source.tar.gz) for submission after human review.
