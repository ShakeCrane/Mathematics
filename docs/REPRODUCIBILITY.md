# Reproducibility

The repository includes source files, supporting computations, and auxiliary Lean declarations. The checks below verify archived bytes and reproduce selected computations; they do not replace a mathematical proof or independent peer review.

## Requirements

- Python 3.10 or later
- Git
- Elan and the pinned Lean toolchain for Lean checks
- An internet connection and sufficient disk space to download Mathlib on a fresh machine

## Integrity and experiment checks

Run from the repository root:

```sh
python tools/verify.py
python tools/verify.py --git
python tools/verify.py --experiments
```

The checksum manifest is stored at `tools/SHA256SUMS`. The default check compares working-tree file bytes with that manifest. The `--git` option checks committed blobs at `HEAD`, avoiding line-ending changes introduced by local Git configuration. Both modes also run `tools/verify_publications.py`, which cross-checks the seven alphaXiv IDs, version numbers, public-preprint status, and citation keys between `docs/publications.json`, `docs/PUBLICATIONS.md`, and `docs/PUBLICATIONS.bib`. The registry checker validates metadata consistency and pinned-hash structure; it does not download remote artifacts or rerun Lean proofs.

The experiment option discovers Python scripts under `preprints/*/support/`. The scripts use the Python standard library. Finite exact-count checks can validate enumerated cases, but they do not establish an asymptotic formula or its error term.

## Lean checks

The Lean toolchain, Mathlib revision, and transitive dependency revisions are pinned under `lean/`. Do not run `lake update` when reproducing this snapshot.

```sh
cd lean
lake --version
lake exe cache get
cd ..
python tools/verify.py --lean
```

The checker compiles each auxiliary Lean file independently and checks its printed axiom declarations. It also checks CriticalScaleSquareEnergy, PureKleeneFrege, QuartileTwoDomination, ForestCover and RedBValuationLoad. To check Family 006 alone, run `python3 support/experiment.py --lean` from its manuscript directory. The five-paper goldbach-proof-society release branch is a separate snapshot and is not part of this main-branch build; its Lean declarations and verification records are linked from [PUBLICATIONS.md](PUBLICATIONS.md). A clean remote installation has not been tested.

## PDF sources

For manuscripts with archived PDFs, the corresponding `article.pdf` is stored beside the manuscript's LaTeX source directory. For Family 006 run `tectonic -X compile build/source/main.tex --outdir .` in its manuscript directory and rename main.pdf to article.pdf. PDF rendering is not mathematical verification.

## Family 007

The [two-domination verification record](../preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026/support/verification.md) maps all three main theorems (v2.0: 35 modules, 297 audited declarations) to their Lean declarations. Run the following commands at the repository root to reproduce the focused checks.

```sh
(cd lean && lake build && lake env lean QuartileTwoDomination/AxiomAudit.lean)
(cd preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026/support && python3 experiment.py)
(cd submission/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs && sha256sum -c SHA256SUMS)
```

The [submission guide](../submission/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs/submission-guide.md) describes the arXiv-specific byline. Both archived PDFs are the repository edition. The TeX archive contains the human-author edition and keeps the AI disclosure. The seven public alphaXiv records are unchanged.

## Family 008

The [verification record](../preprints/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40-December-26-2026/support/verification.md) describes the source inventory, axiom checks and finite tests. Run these commands from the repository root.

```sh
python3 tools/verify.py --experiments --lean --forest-only
(cd submission/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40 && sha256sum -c SHA256SUMS)
```

The [guide](../submission/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40/submission-guide.md) documents the byline change in the arXiv source archive. The repository PDF and the PDF copy in the submission folder use the same author line.

## Family 009

The [verification record](../preprints/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three-December-26-2026/support/verification.md) separates the four-square theorem from the counting and host assumptions. The repository check with `--lean` validates the declaration inventory, appendix mapping and axiom reports. For the focused checks run the following from the root.

```sh
(cd lean && lake build RedBValuationLoad && lake env lean RedBValuationLoad/AxiomAudit.lean)
python3 preprints/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three-December-26-2026/support/experiment.py
(cd submission/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three && sha256sum -c SHA256SUMS)
```

The [submission guide](../submission/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three/submission-guide.md) explains the two author fields in the upload source. Both PDF copies use the repository byline.
