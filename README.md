# Mathematics-Goldbach

A community-authored, machine-verified mathematical preprint collection by **Goldbach-proof-society**, following the community attribution norms of the open [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) repository (Apache-2.0).

This repository contains five publication-ready preprints across five distinct result families—each strictly filtered to exclude results already covered by `ShakeCrane/Mathematics` or by external published papers, preprints, and upstream repositories. **All five manuscripts have their top-line theorems fully formalized and kernel-verified in Lean 4.36.0 (`top_line_formalized: 5`, 12 `.lean` files, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only), and each includes a complete release package under `submission/`.** No claim to have proved the binary Goldbach conjecture, the log-rank conjecture, the $abc$ conjecture, or the nonexistence of odd perfect numbers is made. The repository has no blanket license.

## Browse

- [Governance guidelines](AGENTS.md)
- [Manuscript catalogue](docs/MANUSCRIPTS.md)
- [Manuscripts and supporting evidence](preprints/)
- [Submission release packages](submission/)
- [Verified Lean 4 proof library](lean/README.md)
- [Reproducibility](docs/REPRODUCIBILITY.md)

Cite a specific manuscript and version using the citation information in its directory. Repository-level citation metadata is provided in [CITATION.cff](CITATION.cff).
