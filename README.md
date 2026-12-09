# Mathematics (`goldbach-proof-society` branch)

An AI-assisted mathematical research collection by Shaoxun Fang and AI Assistant.

This branch archives five standalone, publication-ready preprints across five distinct result families—authored collectively by **Goldbach-proof-society** following the community attribution norms of the open [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) repository (Apache-2.0)—strictly filtered to exclude results already covered on `main` (`ShakeCrane/Mathematics`) or by external published papers, preprints, and upstream repositories. **All five manuscripts have their top-line theorems fully formalized and kernel-verified in Lean 4.36.0 (`top_line_formalized: 5`, 12 `.lean` files, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only), and each includes a complete release package under `submission/`.** No claim to have proved the binary Goldbach conjecture, the log-rank conjecture, the $abc$ conjecture, or the nonexistence of odd perfect numbers is made. Licensing follows the repository's dual-license notice ([LICENSE](LICENSE): [Apache-2.0](LICENSE-APACHE) for code/Lean proofs and [CC BY 4.0](LICENSE-CC-BY-4.0) for original exposition), with community-derived content from `CGandGameEngineLearner/goldbach-proofs` governed by Clause 3 of `LICENSE` and the branch [NOTICE](NOTICE).

All agents and contributors must read [AGENTS.md](AGENTS.md) before working in this repository.

## Browse

- [Governance guidelines](AGENTS.md)
- [Manuscript catalogue](docs/MANUSCRIPTS.md)
- [Manuscripts and supporting evidence](preprints/)
- [Submission release packages](submission/)
- [Verified Lean 4 proof library](lean/README.md)
- [Reproducibility](docs/REPRODUCIBILITY.md)

Cite a specific manuscript and version using the citation information in its directory. Repository-level citation metadata is provided in [CITATION.cff](CITATION.cff).
