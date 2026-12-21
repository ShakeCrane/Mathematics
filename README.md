# Mathematics

An AI-assisted mathematical research collection by Shaoxun Fang and AI Assistant.

The main branch contains eight manuscript records across six result families. Two manuscripts are publicly available as alphaXiv preprints: *Sharp Window Variance* (Family 002) and *Critical-Scale Additive Energy of Short Intervals of Squares* (Family 004). Family 004 has 100% of its theorems, lemmas, and propositions formally verified in Lean 4 (lean/CriticalScaleSquareEnergy/, zero sorry, standard axioms only). Family 006 has a Lean library covering the stated proof budgets and soundness. Five other entries are auxiliary files. The separate goldbach-proof-society release branch contains five additional community-authored alphaXiv preprints. The [consolidated publications index](docs/PUBLICATIONS.md) links all seven public preprints to their source and Lean records. No claim to have proved the binary Goldbach conjecture is made.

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
- [Reproducibility](docs/REPRODUCIBILITY.md)

Cite a specific manuscript and version using the citation information in its directory. Repository-level citation metadata is provided in [CITATION.cff](CITATION.cff).
