# Mathematics

This repository contains AI-assisted mathematical manuscripts, reproducible verification artifacts, and pre-submission materials, credited to Shaoxun Fang and AI Assistant. Its catalogue is organized after [OpenAI/math](https://github.com/openai/math), but the repository is independent of OpenAI and Goldbach.tech.

**Research archive; not peer reviewed.** Version 0.3.2 records six manuscript candidates across five result families. The Goldbach singular-series window-variance manuscript is publicly posted on [alphaXiv](https://www.alphaxiv.org/pdf/2612.multiplicative-singular-series-window-variance), but that posting is not peer-reviewed acceptance. The other five manuscripts are research notes or unreviewed candidates. None of the six top-line theorems is fully formalized in Lean (`top_line_formalized: 0`). No claim to have solved binary Goldbach is made. No repository-wide license has been selected.

## Navigating the collection

- [Manuscript map](CONTENTS.md): the current authoritative list of manuscripts and their status.
- [Research portfolio](review/PORTFOLIO.md): provisional ranking, review priorities, and deliberately vacant Top-9 slots.
- [Gemini review prompt](review/GEMINI-REVIEW-PROMPT.md): instructions for independent proof and prior-art review.
- [Preprints and manuscript drafts](preprints/): one directory per manuscript, with source and supporting evidence.
- [Submission package (Family 002)](submission/Sharp-Window-Variance-of-the-Goldbach-Singular-Series/submission-guide.md): prepared materials for the already-posted alphaXiv manuscript.
- [Lean auxiliary proofs](lean/README.md): verification scope and pinned environment.
- [Reproduction](REPRODUCE.md): pinned environment, hashes, and scripts.
- [Reproduction audit](AUDIT.md): recorded checks and remaining limitations.
- [History](history.md): version and update records.
- [Errata](ERRATA.md): corrections and review queue.

The root-level [overview.pdf](overview.pdf) is the historical v0.3.1 four-manuscript snapshot. Use `CONTENTS.md` and `review/PORTFOLIO.md` for the current six-manuscript catalogue.

## Verification and publication

PDF rendering is not proof verification. Auxiliary Lean compilation is not formal verification of a paper's top-line theorem. Each manuscript records the actual scope of its paper proof, computation, and formalization. The two Family 004/005 drafts do not yet have repository PDFs; their LaTeX sources are authoritative. Their finite computations, where present, are consistency checks and do not establish the asymptotic theorems.

The repository does not contain confidential Goldbach.tech frozen-task materials or claim official platform acceptance. No external journal submission has been executed automatically.

## Versions and citations

Use the BibTeX entry in each manuscript directory and cite a specific version. Corrections are recorded in new commits; previous revisions remain accessible.
