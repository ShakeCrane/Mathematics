# Reproducibility

The repository includes authoritative LaTeX sources, compiled PDFs, independent Python checks, and complete top-line Lean 4.36.0 proofs for all six manuscripts.

## Requirements

- Python 3.10 or later
- Git
- Elan and the pinned Lean toolchain (`leanprover/lean4:v4.36.0`) and Mathlib (`fc4f59e5`)
- Tectonic (or `pdflatex`) for LaTeX PDF compilation

## Integrity and experiment checks

Run from the repository root:

```sh
python3 tools/verify.py
python3 tools/verify.py --git
python3 tools/verify.py --experiments
```

The checksum manifest is stored at `tools/SHA256SUMS`. The `--git` option checks committed blobs at `HEAD`. The `--experiments` option runs every standard-library Python verification script under `preprints/*/support/`.

## Lean checks

The Lean toolchain and Mathlib revision are pinned under `lean/`. Do not run `lake update` when reproducing this snapshot.

```sh
python3 tools/verify.py --lean
```

The checker compiles all twelve `lean/auxiliary/` proof files (Families 001–005) and builds the full `Conjectures.CenterManuscripts` library (Family 006, 13 byte-identical accepted proof files plus `StatementCheck.lean` and `AxiomAudit.lean`), scans for forbidden proof shortcuts (`sorry`, `admit`, `sorryAx`, `native_decide`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `extern`), checks frozen task types, and audits `#print axioms` to confirm only `{propext, Classical.choice, Quot.sound}` appear.

## PDF sources

Every manuscript's `article.pdf` is compiled directly from `build/source/main.tex` using Tectonic.
