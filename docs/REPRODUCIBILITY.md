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

The checksum manifest is stored at `tools/SHA256SUMS`. The default check compares working-tree file bytes with that manifest. The `--git` option checks committed blobs at `HEAD`, avoiding line-ending changes introduced by local Git configuration.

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

The checker compiles each auxiliary Lean file independently and checks its printed axiom declarations. No top-line theorem among the six manuscript records is fully formalized in this repository. A clean remote installation has not been tested.

## PDF sources

For manuscripts with archived PDFs, the corresponding `article.pdf` is stored beside the manuscript's LaTeX source directory. The two newest candidates do not yet have PDFs; their `build/source/main.tex` files are authoritative. PDF rendering is not mathematical verification.
