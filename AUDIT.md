# Reproduction audit — 2026-12-04 (v0.3.0)

All four independent auxiliary Lean files were recompiled via `lake env lean` in an isolated verification copy under `/mnt/data1t/Research/Runs/Mathematics-Audit` using the pinned toolchain (Lean 4.36.0) and nine existing package checkouts (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). No dependency update was requested. All four standard-library Python verification scripts exited successfully. The Fourier certificate still checks 3312 representatives; the Goldbach singular-series script additionally certifies the secondary range gap at \(P_{17}=255255\), \(y=10000\) in exact integer/rational arithmetic. All 43 printed axiom declarations were among `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`.

| Manuscript prefix | Printed axiom declarations | Recompile | Disposition |
|---|---:|---|---|
| Cutoff-for | 3 | PASS | `RESEARCH_NOTE_ONLY` |
| Exact-Fourier | 5 | PASS | `RESEARCH_NOTE_ONLY` |
| Sharp-Localization | 18 | PASS | `RESEARCH_NOTE_ONLY` |
| Sharp-Window | 17 | PASS | `READY_FOR_SUBMISSION` (alphaXiv AI Track; pending human sign-off) |

No top-line theorem is fully formalized (`top_line_formalized: 0`). Independent human mathematical peer review, license selection, and venue-specific authorship confirmation remain pending before any further journal submission.

## v0.3.1 follow-up audit — 2026-12-05

Re-read the v0.3.0 source and independently re-ran `tools/verify.py --experiments --lean` in the isolated audit checkout; all four experiments and all four Lean files passed. The package checksums and source archive contents were verified against the repository. Two one-sided decimal claims in the v0.3.0 proof were found to use nearest rounding: the exact rational upper certificate for the secondary gap is 0.02958771014607149..., so the safe upper bound is 0.0295877102; the exact gap is 0.000136284491353..., so the safe lower bound is 0.0001362844. The earlier tighter one-sided values were false by less than 5e-11. The displayed primary-gap bound 0.06736 was not supported by the stated enclosure; it was replaced by the analytically proved 7/64 bound. A small domain qualification was added to Theorem 4.2. No top-line theorem is fully formalized; human mathematical review and venue author/rights confirmation remain pending.

## v0.3.2 candidate-intake audit — 2026-12-08

Two additional manuscript candidates are now archived under the established per-manuscript layout.

- **Family 004 — Critical-scale additive energy of short intervals of squares:** the LaTeX source contains a paper proof of the claimed mean-energy asymptotic and an explicit \(O_\lambda(X)\) remainder. The finite integer-enumeration script and its recorded output are archived. This maintenance revision does not claim an independent rerun or proof audit. In particular, the endpoint-strip estimate, uniform lattice-sum passage, and ordered-energy multiplicity remain review targets. No PDF or Lean top-line proof is included.
- **Family 005 — Eventual polynomial rigidity of positive tuples:** the general-general-m argument is archived as a paper proof. The draft mentions a separate triple-case Lean development, but it is not present in this repository and is not counted as verified. No experiment, PDF, or Lean source is included.

The four existing auxiliary Lean files and their historical audit results are unchanged. The new candidates do not change the verified Lean count. The root `overview.pdf` remains the v0.3.1 four-manuscript snapshot; `CONTENTS.md` and `review/PORTFOLIO.md` are authoritative for v0.3.2.
