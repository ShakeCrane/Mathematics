# Reproduction audit — 2026-12-04 (v0.3.0)

All four independent auxiliary Lean files were recompiled via `lake env lean` in an isolated verification copy under `/mnt/data1t/Research/Runs/Mathematics-Audit` using the pinned toolchain (Lean 4.36.0) and nine existing package checkouts (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). No dependency update was requested. All four standard-library Python verification scripts exited successfully. The Fourier certificate still checks 3312 representatives; the Goldbach singular-series script now additionally certifies the secondary range gap at $P_{17}=255255$, $y=10000$ in exact integer/rational arithmetic. All 43 printed axiom declarations were among `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`.

| Manuscript prefix | Printed axiom declarations | Recompile | Disposition |
|---|---:|---|---|
| Cutoff-for | 3 | PASS | `RESEARCH_NOTE_ONLY` |
| Exact-Fourier | 5 | PASS | `RESEARCH_NOTE_ONLY` |
| Sharp-Localization | 18 | PASS | `RESEARCH_NOTE_ONLY` |
| Sharp-Window | 17 | PASS | `READY_FOR_SUBMISSION` (alphaXiv AI Track; pending human sign-off) |

No top-line theorem is fully formalized (`top_line_formalized: 0`). Independent human mathematical peer review, license selection, and venue-specific authorship confirmation remain pending before external submission.

## v0.3.1 follow-up audit — 2026-12-05

Re-read the v0.3.0 source and independently re-ran tools/verify.py --experiments --lean in the isolated audit checkout; all four experiments and all four Lean files passed. The package checksums and source archive contents were verified against the repository. Two one-sided decimal claims in the v0.3.0 proof were found to use nearest rounding: the exact rational upper certificate for the secondary gap is 0.02958771014607149..., so <= 0.0295877101 was false; the exact gap is 0.000136284491353..., so >= 0.0001362845 was false. v0.3.1 changes to outward-rounded rational endpoints and adds exact assertions to the script. The displayed primary-gap bound 0.06736 was not justified by the published interval enclosure; it is replaced by the analytically proved 7/64 bound. A small domain qualification was added to Theorem 4.2. No top-line theorem is fully formalized; human mathematical review and venue author/rights confirmation remain pending.
