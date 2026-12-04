# Reproduction audit — 2026-12-04

All four independent auxiliary Lean files were recompiled via lake env lean in an isolated copy using the pinned toolchain and nine existing package checkouts. Each checkout HEAD matched the manifest. No dependency update was requested. Fresh clone/download and a full clean-cache build have not been tested. All four standard-library Python verification scripts exited successfully. The Fourier certificate still checks 3312 representatives. All printed axioms were among propext, Classical.choice and Quot.sound; this is not a claim that every theorem in the paper is formalized.

| Manuscript prefix | Printed axiom declarations | Recompile |
|---|---:|---|
| Cutoff-for | 3 | PASS |
| Exact-Fourier | 5 | PASS |
| Sharp-Localization | 18 | PASS |
| Sharp-Window | 12 | PASS |

The source PDFs, TeX mathematical manuscripts and auxiliary Lean files are unchanged in this maintenance revision. Earlier Git history retains pre-redaction evidence. Priority, human review, licensing, venue-specific authorship and official-task overlap checks remain pending.
