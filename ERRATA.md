# Errata and review queue

## 2026-12-04: review findings

Two additional AI-assisted read-only reviews, reported by the maintainer, found no fatal mathematical error within their tested scope; this is not peer review. The strongest priority candidates are the singular-series range structure and the exact Fourier classification. Hough's same leading cutoff constant and similar methods are prior art; the cubic result concerns only unequal linear sums and does not settle unrestricted collisions. No top-line theorem is fully formalized. See the per-manuscript notes for related work and the reproduction guide for evidence integrity.

The v0.2.2 maintenance changes address local-path redaction, missing historical note references, LF preservation, dependency pins and explicit scope. Older Git objects remain accessible; no history was rewritten. Licensing, authorship eligibility for specific venues, priority searches, human mathematical review and overlap clearance remain open. Report substantive errors in an issue or append a dated correction here.

## 2026-12-04: v0.3.0 pre-submission revision

- **Family 002 (Goldbach singular series window variance)** deepened and rewritten as a 12-page preprint (`READY_FOR_SUBMISSION` for alphaXiv AI Track, pending human author sign-off): unified multiplicative Ramanujan framework, atomlessness and concentration bound for the limiting law, certified secondary range gap separating $15 \mid H$ from $3 \mid H,\, 5 \nmid H$ via exact integer-interval arithmetic at $P_{17}=255255$, sharpened finite-sample constant (`63`, down from `107`), and 5 new Lean 4 declarations (17 total).
- **Families 001 & 003** classified as `RESEARCH_NOTE_ONLY` after prior-art comparison (Hough 2017, Pintz–Ruzsa 2003, Garaev–Garayev–Konyagin 2026). Note for Family 001b (Cutoff): Section 3's phrasing "backward gaps" refers to the forward distance ($< L$) from each unmarked change to the next change, encoded while stepping backward from marked changes; the counting bound $2 t^K (2L)^R$ is unaffected.
