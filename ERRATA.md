# Errata and review queue

## 2026-12-04: review findings

Two additional AI-assisted read-only reviews, reported by the maintainer, found no fatal mathematical error within their tested scope; this is not peer review. The strongest priority candidates are the singular-series range structure and the exact Fourier classification. Hough's same leading cutoff constant and similar methods are prior art; the cubic result concerns only unequal linear sums and does not settle unrestricted collisions. No top-line theorem is fully formalized. See the per-manuscript notes for related work and the reproduction guide for evidence integrity.

The v0.2.2 maintenance changes address local-path redaction, missing historical note references, LF preservation, dependency pins and explicit scope notes. Older Git objects remain accessible; no history was rewritten. Licensing, authorship eligibility for specific venues, priority searches, human mathematical review and overlap clearance remain open. Report substantive errors in an issue or append a dated correction here.

## 2026-12-04: v0.3.0 pre-submission revision

- **Family 002 (Goldbach singular series window variance)** deepened and rewritten as a 12-page preprint (`READY_FOR_SUBMISSION` for alphaXiv AI Track, pending human author sign-off): unified multiplicative Ramanujan framework, atomlessness and concentration bound for the limiting law, certified secondary range gap separating \(15\mid H\) from \(3\mid H,\ 5\nmid H\) via exact integer-interval arithmetic at \(P_{17}=255255\), sharpened finite-sample constant (63, down from 107), and 5 new Lean 4 declarations (17 total).
- **Families 001 & 003** classified as `RESEARCH_NOTE_ONLY` after prior-art comparison (Hough 2017, Pintz–Ruzsa 2003, Garaev–Garayev–Konyagin 2026). For Family 001b (Cutoff), the phrase "backward gaps" refers to the forward distance (< L) from each unmarked change to the next change, encoded while stepping backward from marked changes; the counting bound is unaffected.

## 2026-12-05: v0.3.1 numerical and submission-policy precision

The v0.3.0 secondary-gap proof printed nearest-rounded values as one-sided bounds. Exact rational evaluation gives the safe outward bounds \(\sup_{15\mid H}V(H)\le0.0295877102\) and \(\inf_{3\mid H,\ 5\nmid H}V(H)\ge0.0297239946\), hence a gap of at least \(0.0001362844\). The earlier tighter one-sided values were false by less than \(5\times10^{-11}\); the coarser theorem statement remains valid. The primary-gap decimal 0.06736 was not supported by the stated enclosure; it was replaced by the analytic bound \(7/64\), still sufficient for the gap. Theorem 4.2 now excludes the case where no prime in \(\mathcal P\) is at most \(y\), which would otherwise produce \(H=0\).

The alphaXiv guide distinguishes its published AI Track policy, screening (not peer review), hosting license, optional irrevocable CC license, and unresolved AI-byline handling.

## 2026-12-08: v0.3.2 candidate review queue

- **Family 004:** independently audit the square-collision parametrization, ordered-energy multiplicity, CRT density, endpoint strips, uniform lattice-sum error, floor effects, and the claimed \(O_\lambda(X)\) remainder. Search for earlier mean-value asymptotics before treating the draft as an independent paper.
- **Family 005:** independently audit the generating-function identity, coefficient-growth argument, threshold boundary cases, and prior art. Determine whether the theorem merits a standalone note or should be retained only as a lemma.

These are review tasks, not recorded corrections. Neither candidate is marked submission-ready.
