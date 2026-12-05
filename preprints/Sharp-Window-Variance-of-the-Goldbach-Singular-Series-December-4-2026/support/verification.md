# Verification and provenance

Source: independent research task GB-8d2649d3b3 (initial v0.1.0–v0.2.2) and pre-submission mathematical deepening (v0.3.0–v0.3.1, 2026-12-04 to 2026-12-05). No official Goldbach.tech frozen-task proof or submission receipt is included.

Verification level: `MATHEMATICAL_ONLY` for top-line infinite analytic theorems (`top_line_formalized: 0`); `LOCAL_COMPILE` for 17 finite/algebraic Lean 4 declarations (+ 1 supporting lemma) in `WindowVariance.lean`; exact integer/rational Python verification (`PASS`) in `experiment.py` (including secondary range-gap certificate at $P_{17}=255255$, $y=10000$).

Lean 4.36.0; Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Authoritative cross-platform SHA-256 checksums for all archived files are maintained in the repository root `SHA256SUMS` and checked via `python tools/verify.py --git`.

## v0.3.1 exact-decimal correction

The secondary-gap certificate now asserts outward-rounded rational endpoints directly: the exact upper certificate is at most 0.0295877102 and the exact lower certificate is at least 0.0297239946, giving a certified gap of at least 0.0001362844. Earlier nearest-rounded display values 0.0295877101 and 0.0001362845 were not valid outward bounds. The primary-gap auxiliary decimal is stated as the analytic bound 7/64 = 0.109375, derived from K <= 31/16. Theorem 4.2 now explicitly restricts primorial approximants to P_y >= 3 so its half-primorial argument is in the stated H >= 1 domain.
