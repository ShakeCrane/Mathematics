# Verification and provenance

Source: independent research task GB-8d2649d3b3 (initial v0.1.0–v0.2.2) and pre-submission mathematical deepening (v0.3.0, 2026-12-04). No official Goldbach.tech frozen-task proof or submission receipt is included.

Verification level: `MATHEMATICAL_ONLY` for top-line infinite analytic theorems (`top_line_formalized: 0`); `LOCAL_COMPILE` for 17 finite/algebraic Lean 4 declarations (+ 1 supporting lemma) in `WindowVariance.lean`; exact integer/rational Python verification (`PASS`) in `experiment.py` (including secondary range-gap certificate at $P_{17}=255255$, $y=10000$).

Lean 4.36.0; Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

Authoritative cross-platform SHA-256 checksums for all archived files are maintained in the repository root `SHA256SUMS` and checked via `python tools/verify.py --git`.
