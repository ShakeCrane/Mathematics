# Independent Verification Record

- **Date:** 2026-12-21 UTC
- **Lean toolchain:** Lean 4.36.0 + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Scope:** 100% of the 12 theorems in `article.pdf` (Theorems 3.1, 3.2, 3.3, 3.4, and 3.5; Table 1) are formally verified in `lean/PureKleeneFrege/` with zero `sorry`, zero `admit`, and standard Lean axioms only (see `support/lean.log`).
- **LaTeX build:** `tectonic -X compile build/source/main.tex` -> `article.pdf` (88,183 bytes, `amsart` house typography, exit code 0).
