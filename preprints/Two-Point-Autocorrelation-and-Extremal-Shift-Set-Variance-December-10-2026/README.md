# Two-Point Autocorrelation and Extremal Shift-Set Variance of the Goldbach Singular Series

- **Authors:** Shaoxun Fang and AI Assistant
- **Status:** `MANUSCRIPT_CANDIDATE` (version 0.1.0; not peer-reviewed; not yet submitted externally)
- **PDF:** Built from `build/source/main.tex` via `pdflatex` (9 pages, v0.1.0; not archived in this snapshot because `pdflatex` is not installed on the server)
- **LaTeX source:** [build/source/main.tex](build/source/main.tex)
- **Submission package:** [submission/Two-Point-Autocorrelation-and-Extremal-Shift-Set-Variance/](../../submission/Two-Point-Autocorrelation-and-Extremal-Shift-Set-Variance/)
- **Auxiliary Lean 4 proofs:** [AutocorrelationAndShiftVariance.lean](../../lean/auxiliary/Two-Point-Autocorrelation-and-Extremal-Shift-Set-Variance-December-10-2026/AutocorrelationAndShiftVariance.lean) (22 checked declarations; `status: auxiliary_only`, `top_line_formalized: 0`)
- **Exact Python verification:** [support/experiment.py](support/experiment.py) (`PASS`; see [support/experiment.log](support/experiment.log))
- **Verification boundary & prior-art:** [support/verification.md](support/verification.md)

## Main Results

1. **Exact two-point autocorrelation & Ramanujan spectrum (Theorem 1.1):** For $W(n) = \mathfrak{S}(2n)/2$, $R(h) = \sum_{q\in\mathcal{D}_{\mathrm{odd}}} c_q(h)/\varphi(q)^4 = J \prod_{p\mid h,\, p>2}(1+\delta_p)$ with $J = \prod_{p>2}(1-(p-1)^{-4})$ and $\delta_p = ((p-2)(p^2-2p+2))^{-1}$, yielding the purely atomic spectral measure $\nu$ and shift-set/Fejér bridge $V(A) = \sum_{a,b\in A} C(a-b)$.
2. **Sharp rational sign gap (Theorem 1.2):** Certified bounds $J \ge 715/768$ and $\prod_{p\ge 5}(1+(p-1)^{-3}) \le 32/31$ force $C(h) \ge 15/128$ when $3 \mid h$ and $C(h) \le -1/31$ when $3 \nmid h$, leaving a forbidden covariance interval $(-1/31, 15/128)$ of width $593/3968$.
3. **Random-lag law & exponent-7 second moment (Theorem 1.3):** Empirical lag laws converge to $R_* = Z \cdot (6/5)^{B_3}$ with mod-3 conditional means $15/16$ and $9/8$, exact Cesàro second moment $\lim X^{-1}\sum_{h\le X} C(h)^2 = \prod_{p>2}(1+(p-1)^{-7}) - 1$, and bounded-Lipschitz convergence rate $O(\log^{-3}X / \log\log X)$.
4. **Extremal shift-set variance & modular stability (Theorems 1.4–1.5):** For every finite $A \subset \mathbb{Z}$ with $|A|=H$, $V(H) \le V(A) \le H^2 V(\{0\})$. Equality at the lower bound holds iff $A$ is balanced modulo every odd squarefree $g$ (intervals are minimizers but not unique, e.g. $2\cdot I_H$). For $H \ge 2$, the upper bound is strictly unattained yet asymptotically saturated by primorial-spaced progressions at rate $O(H^2 / y^2)$, with quantitative two-sided diagonal modular stability.

## Scope and Prior Work

This manuscript studies the arithmetic singular series $W(n) = \mathfrak{S}(2n)/2$, not actual Goldbach prime-pair representation counts. It extends [Sharp Window Variance of the Goldbach Singular Series](../Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/README.md) from contiguous intervals to arbitrary finite shift sets and two-point autocorrelation, and explicitly cites the independent unrefereed preprint of Anderson (v14, December 3, 2026) on shifted-prime random Euler products.

## BibTeX

```bibtex
@misc{fang2026autocorrelation,
  author       = {Shaoxun Fang and {AI Assistant}},
  title        = {Two-Point Autocorrelation and Extremal Shift-Set Variance of the Goldbach Singular Series},
  year         = {2026},
  month        = dec,
  version      = {0.1.0},
  note         = {Manuscript candidate; auxiliary finite/algebraic core Lean 4 verified; top-line infinite analytic theorems paper-proven; not peer-reviewed}
}
```
