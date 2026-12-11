# Prior-Art and Originality Matrix

This matrix records the closest known prior work and delineates the exact scope and novelty boundary of *Two-Point Autocorrelation and Extremal Shift-Set Variance of the Goldbach Singular Series* (v0.1.0).

## Theorem-by-Theorem Comparison

| Reference | Object & Model | Overlapping Elements | Distinct Contribution in This Manuscript |
| --- | --- | --- | --- |
| **Fang & AI Assistant** (alphaXiv v0.3.1, Dec 2026), *Sharp Window Variance, Range Topology, and Continuity of the Limiting Law for Multiplicative Singular Series* | Normalized Goldbach singular series $W(n) = \mathfrak{S}(2n)/2$; contiguous window variance $V(H)$; general multiplicative Ramanujan series | Same arithmetic weight $W(n)$, twin-prime constant $C_2$, one-point variance $V(\{0\}) = G_3 - 1$, contiguous-interval baseline $V(H)$ | Extends $V(H)$ to arbitrary finite shift sets $A \subset \mathbb{Z}$ with exact balanced-modulo-$\mathcal{D}_{\mathrm{odd}}$ iff minimizer characterization, non-uniqueness of intervals ($2\cdot I_H$), strict upper unattainment for $H \ge 2$, $O(H^2/y^2)$ primorial saturation, two-sided diagonal modular stability, and full two-point autocorrelation/random-lag theory |
| **J. Anderson** (preprint v14, Dec 3, 2026, unrefereed), *Goldbach Sums in Progressions: Almost-All Theorems and Limit Laws* | Shifted-prime singular series $S_0(p+h)$ (local prime-divisibility probability $(p-1)^{-1}$) | Random-Euler-product framework, qualitative $p=3$ sign dominance, constant $G_3$ | Works on the all-integer stationary model $W(n)$ (local probability $p^{-1}$): exact Ramanujan spectral measure with weights $\varphi(q)^{-4}$, Fejér/shift-set variance bridge, tightened certified rational gap $(-1/31, 15/128)$ of width $593/3968$, exact exponent-7 Cesàro second moment $\prod_{p>2}(1+(p-1)^{-7})-1$, $O(\log^{-3}X/\log\log X)$ bounded-Lipschitz convergence rate, and arbitrary shift-set variance extremals |
| **Hardy & Littlewood (1923); Montgomery & Soundararajan (2004)** | Prime $k$-tuples and singular-series moments in short intervals | Classical singular-series definitions and short-interval variance context | Exact stationary autocorrelation formula $R(h) = J\prod_{p\mid h, p>2}(1+\delta_p)$ for $W(n)$ alone, sharp rational sign gap, and global extremal characterization across arbitrary finite shift sets $A \subset \mathbb{Z}$ |

## Search Boundary Disclosure

Prior-art checks covered the repository's own preprint family, open-web/preprint literature cited in internal notes (including Anderson v14), and classical singular-series references. Paywalled databases (e.g., MathSciNet full-text search) were not exhaustively queried; "no prior theorem found" reflects this search boundary rather than a proof of non-existence.
