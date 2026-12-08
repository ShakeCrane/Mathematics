# Prior-Art Audit and Originality Matrix

**Search Scope:** arXiv (`cs.CC`, `math.CO, math.CA`), Google Scholar, Semantic Scholar, upstream `CGandGameEngineLearner/goldbach-proofs` logs/notes, and sibling repository `ShakeCrane/Mathematics` (all six manuscripts excluded). *Limitation:* Paywalled full texts without open access were not bypassed; "not found in search" is never treated as proof of absolute priority.

## Family 003 Prior-Art Matrix

| Paper Theorem | Closest Prior Work | Authors, Title, Year | Identifier | Prior Scope & Assumptions | Exact Distinction | Implied by Prior? | Remaining Risk | Classification |
|---|---|---|---|---|---|---|---|---|
| **Theorem 2.1** (Exact $n$-column minimal slice protocol) | Lovett (2016) | *Communication is bounded by root of rank* (J. ACM 63) | `doi:10.1145/2724704` | General communication complexity upper bound $O(\sqrt{r}\log r)$ for Boolean matrices. | Exact linear-algebraic minimum $|Y|=n$ achieving simultaneous interior detection, affine uniqueness, and $(\operatorname{rank}(M)+1)$-message protocols on shifted intersection slice matrices at $n=3k+1$. | No. | Low. | New machine-checked theorem |
| **Theorem 2.2** (Two-orbit cyclic full detector) | Spencer (1985) | *Six standard deviations suffice* (Trans. AMS 289) | `doi:10.1090/S0002-9947-1985-0779062-4` | General partial-coloring discrepancy theorem. | Constructs a two-orbit cyclic full detector $\operatorname{orbit}(I)\cup\operatorname{orbit}(S)$ at one-third density using a complete Lean 4 formalization of Spencer discrepancy, Rudin--Shapiro polynomials, Fejér smoothing, and perturbation. | No. | Low. | New machine-checked theorem |
