# Prior-Art Audit and Originality Matrix

**Search Scope:** arXiv (`math.CO`, `math.MG, math.NT`), Google Scholar, Semantic Scholar, upstream `CGandGameEngineLearner/goldbach-proofs` logs/notes, and sibling repository `ShakeCrane/Mathematics` (all six manuscripts excluded). *Limitation:* Paywalled full texts without open access were not bypassed; "not found in search" is never treated as proof of absolute priority.

## Family 001 Prior-Art Matrix

| Paper Theorem | Closest Prior Work | Authors, Title, Year | Identifier | Prior Scope & Assumptions | Exact Distinction | Implied by Prior? | Remaining Risk | Classification |
|---|---|---|---|---|---|---|---|---|
| **Theorem 2.1** (Universal upper bound $\le 3(p-1)$) | Hall, Jackson, Sudbery & Wild (1975); Anderson (1979) | *Some advances in the no-three-in-line problem* (JCTA 18, 1975) | `doi:10.1016/0097-3165(75)90024-8` | Constructs one specific $3(p-1)$ set per odd prime $p$. | Proves unconditionally that *no* shift $t\in\mathbb{F}_p$ and *no* mask $R$ in the two-periodic hyperbola lift can exceed $3(p-1)$, via fibre-pair carry analysis and $S\le 6$ kernel verification. | No. | Low. | New machine-checked theorem |
| **Theorem 2.2** (Exact attainment for all odd primes) | Hall, Jackson, Sudbery & Wild (1975) | *Some advances in the no-three-in-line problem* (JCTA 18, 1975) | `doi:10.1016/0097-3165(75)90024-8` | Original paper-proof construction of $3(p-1)$ points. | First complete machine-checked Lean 4.36.0 formalization for all odd primes $p$ with an explicit deleted-corner rule at $t_0=(p-1)/2$. | Classical construction (new formalization). | None. | Complete formalization paired with Theorem 2.1 |
