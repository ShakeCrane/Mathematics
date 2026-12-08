# Prior-Art Audit and Originality Matrix

**Search Scope:** arXiv (`math.NT`, `cs.LO`), Google Scholar, Semantic Scholar, upstream `CGandGameEngineLearner/goldbach-proofs` logs/notes, and sibling repository `ShakeCrane/Mathematics` (all six manuscripts excluded). *Limitation:* Paywalled full texts without open access were not bypassed; "not found in search" is never treated as proof of absolute priority.

## Family 005 Prior-Art Matrix

| Paper Theorem | Closest Prior Work | Authors, Title, Year | Identifier | Prior Scope & Assumptions | Exact Distinction | Implied by Prior? | Remaining Risk | Classification |
|---|---|---|---|---|---|---|---|---|
| **Theorems 2.1 & 2.2** (First-crossing radical prefixes $F_k(8/5)$ and $F_k(3/2)$) | Dickson (1913); Nielsen (2003, 2015) | *An upper bound for odd perfect numbers* (Integers 3); *Odd perfect numbers, Diophantine equations, and upper bounds* (Math. Comp. 84) | `Integers:3:A14`; `doi:10.1090/S0025-5718-2015-02941-X` | Global $\omega(n)$-based upper bounds $n < 2^{4^{\omega(n)}}$ via Sylvester recurrences. | Sharpens the first-crossing radical prefix envelope for primes $p\ge 5$ to $F_k(8/5)$ ($5\in A$) and $F_k(3/2)$ ($\min A\ge 7$), fully machine-checked in Lean 4.36.0. | No. | Low. | New machine-checked theorem |
| **Theorem 2.3** (Top-three factor product $(abc)^{12}<(2n)^7$) | Nielsen (2003, 2015) and classical divisor-chain bounds | *Math. Comp.* **84** (2015) | `doi:10.1090/S0025-5718-2015-02941-X` | General factor bounds and $3/5$-exponent overlap barrier. | Strictly improves the $3/5=7.2/12$ barrier to $7/12$ when $v_a(n)=v_b(n)=2, v_c(n)=1$ via mutual-cycle exclusion and finite valuation-tuple cover. | No. | Low. | New machine-checked theorem |
