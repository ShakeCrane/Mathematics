# arXiv Submission Guide — Family 009

- **Title:** Valuation-Load Reductions for Odd Perfect Numbers Not Divisible by Three
- **Authors:** Shaoxun Fang and AI Assistant
- **Primary Category:** `math.NT` (Number Theory)
- **Secondary Category:** `cs.LO` (Logic in Computer Science)
- **MSC (2020):** Primary 11A25; Secondary 11Y99, 68V20
- **License:** CC BY 4.0 (manuscript), Apache-2.0 (Lean 4 and Python code)
- **Companion Lean 4 library:** `lean/RedBValuationLoad/` (Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## Bundle Contents

1. `article.pdf` — Byte-identical copy of `preprints/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three-December-26-2026/article.pdf` (7 pages, A4).
2. `source.tar.gz` — Self-contained arXiv upload archive containing `main.tex`.
3. `submission-guide.md` — This file.
4. `SHA256SUMS` — Cryptographic checksums for `article.pdf`, `source.tar.gz`, and `submission-guide.md`.

## Abstract (Copy-Paste Ready)

For an odd perfect number N = q^e \prod_{i=1}^k p_i^{2a_i} with Euler prime q \equiv e \equiv 1 (mod 4) and 3 \nmid N, published linear lower bounds relating total prime factors \Omega(N) to distinct prime factors \omega(N) currently reach \Omega(N) \ge (51/19)\omega(N) - 46/19 (Clayton and Hansen, 2023). Toward the strictly stronger threshold 11\omega(N) \le 4\Omega(N) + 8, we develop a modular, machine-checked reduction framework in Lean 4.36.0. Specifically, we prove: (i) a valuation-load reduction isolating the deficit onto primes p \equiv 2 (mod 3) with v_p(N) = 2; (ii) a universal parameterized region bound forcing v_q(N) \in {1,5,9,13} and t_{\ge 6} \le 9 whenever t_4 \le 50 (and v_q(N) \in {1,5,9} for t_4 \le 39); (iii) a master t_{4,7} dichotomy splitting any pure {2,4} counterexample into t_{4,7} = 0 (with \omega(N) \ge 136 and v_q = 1 \implies t_{4,1} \ge 27) versus t_{4,7} \ge 1, alongside q \equiv 73, 97 (mod 120) when v_q = 9 and 5 \nmid \sigma(q); (iv) a reverse-closure elimination of the {U_5, S_5} core ruling out t_4 \le 10 and globally eliminating {U_5, S_5} in the pure {2,4} regime via 41 \mid \sigma(21787^4) (abundance > 2.0333); and (v) an exponential p_0^2-host collapse forcing r_0 \ge 2 \cdot 71^4 = 50,823,362 when |B| = 8 in the t_{4,7} = 0 branch. Every numbered theorem is formally verified in Lean 4.36.0 with zero sorry, zero native_decide, and only standard axioms.
