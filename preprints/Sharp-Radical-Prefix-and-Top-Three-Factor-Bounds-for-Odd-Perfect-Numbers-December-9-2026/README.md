# Sharp first-crossing radical prefix bounds and $(abc)^{12}<(2n)^7$ for odd perfect numbers

Shaoxun Fang and AI Assistant — 9 December 2026

**Status: manuscript candidate, version 1.0 (`TOP_LINE_COMPLETE` in Lean 4.36.0).** All three main theorems—the sharpened five-start and rough-start first-crossing radical prefix envelopes $F_k(8/5)$ and $F_k(3/2)$, and the top-three factor product inequality $(abc)^{12}<(2n)^7$—are completely formalized in Lean 4.36.0 with Mathlib (`fc4f59e5`) and audited against standard axioms only. The manuscript has not been independently peer reviewed.

## Main theorems

1. **First-crossing radical prefixes (`Conjectures.OddPerfect.BlueFiveStartRadicalPrefix`, `RoughStartRadicalPrefix`):** For any nonempty finite set $A$ of primes $\ge 5$ whose Euler product $\prod_{p\in A}(1-1/p)$ first reaches $\le 1/2$, $\prod_{p\in A} p \le F_{|A|}(8/5)$ if $5\in A$ and $\le F_{|A|}(3/2)$ if $\min A\ge 7$, where $F_k(t)=t^{2^k}-t^{2^{k-1}}$.
2. **Top-three factor product bound (`Conjectures.OddPerfect.RedBEulerTopThreeProduct`):** If $n$ is an odd perfect number whose three largest prime factors $a<b<c$ have exponents $v_a(n)=2$, $v_b(n)=2$, $v_c(n)=1$, then $(abc)^{12}<(2n)^7$.

## Provenance and verification boundary

- Mined and verified from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0; tasks `L-odd-perfect-blue-five-start-radical-prefix`, `L-odd-perfect-rough-start-radical-prefix`, `L-odd-perfect-red-b-euler-top-three-product`).
- `build/source/main.tex` is the authoritative LaTeX source; `article.pdf` is compiled directly from it via Tectonic.
- `lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/` contains all three Lean 4.36.0 proofs (`[propext, Classical.choice, Quot.sound]`).
- `support/experiment.py` and `support/experiment.log` independently check first-crossing prime prefixes against $F_k(8/5)$ and $F_k(3/2)$.
- `support/verification.md` records the theorem-to-Lean map and prior-art boundary.

## Build

```sh
tectonic build/source/main.tex --outdir build
cp build/main.pdf article.pdf
```

## Citation

```bibtex
@misc{fang2026oddperfect,
  author = {Fang, Shaoxun and {AI Assistant}},
  title  = {Sharp First-Crossing Radical Prefix Bounds and a $7/12$ Top-Three Factor Product Inequality for Odd Perfect Numbers},
  year   = {2026},
  note   = {Manuscript candidate, version 1.0 (Lean 4.36.0 TOP\_LINE\_COMPLETE)}
}
```
