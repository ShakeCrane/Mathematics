# arXiv submission guide · Family 009

**Valuation-Load Reductions for Odd Perfect Numbers Not Divisible by Three**

Version 1.1 · 26 December 2026 · Unreviewed repository preprint

## Metadata and author responsibility

- Suggested primary category `math.NT`. Suggested MSC 2020 codes 11A25 (primary), 11Y99 and 68V20.
- The repository credits Shaoxun Fang and AI Assistant, Westlake University. Both copies of the 8-page A4 PDF retain that credit.
- The upload edition lists Shaoxun Fang as the human author. Only the visible byline and PDF author field change in the archived source. Both editions disclose AI assistance with proof development, formalization, writing, reference checks and reproducibility. See [arXiv's policy for generative AI tools](https://info.arxiv.org/help/moderation/index.html#policy-for-authors-use-of-generative-ai-language-tools).
- The manuscript and documentation use CC BY 4.0. The separate Lean and Python code uses Apache-2.0. The human author must review the submission, confirm authorship and rights, and select the distribution license.

## Abstract

```tex
Let $N$ be an odd perfect number with $3\nmid N$. We give sufficient conditions for $11\omega(N)\le 4\Omega(N)+8$ in terms of the prime factors of $\sigma(p^2)$ for $p^2\parallel N$. We retain the contributions from high exponents separately in the two nonzero residue classes modulo three. We also prove a local obstruction. If $5,11,2801,17351$ all occur to exponent two, then $41\nmid N$ and $21787^6\mid N$, with no restriction on the other exponents. The proof uses an abundant divisor supported on nine primes. For a separate counting model we quantify the extra hypotheses needed to bound the Euler exponent and give two sharp integer bounds in one branch. The reductions and local obstruction are formalized in Lean 4. The general inequality remains open.
```

## Verification and upload

1. Check `sha256sum -c SHA256SUMS` in this directory. The manifest covers `article.pdf`, `source.tar.gz` and this guide.
2. Review the [verification record](../../preprints/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three-December-26-2026/support/verification.md) and [Lean code](../../lean/RedBValuationLoad.lean). All 8 numbered results are formalized under the stated hypotheses in Lean 4.36.0 (8 proof modules, 43 audited public lemmas and theorems). The integer model takes the zero-branch size condition as input. The general inequality is open.
3. Upload only `source.tar.gz`, containing one top-level `main.tex`. Use the human author in the metadata. Check the generated title, byline, disclosure, formulas, Table A.1 and references in the preview.
4. Submit only after the human author's final review. No arXiv submission or acceptance is recorded here.
