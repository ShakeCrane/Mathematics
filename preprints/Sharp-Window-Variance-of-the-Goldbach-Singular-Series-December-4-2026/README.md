# Sharp window variance, range topology, and continuity of the limiting law for multiplicative singular series

- **Authors:** Shaoxun Fang and AI Assistant
- **Preprint status:** \`PREPRINT_PUBLIC\` (alphaXiv version 0.3.1; public 2026-12-05; not peer-reviewed)
- **alphaXiv:** [Public preprint](https://www.alphaxiv.org/abs/2612.multiplicative-singular-series-window-variance)
- **PDF:** [article.pdf](article.pdf) (12 pages, v0.3.1)
- **LaTeX source:** [build/source/main.tex](build/source/main.tex)
- **Submission package:** [submission/Sharp-Window-Variance-of-the-Goldbach-Singular-Series/](../../submission/Sharp-Window-Variance-of-the-Goldbach-Singular-Series/)
- **Auxiliary Lean 4 proofs:** [WindowVariance.lean](../../lean/auxiliary/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/WindowVariance.lean) (17 checked declarations + 1 supporting lemma; \`top_line_formalized: 0\`)
- **Exact Python verification:** [support/experiment.py](support/experiment.py) (\`PASS\`; includes exact integer-interval certificate for the secondary range gap at $P_{17}=255255$, $y=10000$)

## Scope and prior work

This manuscript studies the arithmetic singular series $W(n) = \mathfrak{S}(2n)/2$ and general multiplicative Ramanujan series $W_\alpha(n) = \prod_{p \in \mathcal{P}}(1 + \alpha_p c_p(n))$, not actual Goldbach prime-pair representation counts. See [prior-art.md](../../submission/Sharp-Window-Variance-of-the-Goldbach-Singular-Series/prior-art.md) for the theorem-by-theorem prior-art matrix.

## BibTeX

\`\`\`bibtex
@misc{fang2026windowvariance,
  author       = {Shaoxun Fang and {AI Assistant}},
  title        = {Sharp Window Variance, Range Topology, and Continuity of the Limiting Law for Multiplicative Singular Series},
  year         = {2026},
  month        = dec,
  version      = {0.3.1},
  howpublished = {alphaXiv preprint},
  note         = {Publicly available 2026-12-05; top-line analytic theorems are not fully Lean formalized; not peer-reviewed},
  url          = {https://www.alphaxiv.org/abs/2612.multiplicative-singular-series-window-variance}
}
\`\`\`
