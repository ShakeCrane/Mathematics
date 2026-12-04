# [Cutoff for directed dyadic random walks on Mersenne cycles](article.pdf)

Shaoxun Fang And AI Assistant

December 4, 2026 (draft, not peer reviewed)

**Family 001 — Probability.** A candidate total-variation cutoff for a directed, nonlazy dyadic walk on all Mersenne moduli.

## Verification

Three finite auxiliary lemmas; the cutoff theorem is not formalized. See [archived evidence](support/verification.md) and [Lean auxiliary source](../../lean/auxiliary/Cutoff-for-Directed-Dyadic-Random-Walks-on-Mersenne-Cycles-December-4-2026/Core.lean). Originality and independent review remain pending.

## Build

Run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` twice in `build/source/`; copy `main.pdf` to `article.pdf`.

## Citation

```bibtex
@misc{ShakeCrane:Cutoff-for-Directed-Dyadic-Random-Walks-on-Mersenne-Cycles-2026,
  author = {Fang, Shaoxun and {AI Assistant}},
  title = {{Cutoff for directed dyadic random walks on Mersenne cycles}},
  year = {2026},
  note = {AI-generated research manuscript, version 0.1; independent review pending},
  url = {https://github.com/ShakeCrane/Mathematics/blob/main/preprints/Cutoff-for-Directed-Dyadic-Random-Walks-on-Mersenne-Cycles-December-4-2026/article.pdf}
}
```

## Relation to prior work

Hough (2017), [arXiv:1512.00571v5, Theorem 6](https://arxiv.org/abs/1512.00571v5), already establishes the same leading cutoff constant for a symmetric lazy power-of-two walk on prime cycles. The present note concerns a directed nonlazy walk on Mersenne cycles. The leading constant, Fourier test-statistic technique and clustering approach are not claimed new. In the run-count proof, the gaps recorded backward from a mark are the forward distances from the preceding unmarked changes to their next changes; each is less than L. This is a model-extension candidate, not an originality-cleared theorem.
