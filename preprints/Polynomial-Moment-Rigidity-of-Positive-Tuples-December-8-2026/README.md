# Eventual polynomial rigidity of positive tuples from their lower moments

Shaoxun Fang and AI Assistant — 8 December 2026

**Status: unreviewed general-m manuscript candidate, version 0.1.** The general theorem is a paper proof. Independent proof review, prior-art search, and publication-value assessment are pending.

## Main theorem

For \(m\) positive variables on each side, the manuscript claims that equality of the first \(m-1\) power sums and equality of the sums of a fixed polynomial \(P\) of degree at least \(m\) force equality of the two multisets once all variables exceed an explicit threshold depending on the coefficients of \(P\).

The proposed proof factors every higher power-sum difference through the difference of the final elementary symmetric functions. Positivity of the generating-function coefficients is then used to establish geometric coefficient growth and leading-term dominance.

## Verification boundary

- The general \(m\)-tuple statement is proved on paper in `build/source/main.tex`; it has not been independently checked.
- The draft reports a separate research-workspace Lean development for the integer triple specialization. That file is **not archived in this repository**, has not been reproduced here, and is not counted among the repository's Lean results.
- The general \(m\)-tuple theorem is not Lean formalized.
- Newton identities and complete homogeneous generating functions are classical. The novelty and standalone value of this particular rigidity statement are unknown.
- No experiment is needed for the stated algebraic argument; no numerical evidence is claimed.
- No PDF is included in version 0.3.2; `build/source/main.tex` is the authoritative draft.

## Build

From `build/source/`, run two passes:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

A generated PDF should only be copied to `article.pdf` after visual inspection and a successful build.

## Citation

```bibtex
@misc{fang2026momentrigidity,
  author = {Fang, Shaoxun and {AI Assistant}},
  title  = {Eventual Polynomial Rigidity of Positive Tuples from Their Lower Moments},
  year   = {2026},
  note   = {Unreviewed manuscript candidate, version 0.1},
  url    = {https://github.com/ShakeCrane/Mathematics/tree/main/preprints/Polynomial-Moment-Rigidity-of-Positive-Tuples-December-8-2026}
}
```
