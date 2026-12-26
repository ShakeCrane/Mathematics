# Family 009 · Verification and prior work

Version 1.1 · 26 December 2026 · [Manuscript](../article.pdf) · [Source](../build/source/main.tex)

## What was checked

Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` check 8 numbered results under the hypotheses printed in the paper. The [library](../../../lean/RedBValuationLoad.lean) imports 8 proof modules. The [audit](../../../lean/RedBValuationLoad/AxiomAudit.lean) covers all 43 public lemmas and theorems, including the separate extremal product result. Table A.1 maps 24 principal declarations. The remaining 19 are 15 finite arithmetic and set lemmas, one divisibility lemma, one specialization and two companion calculations. Definitions and private helper lemmas are excluded from this count. The axiom lists include only subsets of `propext`, `Classical.choice` and `Quot.sound`. No proof placeholders, native decision procedures or custom axioms occur in this library.

| Result | Inputs and exact scope |
|---|---|
| Lemma 2.1 | The order calculation works for any natural base. The second assertion requires oddness, perfection, exclusion of 3 and an exact square component. |
| Theorem 2.2 | Part (1) uses positivity and at most one weight below four. Part (2) uses a disjoint partition and at most one exceptional index. Parts (3) and (4) are implications for actual odd perfect numbers coprime to three. Simultaneous divisibility accounts for shared factors. |
| Theorem 3.1 | All variables are natural numbers. The reduced failure, valuation sum, counting and flow inequalities are inputs. The Euler slice at 39 or 50 uses two unused count positions, one unit of flow slack and the residue of the Euler exponent modulo four. The example at 39 shows why the slack cannot simply be dropped. |
| Theorem 4.1 | The split and auxiliary count have no built-in residue interpretation. The bound on the auxiliary count and the zero-branch size of at least 136 are inputs. The original split gives two lower bounds of 46. The separate projection gives 53 and 85, individually attained in the count model. |
| Proposition 4.2 | Requires primality, residue 1 modulo 24 and exclusion of 1 and 4 modulo 5. The name of the declaration does not supply any of these inputs. The example 241 distinguishes the two divisor sums. |
| Theorem 5.1 | Parts (1)–(3) assume seed inclusions and closure. Part (2) needs the cardinality cap. Part (3) needs positivity, the conditions on the distinguished index, the implication about 41 and the product cap. A fourth power at 41 can lie outside the original residue set. Part (4) is a separate proof about an actual odd perfect number with four prescribed exponents. |
| Theorem 5.2 | The single host, local residues, common multiple, cube exclusion, primality on the auxiliary set and power gap are hypotheses. Uniqueness is relative to the specified finite set. |
| Theorem 5.3 | The block minimum and product bound are assumed. Part (1) defines the quadratic value without requiring primality. Parts (2)–(3) require a prime host, the identity and the cofactor bound. The numerical example 50,823,362 requires a block of size eight. |
| End of Section 5 | The extremal theorem assumes a saturated injection and divisibilities. It gives a square dividing a product. It neither locates that square in a single factor nor supplies the minimum of 71. |

## Comparison with primary sources

- The bound of eleven under exclusion of three is due independently to [Hagis](https://doi.org/10.1090/S0025-5718-1983-0679455-1) and [Kishore](https://doi.org/10.1090/S0025-5718-1983-0679456-3). [Nielsen (2007)](https://arxiv.org/abs/math/0602485) proved nine in general and twelve when three is absent. [Nielsen (2015)](https://doi.org/10.1090/S0025-5718-2015-02941-X) raised the general bound to ten.
- [Ochem and Rao (2012)](https://www.lirmm.fr/~ochem/opn/opn.pdf) give the size and multiplicity bounds. [Their 2014 paper](https://www.lirmm.fr/~ochem/opn/opnf.pdf) gives both affine estimates. In particular, twice the distinct count plus 51 already suffices up to 70 distinct primes.
- The two [Zelinsky (2018)](https://math.colgate.edu/~integers/s48/s48.pdf) and [Zelinsky (2021)](https://math.colgate.edu/~integers/v76/v76.pdf) journal articles correspond to arXiv:1706.07009 and arXiv:1810.13063. [Clayton and Hansen (2023)](https://math.colgate.edu/~integers/x79/x79.pdf), Lemma 3.10 and Theorems 1.3–1.4, provide the linking injection and comparison bounds. The injection explains the baseline counting condition. The stronger slack assumptions are separate.
- [Jenkins (2000), p. 33](https://mathdept.byu.edu/~jenkins/JenkinsHonorsThesis.pdf#page=33) records the factors involving 17351, 21787 and 41. [Fletcher, Nielsen and Ochem (2012), Sections 5–6](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf) use that chain and already rule out 5 in a class containing the pure two/four case. The local result in Theorem 5.1(4) makes no global exponent restriction. It forces a specific high exponent via a nine-prime abundant divisor.
- [Ochem and Zelinsky (2026)](https://arxiv.org/abs/2607.19746) treat exactly one even exponent greater than two. Their result is cited as a preprint. The [withdrawn minimal-prime closure claim](https://arxiv.org/abs/2607.04365) is not used.

The search covered arXiv metadata and full text, journal articles, author-hosted papers and Crossref records. For the AMS items where full text was unavailable, the publisher's deposited abstracts and metadata were checked against available author copies or later primary references. No identical four-square statement was located in the sources inspected. The search does not establish priority or cover every computational factor tree.

## Reproduction

From the repository root run the following.

```sh
(cd lean && lake build RedBValuationLoad && lake env lean RedBValuationLoad/AxiomAudit.lean)
python3 preprints/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three-December-26-2026/support/experiment.py
python3 tools/verify.py --lean
(cd submission/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three && sha256sum -c SHA256SUMS)
```

The focused [Lean log](lean.log) records both exit statuses. The [Python log](experiment.log) records the finite checks, including the abundant divisor with excess 200,357,712,603,818, the 2.0333442519 product (rounded), the integer examples and the exact ceiling comparisons. The tests do not construct an odd perfect number.

Tectonic 0.17.0 produced 8 A4 pages. The [submission guide](../../../submission/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three/submission-guide.md) documents the upload byline. The two repository PDFs are byte-identical. Neither the general target nor the existence question is resolved.
