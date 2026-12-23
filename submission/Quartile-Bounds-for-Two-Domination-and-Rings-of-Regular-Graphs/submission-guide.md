# Quartile Bounds for Two-Domination and Rings of Regular Graphs

## File to upload

Upload [source.tar.gz](source.tar.gz) as a TeX submission. It contains one top-level `main.tex` with inline references and a TikZ figure. It uses pure ASCII LaTeX with standard packages (`amsart`, `tikz`, `hyperref`) and compiles cleanly under arXiv's default pdfLaTeX as well as XeLaTeX/Tectonic. Inspect the compiled preview before proceeding. The [reference PDF](article.pdf) is the repository edition and has the same bytes as the [preprint PDF](../../preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026/article.pdf). [arXiv normally requires TeX sources](https://info.arxiv.org/help/submit_pdf.html) for a paper prepared in TeX.

The [canonical manuscript](../../preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026/build/source/main.tex) credits Shaoxun Fang and AI Assistant. The submission source names **Shaoxun Fang** in both the visible byline and `pdfauthor`. These are its only source changes. Both editions retain the AI assistance paragraph, in line with [arXiv metadata instructions](https://info.arxiv.org/help/prep.html) and [moderation policy](https://info.arxiv.org/help/moderation/index.html).

## Suggested metadata

* **Title**  Quartile Bounds for Two-Domination and Rings of Regular Graphs
* **Author**  Shaoxun Fang (Westlake University)
* **Primary category**  math.CO (Combinatorics)
* **MSC**  05C69, 05C07
* **Comments**  8 pages, 1 figure, 3 tables. Lean 4 proofs and reproducible computations at https://github.com/ShakeCrane/Mathematics/tree/main/preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026

### Abstract

For a connected graph of order divisible by four, let $q$ be the first degree quartile, $m$ the largest degree multiplicity and $a$ the number of vertices of degree at most two. We study the proposed inequality $\gamma_2<m(q+a)$ for the two-domination number. A cyclic edge switch gives, for $q\ge4$, the necessary inequality $\sum_{d=3}^{4q-6}c^*_{\mathrm{conn}}(d)\le q$ for the upper limiting densities of connected regular graphs. The switch costs at most one vertex per block and gives a supremum formula over finite graphs for each density. For $5\le q\le8$ the degreewise estimates obtained from the Bujtas-Jasko table and optimized Bernoulli sampling still exceed the required sum. In the other direction, a telescoping estimate proves the proposed inequality for $q\ge19$ and bounds the order of any counterexample with $a=2$ by $620$. At $(q,a)=(17,2)$ it forces two leaves and large degrees at their neighbours. The graph bounds and the conditional density theorem are formalized in Lean 4. The general conjecture remains unresolved here.

## Review before submission

1. Run `sha256sum -c SHA256SUMS` in this directory after downloading the three listed files.
2. Review the proofs and [verification record](../../preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026/support/verification.md). The conjecture is the hypothesis of the obstruction. No resolution, priority claim, peer review or platform approval is asserted.
3. Confirm authorship, affiliation, email and responsibility for the full text. AI tools contributed to the mathematical arguments, Lean proofs, experiments, reference review and writing. Check that the disclosure in Section 6 remains visible.
4. Confirm the right to distribute the manuscript and choose a license personally. The repository uses CC BY 4.0 for original manuscript material and Apache 2.0 for code, subject to the [license notice](../../LICENSE). No arXiv license has been selected on the author's behalf.
5. Check the preview for the figure, all three tables, the author line, the equation tagged (Q) and all nine references. Complete any required endorsement and final submission personally. This package has not been submitted.
