# Quartile Bounds for Two-Domination and Rings of Regular Graphs

Version 2.0 (26 December 2026; revises alphaXiv v1 `2612.quartile-bounds-two-domination-regular-graphs`, DOI `10.83249/yv41-6240`).

## File to upload

Upload [source.tar.gz](source.tar.gz) as a TeX submission. It contains one top-level `main.tex` with inline references and a TikZ figure. It uses pure ASCII LaTeX with standard packages (`amsart`, `tikz`, `hyperref`) and compiles cleanly under Tectonic/XeLaTeX as well as arXiv's default pdfLaTeX. Inspect the compiled preview before proceeding. The [reference PDF](article.pdf) is the repository edition and has the same bytes as the [preprint PDF](../../preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026/article.pdf). [arXiv normally requires TeX sources](https://info.arxiv.org/help/submit_pdf.html) for a paper prepared in TeX.

The [canonical manuscript](../../preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026/build/source/main.tex) credits Shaoxun Fang and AI Assistant. The submission source names **Shaoxun Fang** in both the visible byline and `pdfauthor`. These are its only source changes. Both editions retain the AI assistance paragraph, in line with [arXiv metadata instructions](https://info.arxiv.org/help/prep.html) and [moderation policy](https://info.arxiv.org/help/moderation/index.html).

## Suggested metadata

* **Title**  Quartile Bounds for Two-Domination and Rings of Regular Graphs
* **Author**  Shaoxun Fang (Westlake University)
* **Primary category**  math.CO (Combinatorics)
* **MSC**  05C69, 05C07
* **Comments**  14 pages, 1 figure, 5 tables. Version 2.0 revising 23 December 2026 alphaXiv v1 (doi:10.83249/yv41-6240). Lean 4.36.0 proofs (35 modules, 297 audited declarations, zero sorry, standard axioms only) and reproducible computations at https://github.com/ShakeCrane/Mathematics/tree/main/preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026

### Abstract

For a connected simple graph $G$ on $n>2$ vertices, let $m$ be the largest degree multiplicity, $a$ the number of vertices of degree at most two, and $q$ the first degree quartile. We study the proposed inequality $\gamma_2(G)<m(q+a)$ from Graffiti.pc Conjecture 389a, distinguishing the exact rank $q=d_{n/4}$ ($4\mid n$), the disproved floor rank $q=d_{\max(1,\lfloor n/4\rfloor)}$, and the open ceiling rank $q=d_{\lceil n/4\rceil}$. First, retaining the exact-rank regular-graph obstruction, a cyclic edge switch shows that the conjecture forces $\sum_{d=3}^{4q-6}c^*_{\mathrm{conn}}(d)\le q$ for every $q\ge4$, with $c^*_{\mathrm{conn}}(d)=\sup_{H\in\mathcal R_d}(\gamma_2(H)-1)/|H|$ and $c^*_{\mathrm{conn}}(3)=c^*_{\mathrm{conn}}(4)=1/2$; degreewise estimates from Bujtas-Jasko and one-sample Bernoulli optimization exceed $q$ precisely on $5\le q\le8$. Second, in this major revision (v2.0) we eliminate the sole $q=3$ boundary tuple $(q,m,a,n)=(3,2,4,24)$ via $7$-subset hypergeometric averaging, and remove the divisibility assumption $4\mid n$ across all upper and middle-quartile bounds so that every new result covers the ceiling rank directly. A general Hub+MIS+Bernoulli coupling closes $q\ge18$ for all $m\ge2$ and $a\ge0$, closes $q\ge16$ whenever $a\ge1$ (together with $q=17,m=2,a=0$ and the diagonals $q+a\ge17$ with $q\ge14$ at $m=2$ via hypergeometric alteration), and closes all graphs with $a\ge5$. At $q=5$, a finite-pivot truncation at $d=15$ cuts the $a\ge1$ multiplicity threshold from $m\ge3805$ (infinite tail) to $m\ge43$ (an 88-fold reduction) and proves $q=5,a\ge3,m\ge3$. Any ceiling-rank failure with $a\ge2$ satisfies $4\le q\le14$, $a\le4$, $m\le8$, and $n\le232$ (down from $n\le620$ for $a=2$ in v1). All main theorems and bounds are formalized in Lean 4. Both the exact-rank and ceiling-rank conjectures remain open in general.

## Review before submission

1. Run `sha256sum -c SHA256SUMS` in this directory after downloading the three listed files.
2. Review the proofs and [verification record](../../preprints/Quartile-Bounds-for-Two-Domination-and-Rings-of-Regular-Graphs-December-23-2026/support/verification.md). Both the exact-rank and ceiling-rank formulations of Conjecture 389a remain open; the floor variant is disproved (Thesis Unit 3007 and J. Oliver, `PALOMAR-2026-12-15-000020-v1`).
3. Confirm authorship, affiliation, email and responsibility for the full text. AI tools contributed to the mathematical arguments, Lean proofs, experiments, reference review and writing. Check that the disclosure in Section 7 remains visible.
4. Confirm the right to distribute the manuscript and choose a license personally. The repository uses CC BY 4.0 for original manuscript material and Apache 2.0 for code, subject to the [license notice](../../LICENSE). No arXiv license has been selected on the author's behalf.
5. Check the preview for Figure 1, Tables 1--5, the author line, the equation tagged (Q), and all 12 references. Complete any required endorsement and final submission personally. This package has not been submitted.
