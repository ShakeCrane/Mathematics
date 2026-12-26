# Induced Forests and Path Covers in Written on the Wall II, Conjecture 40

**Suggested category** math.CO (Combinatorics)
**Author for arXiv** Shaoxun Fang, Westlake University
**Comments** 14 pages, one figure, with a 35-row theorem-to-Lean index (405 audited declarations).

## Files and author credit

Use [source.tar.gz](source.tar.gz) for the [TeX submission](https://info.arxiv.org/help/submit_tex.html). Its only member is `main.tex` with inline references and a TikZ diagram. The [archived PDF](article.pdf) is byte-identical to the [repository PDF](../../preprints/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40-December-26-2026/article.pdf).

The repository credits Shaoxun Fang and AI Assistant. The TeX archive changes only the visible author and PDF author field to Shaoxun Fang. It retains the disclosure of AI assistance in proof development, exposition, reference checks and reproducibility work. See the [arXiv authorship instructions](https://info.arxiv.org/help/prep.html) and [moderation policy](https://info.arxiv.org/help/moderation/index.html).

## Abstract

Let $f$, $b$ and $p$ denote the maximum order of an induced forest, the maximum order of an induced bipartite subgraph, and the path cover number of a finite connected simple graph $G$ on at least two vertices. Conjecture 40 of DeLaViña's *Written on the Wall II* asks whether $p+b+1\le 2f$. We prove this inequality unconditionally for every graph with $f\le 5$, regardless of order, and for every graph with $p\ge 2$ and $f\le p+2$ (where in fact the union of any two independent sets has size at most $p+3$). In particular, any counterexample must satisfy $p\ge 2$ and $f\ge p+3$, and any counterexample with $p=2$ must have $b=2k$ and $f=k+1$ for some $k\ge 5$; at the minimal remaining forest order $f=6$, only $(p,b)\in\{(2,10),(3,9),(3,10)\}$ survive. As a further unconditional result targeting the odd-$b$ frontier, we prove that every connected bipartite graph with bipartition sizes $4$ and $5$ and $f\le 6$ has a Hamiltonian path (sharp at $f=7$). We also record specialized core-absorption certificates at $f=5$, an unconditional traceability result for graphs containing an induced $K_{k,k}$ with $\alpha\le k$, and local attachment obstructions at gap $f-p=3$. All 35 numbered results are formally verified in Lean 4.36.0 (405 audited declarations, standard axioms only). The general conjecture remains open.

## Before uploading

1. Check `sha256sum -c SHA256SUMS` in this folder and read the [verification record](../../preprints/Induced-Forests-and-Path-Covers-in-Written-on-the-Wall-II-Conjecture-40-December-26-2026/support/verification.md).
2. Review the mathematics, author information and AI disclosure. All 35 numbered results (including unconditional $f\le 5$ closure, $f\le p+2$ closure, and $4+5$ traceability at $f\le 6$) are formally verified; general Conjecture 40 remains open.
3. Confirm rights and select the distribution license personally. The repository uses CC BY 4.0 for article and documentation and Apache 2.0 for code. See the [license notice](../../LICENSE).
4. Review the compiled preview, including the title, abstract, byline, formula (W), cycle figure, appendix and ten references. Complete any endorsement and final submission personally. No submission or license selection has been made.
