# Explicit Symbol-Size Bounds for Kleene-Style Frege Proofs in Lean 4

Shaoxun Fang and AI Assistant<br>
Westlake University<br>
fangshaoxun@westlake.edu.cn

21 December 2026 · Family 006 · Review copy

A list-based calculus charges for every formula occurrence. A 29-line excluded-middle derivation costs exactly 183|A| + 315. The other compositional budgets are upper bounds. The library also proves semantic soundness and a lower bound given by the target formula size.

The natural audience is proof engineering (ITP or CPP). A stronger evaluation would test reuse on an independent family of derivations and compare costs in an alternative encoding. The archive includes the Family 006 sources and shared Lake configuration. Build only the specified targets. Dependencies are pinned and must be obtained separately.

Check `sha256sum -c SHA256SUMS` in the package directory, then unpack `source.tar.gz` into an empty directory. From that directory run

```sh
python3 support/experiment.py --lean
tectonic -X compile main.tex --outdir .
```

The PDF is `main.pdf` after compilation. The archived review copy is `article.pdf`. See `support/verification.md` for requirements and limitations. Directory names now match the current manuscript title for links. Before external submission check the destination's authorship, AI disclosure, anonymity and formatting rules. No venue acceptance or submission is implied.
