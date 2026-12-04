# Reproduction

## Exact evidence integrity

The current snapshot uses LF line endings for text and preserves PDF bytes. Run from the repository root with Python 3.10 or later:

```sh
python tools/verify.py
python tools/verify.py --git
python tools/verify.py --experiments
```

The first command checks working-tree bytes against SHA256SUMS; --git checks the committed blobs at HEAD, immune to Windows autocrlf conversion. A mismatch is not by itself evidence of misconduct. Compare committed bytes, then investigate line endings. The four Python scripts use the standard library. The Fourier interval certificate is rigorous integer arithmetic; the other numerical experiments have their documented scope.

## Lean

Install Elan from https://github.com/leanprover/elan and Git. Then:

```sh
cd lean
lake --version
lake exe cache get
cd ..
python tools/verify.py --lean
```

The toolchain, Mathlib and eight transitive dependency revisions are locked in lean/. The checker invokes each file separately via lake env lean and inspects its printed axioms. Do not run lake update merely to reproduce the pinned snapshot. An internet connection and disk space for Mathlib are required on a new machine. A clean remote installation has not yet been tested; see the [latest audit record](AUDIT.md) for the actual environment used.

## PDFs

Each manuscript can be built with two pdflatex passes in its build/source directory; copy main.pdf to article.pdf. PDF hashes identify archived bytes, not reproducible timestamps. Typesetting does not verify mathematics.

## Provenance

Sanitized historical logs preserve the substantive check results. Redaction, updated certificate path references and the new hashes are disclosed rather than represented as original log bytes. Internal source-note hashes are historical references, not additional public artifacts. Earlier Git revisions retain the original evidence. No complete top-line theorem is formally verified.
