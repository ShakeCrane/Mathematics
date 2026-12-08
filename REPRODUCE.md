# Reproduction

## Exact evidence integrity

The current snapshot uses LF line endings for text and preserves PDF bytes. Run from the repository root with Python 3.10 or later:

```sh
python tools/verify.py
python tools/verify.py --git
python tools/verify.py --experiments
```

The first command checks working-tree bytes against `SHA256SUMS`; `--git` checks the committed blobs at HEAD, immune to Windows autocrlf conversion. A mismatch is not by itself evidence of misconduct. Compare committed bytes, then investigate line endings.

The four original experiment scripts use the standard library. Family 004 adds a fifth script, also using the standard library; it performs finite exact-count checks only. Its archived output is not a proof of the asymptotic or its error term. The `--experiments` option discovers all `preprints/*/support/*.py` scripts automatically. The Family 004 script has not been independently rerun as part of the v0.3.2 maintenance commit.

## Lean

Install Elan from https://github.com/leanprover/elan and Git. Then:

```sh
cd lean
lake --version
lake exe cache get
cd ..
python tools/verify.py --lean
```

The toolchain, Mathlib and eight transitive dependency revisions are locked in `lean/`. The checker invokes each file separately via `lake env lean` and inspects its printed axioms. Do not run `lake update` merely to reproduce the pinned snapshot. An internet connection and disk space for Mathlib are required on a new machine. A clean remote installation has not yet been tested; see [AUDIT.md](AUDIT.md) for the actual environment used.

The two new manuscript candidates have no top-line Lean formalization in this repository. In particular, the separate triple-case Lean file mentioned by the Family 005 draft is not archived here.

## PDFs

The four existing manuscripts have archived PDFs. The two Family 004/005 candidates in v0.3.2 do not yet have PDFs; their `build/source/main.tex` files are authoritative. For an existing manuscript, two pdflatex passes are used in its `build/source/` directory and the resulting PDF is copied to `article.pdf`. PDF rendering does not verify mathematics.

## Provenance

Sanitized historical logs preserve the substantive check results. Redaction, updated certificate path references and the new hashes are disclosed rather than represented as original log bytes. Internal source-note hashes are historical references, not additional public artifacts. Earlier Git revisions retain the original evidence. No complete top-line theorem is formally verified.
