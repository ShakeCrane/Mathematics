# Submission Guide — Decimal Rearrangements and Twelve Companion Results in Lean 4

## Pre-Upload Checklist
1. **Upstream license clearance gate (required before external deposit):** `lean/Conjectures/CenterManuscripts/FractionClassification.lean` incorporates ~96.5% of Ziyu Neroli's eleven-file Lean development in `GFRIEND-Eunha-Yuju/Some-conjectures@846b13f23c`, which carries no explicit open-source `LICENSE` file as of 23 December 2026. Confirm upstream reuse rights with Ziyu Neroli before posting `article.pdf`, `source.zip`, or the linked Lean file to any external preprint server.
2. Verify `article.pdf` renders cleanly (10 A4 pages, zero Overfull `\hbox`, zero TeX warnings) and matches a clean compile of `source.zip`.
3. Confirm author string: `Goldbach-proof-society` (community collective; no single-author claim).
4. Confirm categories: primary `math.NT`, cross-list `math.CO, cs.LO`.
5. Copy plain-text abstract from `abstract.txt` and comments from `metadata.md` (preserving explicit framing as an expository and formalization companion manuscript with no priority claim).
6. Include the AI and provenance disclosure from `ai-disclosure.md` and use `cover-letter.md` where an editorial/moderator note is requested.
7. Explicitly choose the desired preprint license (e.g., arXiv non-exclusive license to distribute or CC BY 4.0) during upload.

## Package Contents
- `article.pdf` — Compiled preprint PDF (v1.1, 10 pages, byte-identical to `preprints/Decimal-Rearrangements-and-Twelve-Companion-Results-in-Lean-4-December-23-2026/article.pdf`)
- `source.zip` — Clean LaTeX source bundle (`main.tex`)
- `abstract.txt` — Plain-text abstract
- `metadata.md` — Categories, MSC 2020, keywords, comments, licensing boundary
- `prior-art.md` — Complete 13-statement prior-art and provenance audit matrix
- `verification.md` — Lean 4.36.0 audit record, receipt/digest table, and replay commands
- `ai-disclosure.md` — Transparent AI and community provenance statement
- `cover-letter.md` — Editorial / moderator cover letter
- `submission-guide.md` — This checklist
- `SHA256SUMS` — Per-package integrity manifest
