# Publication versioning and provenance

This policy keeps the seven public alphaXiv records traceable without conflating manuscript revisions, platform records, repository snapshots, and formalization evidence.

## The version axes are independent

1. **Manuscript version** — the per-paper version (for example, `0.3.1` or `1.1`). This is the version declared by the manuscript and its BibTeX entry.
2. **alphaXiv record** — the stable alphaXiv identifier and the public date of the corresponding public record. A public preprint is not thereby peer-reviewed or journal-published.
3. **Repository snapshot** — the immutable Git commit recorded for each manuscript. The PDF, authoritative LaTeX source, verification record, and Lean files are pinned by their Git blob SHA-1 values in `docs/publications.json`.
4. **Formalization evidence** — the status, Lean files, and `lean/formalization.yaml` blob associated with the same immutable repository snapshot. The status is a record of the corresponding branch's evidence, not an assertion that every proof was rerun during every index update.
5. **Registry schema/version** — `schema_version` describes the JSON structure; `registry_version` versions the combined catalogue. Neither is a manuscript version.
6. **Repository collection citation** — `CITATION.cff` describes the main-branch repository collection. Its version is not automatically changed when an individual preprint or the cross-branch catalogue changes.

## Canonical metadata and projections

- `docs/publications.json` is the machine-readable ledger for the seven public preprint records. Its `title` is the manuscript title; `bibtex_title` and `bibtex_author` preserve the exact citation-field values.
- `docs/PUBLICATIONS.md` is the reader-facing catalogue.
- `docs/PUBLICATIONS.bib` is the copyable citation collection.
- Each manuscript directory's `README.md` documents that manuscript's own source and verification boundary.

The consistency checker is invoked automatically by `python tools/verify.py` and `python tools/verify.py --git`. It checks the seven-record count, unique alphaXiv IDs and citation keys, public status, dates, snapshot and artifact pin formats, and agreement of versions/URLs with the Markdown index and BibTeX. It does not fetch GitHub blobs, compile PDFs, run experiments, or establish mathematical correctness.

## Updating an existing preprint

When a manuscript receives a new public version:

1. Preserve the previous version's record and immutable snapshot in the record's version history before changing the current version. Do not retarget old artifact links to mutable branch names.
2. Record the new manuscript version and alphaXiv public date/URL.
3. Pin the exact repository commit containing the reviewed PDF, authoritative LaTeX source, verification report, and relevant Lean files.
4. Refresh each artifact's Git blob SHA-1 from that commit. Refresh the formalization-manifest and Lean-file pins if those files changed.
5. Update the per-paper README, `docs/publications.json`, `docs/PUBLICATIONS.md`, and `docs/PUBLICATIONS.bib` together.
6. Recompute `tools/SHA256SUMS` for every changed or added file.
7. Run `python tools/verify.py` and `python tools/verify.py --git`. For main-branch Lean changes, also run `python tools/verify.py --lean`; for community-release Lean changes, run the release snapshot's pinned-toolchain audit rather than assuming the main-branch checker covers it. Run experiment checks when supporting computations changed.

A changed manuscript version must not silently inherit a previous version's PDF, LaTeX, or Lean pins.

## Branch and attribution boundaries

- The two Shaoxun Fang / AI Assistant records are pinned to the main-branch manuscript snapshot.
- The five Goldbach-proof-society records are pinned to the separate `goldbach-proof-society` release snapshot. Keep that release history independent; do not merge it merely to simplify the catalogue.
- Preserve community authorship, upstream repository attribution, applicable licenses, and named upstream contributions. In particular, retain the Hou Muyang attribution recorded for the minimal-slice protocol contribution.
- Do not infer that the community collective's work is individually authored by the main-branch manuscript authors.

## Formalization labels

Use the repository's declared labels exactly: `NOT_STARTED`, `IN_PROGRESS`, `AUXILIARY_ONLY`, `TOP_LINE_PARTIAL`, and `TOP_LINE_COMPLETE`. A status copied into the registry must match the corresponding branch's `lean/formalization.yaml` and per-paper verification record. `TOP_LINE_COMPLETE` is a formalization claim only; it is not peer review, a proof of originality, or journal acceptance.

## Repository-level citation metadata

Do not change `CITATION.cff` merely because a manuscript's alphaXiv version changes or because a separate community release is indexed. Change collection-level metadata only when the main-branch collection itself changes in a way that warrants a new collection citation version.
