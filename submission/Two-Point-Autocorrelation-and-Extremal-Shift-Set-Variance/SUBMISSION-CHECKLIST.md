# Pre-Submission Checklist

Status: `MANUSCRIPT_CANDIDATE` (internal packaging complete; external submission NOT executed).

- [x] Authoritative LaTeX source (`build/source/main.tex`) compiles cleanly to 9-page PDF (`article.pdf`) with zero undefined references/citations and visually inspected pages.
- [x] Exact Python rational and empirical verification (`support/experiment.py`) passes (`support/experiment.log`).
- [x] Lean 4.36.0 auxiliary formalization (`AutocorrelationAndShiftVariance.lean`) compiles with zero errors, zero warnings, zero `sorry`, and 22 declarations depending solely on `[propext, Classical.choice, Quot.sound]` (`support/lean.log`).
- [x] Verification boundary explicitly distinguishes `auxiliary_only` Lean proofs from paper-only infinite-series analytic proofs (`top_line_formalized: 0`).
- [x] Prior-art matrix (`prior-art.md`) explicitly cites Fang & AI Assistant (v0.3.1) and Anderson (v14, Dec 3, 2026) and states novelty boundaries honestly.
- [x] AI contribution disclosure (`ai-disclosure.md`) prepared.
- [ ] **Required before external submission:** Independent human mathematical review of infinite-series limit proofs (Theorems 1.1, 1.3, 1.4).
- [ ] **Optional / target for full-repo gold standard (`AGENTS.md` §8.1):** Extend Lean formalization from `auxiliary_only` to `TOP_LINE_COMPLETE` (`tsum`/`tprod` analytic layer).
- [ ] **Required user action:** Confirm target venue (e.g., alphaXiv / arXiv), verify current venue AI-authorship policy, select hosting/CC license, and personally execute external upload.
