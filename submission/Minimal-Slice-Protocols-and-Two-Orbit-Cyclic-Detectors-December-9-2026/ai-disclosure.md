# AI-Assistance and Community Provenance Disclosure

- **Collective Author:** Goldbach-proof-society (following the community attribution norms of `CGandGameEngineLearner/goldbach-proofs`, Apache-2.0).
- **AI Assistance:** Both the upstream Lean 4 proof formalizations in `CGandGameEngineLearner/goldbach-proofs` and the synthesis, LaTeX typesetting, prior-art screening, and verification packaging of this manuscript involved substantial autonomous AI assistance under human direction and review.
- **Formal Verification Guarantee:** Every top-line theorem stated in `article.pdf` is independently kernel-checked by the Lean 4.36.0 type checker (Mathlib `fc4f59e5`) with zero `sorry`, zero `admit`, and `#print axioms` restricted exclusively to `[propext, Classical.choice, Quot.sound]`.
- **Scope & Non-Claims:** Establishes structural slice-detection and minimal-protocol theorems at density $n=3k+1$; makes no claim to resolve the general Lovász--Saks log-rank conjecture.
- **Explicit Individual Credit:** As recorded in the source header of `MinimalSliceProtocol.lean`, the rank-sized protocol sub-lemma and its supporting lemmas derive from **Hou Muyang**'s contribution in `CGandGameEngineLearner/goldbach-proofs` PR #88 (commit `94de74a4616ae7fb129c05b5a935bb51d6dbb7f6`, Apache-2.0).
