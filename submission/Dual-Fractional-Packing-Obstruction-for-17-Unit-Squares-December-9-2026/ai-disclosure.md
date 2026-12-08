# AI-Assistance and Community Provenance Disclosure

- **Collective Author:** Goldbach-proof-society (following the community attribution norms of `CGandGameEngineLearner/goldbach-proofs`, Apache-2.0).
- **AI Assistance:** Both the upstream Lean 4 proof formalizations in `CGandGameEngineLearner/goldbach-proofs` and the synthesis, LaTeX typesetting, prior-art screening, and verification packaging of this manuscript involved substantial autonomous AI assistance under human direction and review.
- **Formal Verification Guarantee:** Every top-line theorem stated in `article.pdf` is independently kernel-checked by the Lean 4.36.0 type checker (Mathlib `fc4f59e5`) with zero `sorry`, zero `admit`, and `#print axioms` restricted exclusively to `[propext, Classical.choice, Quot.sound]`.
- **Scope & Non-Claims:** Refutes single-point weighted piercing certificates at $s\ge 4.661$ and non-symmetric $0^\circ$--$45^\circ$ angle reduction; does not exclude compound-charge lower bounds above $4.661$.
