# AI-Assistance and Community Provenance Disclosure

- **Collective Author:** Goldbach-proof-society (following the community attribution norms of `CGandGameEngineLearner/goldbach-proofs`, Apache-2.0).
- **AI Assistance:** Both the upstream Lean 4 proof formalizations in `CGandGameEngineLearner/goldbach-proofs` and the synthesis, LaTeX typesetting, prior-art screening, and verification packaging of this manuscript involved substantial autonomous AI assistance under human direction and review.
- **Formal Verification Guarantee:** Every top-line theorem stated in `article.pdf` is independently kernel-checked by the Lean 4.36.0 type checker (Mathlib `fc4f59e5`) with zero `sorry`, zero `admit`, and `#print axioms` restricted exclusively to `[propext, Classical.choice, Quot.sound]`.
- **Scope & Non-Claims:** Establishes exact optimality of $3(p-1)$ within the HJSW two-periodic hyperbola fold family; makes no claim regarding the global no-three-in-line constant beyond this family.
