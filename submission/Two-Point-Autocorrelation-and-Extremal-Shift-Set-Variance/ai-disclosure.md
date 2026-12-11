# AI Contribution Disclosure

- **Authors listed:** Shaoxun Fang and AI Assistant (consistent with repository authorship convention; venue-specific author-list adjustments must be confirmed by Shaoxun Fang prior to external submission).
- **Role of AI assistance:** AI systems assisted with proof synthesis, algebraic/combinatorial structuring, LaTeX drafting, Python exact rational verification (`support/experiment.py`), and Lean 4.36.0 formalization of the 22 finite/algebraic declarations (`AutocorrelationAndShiftVariance.lean`).
- **Verification & responsibility:**
  - Machine-checked Lean 4 proofs (`auxiliary_only`, 22 declarations, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`) were verified by the Lean 4.36.0 kernel against Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
  - Exact rational certificates (`J >= 715/768`, `P_5 <= 32/31`, gap `(-1/31, 15/128)`, local identities for `2 < p <= 200`, Fejér bridge) were verified by deterministic standard-library Python code.
  - Infinite-series analytic limit theorems remain paper-proven and require independent human mathematical review prior to external submission.
  - No external submission, copyright transfer, or open-license selection has been executed by an AI agent.
