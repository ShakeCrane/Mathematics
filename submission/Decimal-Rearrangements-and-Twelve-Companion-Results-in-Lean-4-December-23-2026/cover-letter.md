Dear Editors / Moderators,

We submit the expository and formalization companion manuscript **"Decimal Rearrangements and Twelve Companion Results in Lean 4"** on behalf of **Goldbach-proof-society** (primary category: `math.NT`, cross-list: `math.CO, cs.LO`).

For which denominators n can one rearrange the digits of m and n to write the terminating decimal for m/n >= 1 for infinitely many m? We explain Neroli's criterion for numbers with nonzero last digit. Long division turns the differences of digit counts into a group, and two decimal carries determine the quotient group. We give explicit blocks for n = 24 (including the certified minimal solution 25011/24 = 1042.125 and a two-block infinite family starting at L = 10). Twelve companion results concern parity, distance graphs, finite tests and limits, polynomial differentiation, and partial recursive search. We match all thirteen statements to kernel-checked Lean 4 proofs from the Goldbach Proofs Center Manuscripts collection and specify which hypotheses the surrounding problems must supply.

We explicitly state that this manuscript is an **expository and formalization note**, not a claim of independent mathematical priority. Mathematical credit for the underlying theorems and source manuscripts belongs to Ziyu Neroli (who proved the decimal-rearrangement criterion and the three-page book counterexample, and authored the eleven-file Lean 4 development incorporated into `FractionClassification.lean`), Our Proof Project / Nero Ziyu Li and Zihao Shen, and Taoyu Zhu. Generative AI tools were used under human review to draft the exposition, verify literature references, run independent exact arithmetic checks, and build the Lean 4 audit harness.

All thirteen formal declarations are kernel-checked in Lean 4.36.0 (Mathlib `fc4f59e5`) with zero `sorry` and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Before any external preprint deposit, the uploader should confirm licensing permissions with Ziyu Neroli regarding the upstream `Some-conjectures` repository (which carries no explicit `LICENSE` file as of 23 December 2026).

Sincerely,
Goldbach-proof-society
