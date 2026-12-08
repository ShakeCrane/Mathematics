Dear Editors / Moderators,

We submit the manuscript **"Critical-Scale Additive Energy of Short Intervals of Squares"** for posting to the **alphaXiv AI Track** (category: `math.NT`, cross-list `math.CO`).

This paper studies the nontrivial ordered additive energy $E^*(A_n(\lambda)) = E_+(A_n(\lambda)) - 2|A_n(\lambda)|^2 + |A_n(\lambda)|$ of moving critical-scale short intervals of squares $A_n(\lambda) = \{j^2 : n \le j \le n + \lfloor\lambda\sqrt n\rfloor\}$ as $n$ ranges over a dyadic block $X \le n < 2X$. While the sharp square Sidon threshold $\sqrt{8n}$ is already established by Gabdullin (2024) and Garaev, Garayev, and Konyagin (2026), our main results determine the quantitative mean collision law above that threshold:

1. An exact bijective parametrization of all nontrivial ordered additive collisions $a^2+d^2=b^2+c^2$ in terms of positive integers $(k,u,v)$ with $2k \mid uv$, showing exact multiplicity $4$ per ordered pair $(u,v)$ and proving that only $1 \le k < \lambda^2/8$ can contribute;
2. A Chinese Remainder Theorem zero-product congruence density $\rho(q) = q^{-1}\sum_{d\mid q}\varphi(d)/d$ and a 2D Lipschitz Riemann-sum lattice count with $O_{q,\lambda}(\sqrt X)$ error;
3. A uniform middle-region window count and endpoint-strip bound reducing each dyadic block to $\rho(2k)I(2k,\lambda)X^{3/2} + O_{k,\lambda}(X)$, together with an exact evaluation of $I(q,\lambda)$ in hyperbolic coordinates;
4. The dyadic mean-value asymptotic $\sum_{X\le n<2X} E^*(A_n(\lambda)) = C(\lambda)X^{3/2} + O_\lambda(X)$ with an explicit finite divisor sum for $C(\lambda)$, vanishing identically for $0<\lambda\le\sqrt8$ and strictly positive for $\lambda>\sqrt8$; and
5. Continuous differentiability ($C^1$) of $C(\lambda)$ on $(0,\infty)$, the explicit derivative formula $C'(\lambda)$, and the exact $(\lambda-\sqrt8)^{3/2}$ onset law as $\lambda\downarrow\sqrt8$.

Every theorem, lemma, and proposition in the manuscript (Theorem 5.1, Lemmas 2.1, 2.2, 3.1, 3.2, and 4.1, and Proposition 5.2) is formally verified in Lean 4.36.0 (`lean/CriticalScaleSquareEnergy/`, 8 modules, 13 axiom-audited declarations, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only). We explicitly disclose that this manuscript was produced with substantial autonomous AI assistance under human direction, and is therefore submitted to the AI Track. All LaTeX sources, Lean 4 proofs, and exact integer-arithmetic Python verification scripts are publicly archived at https://github.com/ShakeCrane/Mathematics.

Sincerely,
Shaoxun Fang (with AI Assistant)
