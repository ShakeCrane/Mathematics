# Critical-scale additive energy of short intervals of squares

Shaoxun Fang and AI Assistant — 8 December 2026

**Status: mathematical research candidate; independent review and priority search pending.**

## Main claim

For fixed lambda > 0, let A_n(lambda) = {j^2 : n <= j <= n + floor(lambda sqrt(n))}. If E*(A) is the nontrivial ordered additive energy, the manuscript proves on paper

  sum_{X <= n < 2X} E*(A_n(lambda))
    = C(lambda) X^(3/2) + O_lambda(X),

with an explicit finite divisor sum for C(lambda). The onset is exactly lambda = sqrt(8): the energy excess is identically zero at or below the threshold and has positive leading coefficient above it.

## Why this is not a reprint of the 2026 Sidon result

Garaev–Garayev–Konyagin (2026) establish the sharp Sidon threshold for squares in short intervals. This manuscript studies the average number of nontrivial ordered collisions above that threshold, not the threshold itself. The explicit coefficient and the O_lambda(X) mean-value error are the candidate contribution.

## Verification boundary

- The factor parametrization, CRT density, main integral, and asymptotic are supplied as a paper proof.
- support/experiment.py performs exact integer enumeration of factor pairs and windows for finite X. Floating point is used only to display C(lambda) and normalized ratios.
- No Lean top-line theorem is included.
- No independent human review or comprehensive priority search has been completed.
- The PDF has not yet been built; build/source/main.tex is the authoritative draft.

## Files

- build/source/main.tex — complete current manuscript draft.
- support/experiment.py — reproducible finite exact-count experiment.
- support/experiment.log — recorded output.
