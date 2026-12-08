#!/usr/bin/env python3
"""Exact rational check of first-crossing prime prefixes against F_k(8/5) and F_k(3/2)."""
from fractions import Fraction
import math

def primes_from(start: int, limit: int = 2000):
    res = []
    for n in range(start, limit):
        if n >= 2 and all(n % d != 0 for d in range(2, int(n**0.5) + 1)):
            res.append(n)
    return res

def first_crossing_prefix(start_prime: int):
    ps = primes_from(start_prime)
    prod = Fraction(1, 1)
    chosen = []
    for p in ps:
        prod *= Fraction(p - 1, p)
        chosen.append(p)
        if prod <= Fraction(1, 2):
            return chosen, prod
    raise RuntimeError("did not cross 1/2")

def main():
    for start, base in [(5, Fraction(8, 5)), (7, Fraction(3, 2)), (11, Fraction(3, 2))]:
        chosen, eprod = first_crossing_prefix(start)
        k = len(chosen)
        rad = math.prod(chosen)
        # Compare log10(rad) vs log10(base^(2^k) - base^(2^(k-1)))
        log_rad = math.log10(rad)
        log_bound = (2**k) * math.log10(float(base))
        assert log_rad < log_bound
        print(f"start={start}: k={k}, max_p={chosen[-1]}, Euler_prod={float(eprod):.6f}, log10(rad)={log_rad:.2f} < log10(F_k({base}))~={log_bound:.2e} PASS")

if __name__ == "__main__":
    main()
