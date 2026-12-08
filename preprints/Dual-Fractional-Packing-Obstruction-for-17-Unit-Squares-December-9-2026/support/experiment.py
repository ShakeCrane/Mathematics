#!/usr/bin/env python3
"""Exact rational verification of the 568-site angle-reduction counterexample."""
from fractions import Fraction

def main():
    s = Fraction(4661, 1000)
    cx, cy = Fraction(3, 2), Fraction(2, 1)
    a, b = Fraction(3, 5), Fraction(4, 5)
    assert a * a + b * b == 1
    assert abs(a) + abs(b) <= 2 * cx and abs(a) + abs(b) <= 2 * (s - cx)
    assert abs(a) + abs(b) <= 2 * cy and abs(a) + abs(b) <= 2 * (s - cy)

    hits = 0
    for n in range(8 * 71):
        j, r = divmod(n, 71)
        X = Fraction(3 * j, 5) - Fraction(2 * (r - 40), 25)
        Y = Fraction(4 * j, 5) + Fraction(3 * (r - 40), 50)
        u = a * (X - cx) + b * (Y - cy)
        v = -b * (X - cx) + a * (Y - cy)
        assert u == j - Fraction(5, 2)
        if abs(u) < Fraction(1, 2) and abs(v) < Fraction(1, 2):
            hits += 1
    assert hits == 0
    print("Exact rational check PASS: 568 sites yield 0 hits inside admissible (3/5, 4/5)-rotated square at (3/2, 2).")

if __name__ == "__main__":
    main()
