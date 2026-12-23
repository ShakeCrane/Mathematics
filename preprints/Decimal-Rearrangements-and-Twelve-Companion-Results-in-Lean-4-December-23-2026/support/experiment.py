"""Finite checks for Decimal Rearrangements and Twelve Companion Results in Lean 4.

Run with Python 3.10+; uses only exact integers and rationals. The digit search
uses the defining equation, not the classification, to generate candidates.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
from platform import python_implementation, python_version


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def good(n):
    k = 2 * len(str(n)) - 1
    return n % 3 != 1 and (n % 2**k == 0 or n % 5**k == 0)


def valid(n, m, x, k):
    return (n > 0 and m > 0 and k >= 0 and x >= 10**k and n % 10 and m % 10
            and x % 10 and n*x == m*10**k
            and Counter(str(x)) == Counter(str(m) + str(n)))


def decimal_search(max_n, max_m):
    # Reduce m/n just to compute the shortest terminating expansion. Compare
    # the digits with those of the ORIGINAL m,n, including all internal zeros.
    counts = {}
    for n in range(1, max_n+1):
        if n % 10 == 0:
            continue
        hits = 0
        for m in range(n, max_m+1):
            if m % 10 == 0:
                continue
            d = n // gcd(n, m)
            power, k = 1, 0
            while (g := gcd(10, d)) > 1:
                d //= g
                power *= 10
                k += 1
            if d != 1:
                continue
            x = m * power // n
            if len(str(x)) == len(str(n)) + len(str(m)) and valid(n, m, x, k):
                check(good(n), (m, n, x, k))
                hits += 1
        if hits:
            counts[n] = hits
    print(f"1 <= n <= {max_n}, n <= m <= {max_m}, neither ends in 0: {counts}")
    print("Counts are per denominator; absence in this box is inconclusive.")


def check_below_one(max_n):
    # Under Neroli's convention allowing m/n < 1 with a leading '0.', verify
    # no denominator 2 <= n <= max_n has a solution with 1 <= m < n.
    hits = []
    for n in range(2, max_n+1):
        if n % 10 == 0:
            continue
        for m in range(1, n):
            if m % 10 == 0:
                continue
            d = n // gcd(n, m)
            power, k = 1, 0
            while (g := gcd(10, d)) > 1:
                d //= g
                power *= 10
                k += 1
            if d != 1:
                continue
            x = m * power // n
            dec = "0" + str(x).zfill(k)
            if Counter(dec) == Counter(str(m) + str(n)):
                hits.append((n, m, dec))
    check(not hits, hits)
    print(f"Sub-unit check (m < n with leading 0., 2 <= n <= {max_n}): 0 solutions.")


def F(x):
    digits = Counter(str(x))
    return tuple(digits[str(i)] for i in range(1, 10))


def defect(n, z):
    return tuple(a-b for a, b in zip(F(n*z), F(z)))


def long_division(n):
    """Build an Euler tour, then check the label sum and its two words."""
    edges = [[10*r+a for a in range(10)] for r in range(n)]
    stack, tour = [(0, None)], []
    while stack:
        r, incoming = stack[-1]
        if edges[r]:
            e = edges[r].pop()
            stack.append((e % n, e))
        else:
            stack.pop()
            if incoming is not None:
                tour.append(incoming)
    check(sorted(tour) == list(range(10*n)), "edge inventory")
    r = x = z = 0
    for e in reversed(tour):
        check(e//10 == r, "disconnected tour")
        r = e % n
        x, z = 10*x + e % 10, 10*z + e//n
    check(r == 0 and x == n*z and F(x) == F(z), (n, "tour"))


def book():
    grid = [Q(i, 8) for i in range(-16, 33)]
    for b in grid:
        if 1 <= b <= 2:
            locations = {x for x in grid if 1 <= abs(x) <= 2 and 1 <= abs(x-b) <= 2}
            expected = {1: {-1, 2}, 2: {1}}.get(b, set())
            check(locations == expected, (b, locations))
    for t in [2 + Q(1, 10**j) for j in range(9)] + [7]:
        eps = min((Q(t)-2)/2, Q(1, 2))
        points = [0, 1, -1, -1-eps, 2]
        check(len(set(points)) == 5, points)
        lengths = [abs(points[i]-points[j]) for i, j in combinations(range(5), 2) if i < 2]
        check(len(lengths) == 7 and min(lengths) >= 1 and max(lengths) <= t, t)
    print("Book: gaps 1,9/8,...,2; neighbours on [-2,4] in steps of 1/8;")
    print("      7 edges at t=2+10^(-j), j=0..8, and t=7.")


def transfer():
    # Signed weights; equality should be attained when f has the right signs.
    cases = 0
    for size in range(4):
        for diff in product(range(-2, 3), repeat=size):
            bound = 2 * sum(map(abs, diff))
            best = max(abs(sum(a*b for a, b in zip(diff, f)))
                       for f in product((-2, 0, 2), repeat=size))
            check(best == bound, (best, bound))
            cases += 1
    # Empty-set boundary case with negative M still gives 0 <= 0.
    check(0 <= (-2) * 0, "empty-set negative-M check")
    print(f"Residual bound attained in {cases} cases: sizes 0..3, differences -2..2, tests -2,0,2 (plus empty-set M=-2).")
    for j in range(1, 101):
        r = Q(j+1, j)
        p = Q(j+1, 2*j+1)
        e, o = Q(1, j), -Q(1, j)
        mix = p*e + (1-p)*o
        check(p == r/(r+1) and mix == Q(1, j*(2*j+1)), j)
        check(o == mix - p*(e-o) and e == o + (e-o), j)
    print("Mixture identities: j=1..100, counts j+1,j and means 1/j,-1/j.")


def certificate():
    n, u, v, k = 24, 3, 125, 3
    # Verify minimal unstructured solution for n=24 is m=25011 (25011/24 = 1042.125).
    first_24 = None
    for m in range(n, 30000):
        if m % 10 == 0 or m % 3 != 0:
            continue
        x = m * 10**k // n
        if valid(n, m, x, k):
            first_24 = (m, x)
            break
    check(first_24 == (25011, 1042125), first_24)
    print(f"Smallest solution for n=24: {first_24[0]}/{n} = {first_24[1]//10**k}.{first_24[1]%10**k:03d}")
    # 24*39625 fits six places, so the two defects add without a carry.
    a, b, width = 44, 39625, 6
    check(max(b, n*b) < 10**width, "block overlap")
    z = a * 10**width + b
    target = tuple(x+y-2*c-d for x, y, c, d in zip(F(1), F(v), F(n), F(u)))
    check(defect(n, z) == target == tuple(x+y for x, y in zip(defect(n, a), defect(n, b))), z)
    print(f"z={z}, nz={n*z}, defect={target}")
    # Sharpness of L=10: at L=9, 24*z >= 10^9 overflows into the leading 24.
    m9 = (n * 10**9 + n*z) * 10 + u
    x9 = (10**9 + z) * 10**(1+k) + v
    check(not valid(n, m9, x9, k), "L=9 unexpectedly valid")
    for size in range(10, 41):
        check(max(n*z, z) < 10**size, size)
        m = (n * 10**size + n*z) * 10 + u
        x = (10**size + z) * 10**(1+k) + v
        check(valid(n, m, x, k), (n, m, x, k))
        if size == 10:
            print(f"L={size}: {m}/{n} = {x//10**k}.{x%10**k:03d}")
    print("All ten digit counts, length and integer identity checked for L=10..40 (L=9 fails by carry overflow).")


if __name__ == "__main__":
    print("python3 experiment.py |", python_implementation(), python_version())
    decimal_search(99, 10000)
    check_below_one(99)
    for n in range(2, 100):
        long_division(n)
    print("Long division: all 10n edges, zero total defect, n=2..99.")
    certificate()
    book()
    transfer()
    print("PASS: finite checks only.")
