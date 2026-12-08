#!/usr/bin/env python3
"""Independent exact-arithmetic checks for HJSW two-periodic fold optimality."""
from itertools import combinations, product

def is_prime(n: int) -> bool:
    return n >= 2 and all(n % d != 0 for d in range(2, int(n**0.5) + 1))

def no_three_collinear(pts):
    for (x1, y1), (x2, y2), (x3, y3) in combinations(pts, 3):
        if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) == 0:
            return False
    return True

def hjsw_construction(p: int):
    h = (p - 1) // 2
    pts = []
    for x in range(1, p):
        y = pow(x, -1, p)
        ux = (x + h) % p
        ci = 1 if x > h else 0
        cj = 0 if y > h else 1
        for i in (0, 1):
            for j in (0, 1):
                if (i, j) != (ci, cj):
                    pts.append((ux + i * p, y + j * p))
    return pts

def main():
    primes = [p for p in range(3, 32) if is_prime(p)]
    for p in primes:
        pts = hjsw_construction(p)
        assert len(pts) == 3 * (p - 1), f"count mismatch at p={p}"
        assert no_three_collinear(pts), f"collinear triple found at p={p}"
    print(f"Attainment check PASS for all {len(primes)} odd primes p <= 31.")

    # Exhaustive check over all 16^4 masks and all shifts t for p = 5
    p = 5
    all_masks = [
        [c for bit, c in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))) if (m >> bit) & 1]
        for m in range(16)
    ]
    best = 0
    for t in range(p):
        fibres = [
            [((x + t) % p + i * p, pow(x, -1, p) + j * p) for i in (0, 1) for j in (0, 1)]
            for x in range(1, p)
        ]
        for m1, m2, m3, m4 in product(range(16), repeat=4):
            tot = m1.bit_count() + m2.bit_count() + m3.bit_count() + m4.bit_count()
            if tot <= best:
                continue
            pts = []
            for f, m in zip(fibres, (m1, m2, m3, m4)):
                for bit in range(4):
                    if (m >> bit) & 1:
                        pts.append(f[bit])
            if no_three_collinear(pts):
                best = tot
    assert best == 3 * (p - 1), f"unexpected max {best} at p=5"
    print(f"Exhaustive p=5 check (all 5 shifts x 16^4 masks) PASS: max = {best} = 3(p-1).")

if __name__ == "__main__":
    main()
