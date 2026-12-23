"""Reproduce the tables with rational arithmetic and test the graph construction."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from platform import python_implementation, python_version


def require(truth, label):
    if not truth:
        raise ArithmeticError(label)


def decimals(x, digits=9, up=False):
    if x < 0:
        return "-" + decimals(-x, digits, not up)
    scale = 10**digits
    n = -((-x * scale) // 1) if up else (x * scale) // 1
    return f"{n // scale}.{n % scale:0{digits}d}"


def tail(p, d):
    return (1 + (d - 1)*p) * (1 - p)**d


def potential(p, d):
    return (d + 2/p - 2) * (1 - p)**d


def bounds(n, m, leaves, twos, p):
    return p*n + m*potential(p, 3) + (1-p)*leaves + tail(p, 2)*twos


def reductions():
    print("q   k   cap    linear test A*m <= B*n+C    max n")
    # The same reciprocal parameters as Bands.lean.
    caps = [3, 4, 6, 15, 17, 17, 17, 17, 8, 5, 4, 3, 2, 2]
    for q, cap in enumerate(caps, 4):
        k = 3 if q <= 6 else 4 if q <= 10 else 5 if q <= 14 else 6
        A = k**3*(q+2) - (2*k+1)*(k-1)**3
        B, C = k*k, 2*(k-1)*k*k
        possible = []
        for j in range(2, 7):
            p = Q(1, j)
            coeff = q+2 - 4*(q-2)*p - potential(p, 3)
            if coeff > 0:
                possible.append((8*p+2*(1-p)) // coeff)
        require(min(possible) == cap, ("multiplicity cap", q))
        nmax = 4*(q-2)*cap+8
        require(nmax <= 620, ("order cap", q))
        print(f"{q:2}  {k:2}  {cap:4}         {A:4} {B:4} {C:4}         {nmax:4}")
    for q, expected in [(16, [116, 120]), (17, [128])]:
        orders = [n for n in range(4, 8*(q-2)+9, 4)
                  if all(bounds(n, 2, 2, 0, Q(1, j)) >= 2*(q+2) for j in range(2, 7))]
        require(orders == expected, ("reciprocal order list", q))
        print("q", q, "orders after reciprocal tests", orders)
    p = Q(2, 11)
    v16 = bounds(116, 2, 2, 0, p)
    require(v16 < 36, "q16")
    print("q=16 n=116 p=2/11 worst bound", v16, "< 36")
    p = Q(4, 23)
    for leaves in range(3):
        v = bounds(128, 2, leaves, 2-leaves, p)
        print("q=17 n=128 p=4/23 leaves", leaves, "bound", v)
        require((v < 38) == (leaves < 2), "leaf count")
    gap = v - 38

    def saving(d):
        return (d-1)*p*(1-p)**d

    print("gap", gap, decimals(gap), "rounded down")
    for label, value in [("min single 2..35", min(map(saving, range(2, 36)))),
                         ("shared at 36", tail(p, 36)), ("two at 40", 2*saving(40))]:
        require(value > gap, label)
        print(label, decimals(value), "rounded down, exceeds gap")
    for p in [Q(1, k) for k in range(2, 7)] + [Q(2, 11), Q(4, 23)]:
        for d in range(128):
            require(potential(p, d)-potential(p, d+1) == tail(p, d), (p, d))
    print("Telescoping checked at 7 parameters and degrees 0..127")


def minimum_interval(d):
    # The sign change to the right of 1/(d+1) is the interior minimum.
    def derivative(p):
        return 1 - (1-p)**(d-1)*(1+(d*d-1)*p)

    lo, hi = Q(1, d+1), Q(1)
    require(derivative(lo) < 0 < derivative(hi), d)
    for _ in range(56):
        mid = (lo+hi)/2
        if derivative(mid) >= 0:
            hi = mid
        else:
            lo = mid
    lower = lo + (1+(d-1)*lo)*(1-hi)**d
    upper = lo + tail(lo, d)
    require(0 <= upper-lower < Q(1, 10**13), d)
    return lower, upper


def comparison():
    # BJ16, arXiv:1612.08301v1, Table 1, row "Our result", d=6..26.
    # Use the printed decimals as input data. The first three entries use max-cut.
    bj = [50000]*3 + [49754, 46682, 44016, 41702, 39679, 37957,
                      36459, 35117, 33914, 33385, 33052, 32762,
                      32505, 32277, 32074, 31891, 31726, 31574,
                      31436, 31309, 31192]
    print("Degree   tabular   Bernoulli interval (outward rounding, 56 bisections)")
    left = right = Q(0)
    for d, num in enumerate(bj, 3):
        l, u = minimum_interval(d)
        ref = Q(num, 100000)
        require(u < ref if d >= 11 else l > ref, ("crossing", d))
        print(f"{d:2}      {decimals(ref, 5)}   [{decimals(l)}, {decimals(u, up=True)}]")
        left += min(ref, l)
        right += min(ref, u)
        if d >= 10 and (d+6) % 4 == 0:
            q = (d+6)//4
            # Sensitivity to a uniform one-unit perturbation in the last decimal.
            err = Q(5, 100000)
            require(right+err < q if q == 4 else left-err > q, ("comparison", q))
            print("q", q, "sum", decimals(left), decimals(right, up=True),
                  "difference", decimals(left-q), decimals(right-q, up=True))
    # Extend to q = 9 (d = 27..30): beta_d < 0.21 < 0.30803 (BJ16 at d = 30).
    for d in range(27, 31):
        l, u = minimum_interval(d)
        require(u < Q(1, 4), ("subquarter", d))
        print(f"{d:2}      >0.30     [{decimals(l)}, {decimals(u, up=True)}]")
        left += l
        right += u
    err = Q(5, 100000)
    require(right+err < 9, ("comparison", 9))
    print("q 9 sum", decimals(left), decimals(right, up=True),
          "difference", decimals(left-9), decimals(right-9, up=True))


def connected(adj):
    seen = {0}
    stack = [0]
    while stack:
        for w in adj[stack.pop()] - seen:
            seen.add(w)
            stack.append(w)
    return len(seen) == len(adj)


def ring(q, m):
    k = 4*q-8
    require(m % 2 == 0 and m > k+2, "circulant parameters")
    adj = [set() for _ in range(k*m)]

    def edge(u, v):
        require(u != v and u not in adj[v], "simple")
        adj[u].add(v)
        adj[v].add(u)

    for i in range(k):
        d, offset = i+3, i*m
        for j in range(m):
            for r in range(1, d//2+1):
                if (j, r) != (0, 1):
                    edge(offset+j, offset+(j+r) % m)
            if d % 2 and j < m//2:
                edge(offset+j, offset+j+m//2)
        edge(offset+1, (offset+m) % (k*m))
    degrees = sorted(map(len, adj))
    require(connected(adj) and len(adj) % 4 == 0, "connected, admissible")
    require(degrees[len(adj)//4-1] == q and min(degrees) == 3, "quartile")
    require(Counter(degrees) == {i+3: m for i in range(k)}, "profile")
    print("Ring q", q, "m", m, "n", len(adj), "degree range", (3, k+2))
    return adj


def small_check():
    # For the smallest test, restore each original graph and enumerate its subsets.
    m, q = 12, 4
    adj = ring(q, m)
    minima = []
    for index in range(4*q-8):
        base = index*m
        block = [{y-base for y in adj[base+x] if base <= y < base+m} for x in range(m)]
        cut = [s.copy() for s in block]
        block[0].add(1)
        block[1].add(0)
        require(connected(block) and all(len(s) == index+3 for s in block), index)
        # Both exterior neighbours are assumed available. Check the one-endpoint repair.
        def valid(D, outside):
            return all(x in D or len(neighbours & D) + int(outside and x < 2) >= 2
                       for x, neighbours in enumerate(cut if outside else block))

        best = m
        for r in range(m+1):
            for choice in combinations(range(m), r):
                D = set(choice)
                if valid(D, False):
                    best = min(r, best)
                if valid(D, True):
                    require(valid(D | {0}, False), "repair")
        minima.append(best)
    print("Block minima", minima, "ring lower bound", sum(minima)-len(minima))
    print("Local repair tests", len(minima)*2**m)
    for q in range(5, 9):
        ring(q, 4*q-4)


def sharp_rings():
    # Exact two-domination checks for cyclic rings of K_4 (d=3) and K_{4,4} (d=4).
    def exact_gamma2(adj):
        n = len(adj)
        for r in range(1, n+1):
            for comb in combinations(range(n), r):
                mask = 0
                for v in comb:
                    mask |= 1 << v
                if all((mask & (1 << v)) or (adj[v] & mask).bit_count() >= 2 for v in range(n)):
                    return r
        return n

    def switch_copies(block, a, b, copies):
        h = len(block)
        adj = [0] * (copies * h)
        for idx in range(copies):
            off = idx * h
            for u in range(h):
                for v in range(u+1, h):
                    if (block[u] & (1 << v)) and not (u == a and v == b):
                        adj[off+u] |= 1 << (off+v)
                        adj[off+v] |= 1 << (off+u)
            nxt = ((idx + 1) % copies) * h
            adj[off+b] |= 1 << (nxt+a)
            adj[nxt+a] |= 1 << (off+b)
        sets = [{v for v in range(len(adj)) if adj[u] & (1 << v)} for u in range(len(adj))]
        require(connected(sets), "sharp ring connected")
        return adj

    k4 = [0b1110, 0b1101, 0b1011, 0b0111]
    for copies in (2, 3):
        g = switch_copies(k4, 0, 1, copies)
        require(all(x.bit_count() == 3 for x in g), "k4 3-regular")
        val = exact_gamma2(g)
        require(val == 2 * copies, ("k4 ring", copies, val))
        print(f"Sharp ring K4 copies {copies} n {4*copies} gamma2 {val}")
    k44 = [0b11110000]*4 + [0b00001111]*4
    g = switch_copies(k44, 0, 4, 2)
    require(all(x.bit_count() == 4 for x in g), "k44 4-regular")
    val = exact_gamma2(g)
    require(val == 8, ("k44 ring", 2, val))
    print("Sharp ring K4,4 copies 2 n 16 gamma2", val)


if __name__ == "__main__":
    print("Command: python3 experiment.py")
    print(python_implementation(), python_version(), "standard library, exact rational arithmetic")
    reductions()
    comparison()
    small_check()
    sharp_rings()
    print("All finite checks passed.")
