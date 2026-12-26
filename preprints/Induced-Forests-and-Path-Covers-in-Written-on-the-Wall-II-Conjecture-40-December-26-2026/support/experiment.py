# SPDX-License-Identifier: Apache-2.0
"""Small certificate cross-checks for Conjecture 40. Standard library only."""
from itertools import combinations, product, permutations
from functools import reduce
from operator import or_
from pathlib import Path
import platform
import csv
import hashlib
import re
import sys

def bits(m):
    return [i for i in range(8) if (m >> i) & 1]

def pop(m):
    return m.bit_count()

def slots(path, u, v, cycle=False):
    def hit(m, i):
        return (m >> i) & 1
    edges = list(zip(path, path[1:]))
    if cycle:
        edges.append((path[-1], path[0]))
    good = [hit(u, i) & hit(v, j) | hit(v, i) & hit(u, j) for i, j in edges]
    if not cycle:
        good = [hit(u | v, path[0])] + good + [hit(u | v, path[-1])]
    return sum(x << i for i, x in enumerate(good))

def pairs(U, W, path, cycle=True):
    return [(u, v, slots(path, u, v, cycle)) for u, v in product(U, W)]

def within(ps, limit):
    small = [(u, v, s) for u, v, s in ps if pop(s) <= limit]
    for t in combinations(range(8), limit):
        e = sum(1 << i for i in t)
        block = {(u, v) for u, v, s in small if s & ~e == 0}
        if block:
            yield e, block

def support(block):
    return reduce(or_, (x for x, _ in block))

def split(x):
    return pop(x & 85), pop(x & 170)

def verify_cycle():
    D, Q, H, R = [], [], [], []
    for x in range(256):
        a, b = sorted(split(x))
        if (a, b) == (2, 2):
            D.append(x)
        if a >= 2 and a + b >= 5:
            Q.append(x)
            if a + b >= 6:
                H.append(x)
        if (a, b) == (1, 4):
            R.append(x)
    V = D + Q + R
    print('C8 masks D,Q,H,R,V', *map(len, (D, Q, H, R, V)))
    for family, low in ((V, 1), (Q, 2), (H, 3)):
        ps = pairs(family, V, list(range(8)))
        assert min(pop(s) for _, _, s in ps) >= low
        print('minimum guaranteed slots', low, 'pairs', len(ps))
        if low == 1:
            continue
        for _, block in within(ps, low):
            starts = {x for x, _ in block}
            assert len(starts) == 1
            miss = split(255 ^ starts.pop())
            assert max(miss) >= 2 if low == 2 else miss == (1, 1)
        if low == 2:
            for _, block in within(ps, 3):
                if support(block) < 255:
                    continue
                starts = {x for x, _ in block}
                assert any(all(min(split(x & y)) < 2 for x in starts for y in starts
                               if (x >> i) & 1 and (y >> j) & 1)
                           for i, j in combinations(range(8), 2))

    cube = pairs(Q, Q, list(range(8)))
    assert all(support(block) < 255 for _, block in within(cube, 3))
    print('cube pairs', len(cube), 'three-position test passed')

def acyclic(vertices, edges):
    roots = {v: v for v in vertices}
    for x, y in edges:
        if x in roots and y in roots:
            a, b = roots[x], roots[y]
            if a == b:
                return False
            roots = {k: a if z == b else z for k, z in roots.items()}
    return True

def has_ham_path(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    def dfs(u, mask, count):
        if count == n:
            return True
        for v in adj[u]:
            if not (mask & (1 << v)):
                if dfs(v, mask | (1 << v), count + 1):
                    return True
        return False
    return any(dfs(s, 1 << s, 1) for s in range(n))

def verify_local_degrees():
    cuts = [[(0,1),(2,3),(4,5),(6,7)], [(0,1),(1,2)], [(0,1),(1,2),(2,3)]]
    for name, missing, count in zip(('cube', 'P3', 'P4'), cuts, (61, 67, 49)):
        edges = [(x, y) for x, y in combinations(range(8), 2)
                 if (x-y) % 2 and (x,y) not in missing]
        ok = [m for m in range(256) if not any(
              acyclic(t+(8,), edges+[(i,8) for i in bits(m)]) for t in combinations(range(8),5))]
        assert len(ok) == count and min(map(pop, ok)) == 5
        if name == 'cube':
            assert all(min(split(m)) >= 2 for m in ok)
        print(name, 'masks surviving all five-sets', len(ok))

def verify_deleted():
    path = [0, 3, 4, 1, 6, 5, 2, 7]
    for d in [3, 4]:
        edges = [(x, y) for x, y in combinations(range(8), 2)
                 if (x-y) % 2 and not (x+1 == y < d)]
        assert all(tuple(sorted(e)) in edges for e in zip(path, path[1:]+path[:1]))
        U = []
        for x in range(256):
            if pop(x) < 5 or (d == 3 and min(split(x)) < 2):
                continue
            if d == 4:
                witnesses = [(0,1,2,4,6), (1,2,3,5,7)] + [(0,1,2,3,i) for i in range(4,8)]
                if any(acyclic(t+(8,), edges+[(i,8) for i in bits(x)]) for t in witnesses):
                    continue
            else:
                if pop(x & 82) <= 1 or (x & 2 and x & 5 != 5 and pop(x & 168) == 1):
                    continue
            U.append(x)
        ps = pairs(U, U, path)
        print('deleted P', d, 'masks', len(U), 'ordered pairs', len(ps))
        assert min(pop(s) for _,_,s in ps) >= 2
        for _, block in within(ps, 2):
            assert len(block) == 1 and max(split(255 ^ support(block))) >= 2
        for _, block in within(ps, 3):
            if support(block) == 255:
                assert d == 4 and all(x in (103,110,117,234) and x & 144 != 144 for x,_ in block)

def verify_seven():
    U = [x for x in range(128) if (x & 15) and (x & 112)
         and (pop(x & 15) >= 2 or x & 112 == 112)]
    W = [x for x in range(128) if pop(x & 126) >= 4]
    ps = pairs(U, U, [0,4,1,5,2,6,3], False)
    assert min(pop(s) for _,_,s in ps) >= 1
    for _, block in within(ps, 1):
        off = 127 ^ support(block)
        assert max(pop(off & 15), pop(off & 112)) >= 2
    for _, block in within(ps, 2):
        assert support(block) < 127 or all(x & 6 != 6 for x,_ in block)
    short = pairs(W, W, [1,4,2,5,3,6], False)
    assert min(pop(s) for _,_,s in short) >= 3
    print('seven-vertex and isolated-vertex masks', len(U), len(W), 'pairs', len(ps), len(short))

def examples():
    # Exhaust the 4-by-3 incidence matrices, retaining the first applicable outcome.
    outcomes = [0, 0, 0]
    for m in range(4096):
        E = {(i, j+4) for i in range(4) for j in range(3) if m >> (3*i+j) & 1}
        if any(not (m >> (3*i) & 7) for i in range(4)):
            outcomes[0] += 1
        elif any(acyclic(t, E) for t in combinations(range(7), 6)):
            outcomes[1] += 1
        else:
            assert any(all((a[i], b[i]) in E and (a[i+1], b[i]) in E for i in range(3))
                       for a in permutations(range(4)) for b in permutations(range(4,7)))
            outcomes[2] += 1
    print('4 by 3: zero row, forest, remaining path', outcomes)
    # Mixed and monochromatic contacts, using the nine printed columns.
    for i, j in zip('1357 2468 357 357 1357 2468 257 257 1357'.split(),
                    '2468 357 2468 1468 468 157 1468 1368 268'.split()):
        I, J = list(map(int, i)), list(map(int, j))
        mixed, same = list(product(I,J)), list(combinations(I,2))+list(combinations(J,2))
        def separated(a, b):
            return all(abs(x-y) >= 2 for x,y in product(a,b))
        for a, b, c in product(mixed, mixed+same, same):
            assert not (separated(a,b) and separated(a,c) and separated(b,c))
    print('nine attachment columns checked for q = 1 and 2')
    # Single-vertex boundary K_1 fails (W): p = b = f = 1, so p + b + 1 = 3 > 2 = 2f.
    assert 1 + 1 + 1 > 2 * 1
    print('K1 boundary fails (W): p=b=f=1, 3 > 2')
    # Balanced K_{k,k} sharpness for k = 1,...,5 (covering f = 2,...,6).
    for k in range(1, 6):
        E = list(product(range(k), range(k, 2*k)))
        assert acyclic(list(range(k+1)), E)
        assert all(not acyclic(t, E) for t in combinations(range(2*k), k+2))
        assert 1 + 2 * k + 1 == 2 * (k + 1)
    print('balanced sharp examples checked for k = 1,...,5')
    # Sharpness witness for Theorem 1.3: connected (4,5)-bipartite with f = 7, p = 2.
    # Parts: A = {0,1,2,3}, B = {4,5,6,7,8}; edges: K_{3,3} on {1,2,3}x{4,5,6} plus (0,4),(0,7),(0,8).
    sharp45_edges = [(a, b) for a in (1, 2, 3) for b in (4, 5, 6)] + [(0, 4), (0, 7), (0, 8)]
    adj = {v: set() for v in range(9)}
    for u, v in sharp45_edges:
        adj[u].add(v)
        adj[v].add(u)
    seen, stack = {0}, [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    assert len(seen) == 9
    f_max = max(len(t) for r in range(1, 10) for t in combinations(range(9), r)
                if acyclic(t, sharp45_edges))
    assert f_max == 7
    assert not has_ham_path(9, sharp45_edges)
    cover = ([7, 0, 8], [1, 4, 2, 5, 3, 6])
    for path in cover:
        assert all(path[i + 1] in adj[path[i]] for i in range(len(path) - 1))
    assert set(cover[0]) | set(cover[1]) == set(range(9))
    assert set(cover[0]).isdisjoint(cover[1])
    print('sharp (4,5)-bipartite witness verified: connected, f=7, no Ham path, p=2')

def code(s):
    # Preserve columns and newlines. Comments can nest. Ignore delimiters in strings.
    out=list(s)
    depth=0
    i=0
    while i<len(s):
        j=i
        if s.startswith('/-',i):
            depth=1
            i+=2
            while depth:
                assert i<len(s)
                if s.startswith('/-',i): depth+=1; i+=2
                elif s.startswith('-/',i): depth-=1; i+=2
                else: i+=1
        elif s.startswith('--',i):
            start=s.find('\n',i)
            i=len(s) if start<0 else start
        elif s[i]=='"':
            i+=1
            while s[i]!='"': i+=2 if s[i]=='\\' else 1
            i+=1
        else: i+=1; continue
        out[j:i]=['\n' if x=='\n' else ' ' for x in s[j:i]]
    return ''.join(out)

def names(s):
    scope=[]
    for line in s.splitlines():
        m=re.match(r'^(namespace|section|end)\b\s*(\S*)',line)
        if m:
            if m[1]=='end': scope.pop()
            else: scope.append(m[2] if m[1]=='namespace' else '')
        m=re.match(r'^(?:protected\s+)?(?:theorem|lemma)\s+([\w.\x27]+)',line)
        if m: yield '.'.join([x for x in scope if x]+[m[1]])

def inventory(root):
    logs={}
    for f in sorted((root/'logs').glob('verify*')):
        s=f.read_text(errors='replace')
        ax=re.findall(r"^'([^ \n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s,re.M)
        ok=all(not a or {x.strip() for x in a.split(',')}<={'propext','Classical.choice','Quot.sound'} for _,a in ax)
        if re.search(r'error[:(]|FAIL:|sorryAx|declaration uses .sorry',s): state='error'
        elif not ok: state='unresolved-axiom-name'
        elif ('PASS: Lean 4.36.0 compile & axiom whitelist clean' in s and ax
              and 'PASS: Static policy guard clean' in s): state='gb-pass'
        else: state='other'
        logs[f]=({a for a,b in ax},state)
    print('module\tlines\tsha256\tstatus\tlog\taudited\tpublic\tdeclarations\tpass_log_sha256\tunprinted_on_pass')
    for f in sorted((root/'proof').glob('*.lean')):
        raw=f.read_bytes()
        s=code(raw.decode())
        ns=list(names(s))
        bad=re.findall(r'\b(sorry|admit|sorryAx|native_decide|axiom|opaque|unsafe)\b',s)
        ls=[(len(a),f2,st) for f2,(a,st) in logs.items() if a and a<=set(ns)]
        if ls:
            n,l,st=max(ls,key=lambda row:(f.stat().st_mtime<=row[1].stat().st_mtime,row[0],-abs(row[1].stat().st_mtime-f.stat().st_mtime)))
            if l.stat().st_mtime < f.stat().st_mtime: st='stale'
            log=l.name
        else: n,log,st=0,'-','unmatched'
        if not ls and f.name.endswith('StrongPairHallK5.lean'):
            log='verify_strong_pair_hall_k5.log'
        if bad: st='token-'+','.join(sorted(set(bad)))
        digest,missing='-','-'
        if st=='gb-pass':
            digest=hashlib.sha256(l.read_bytes()).hexdigest()
            missing=' '.join(x for x in ns if x not in logs[l][0]) or '-'
        print(f.name,len(raw.splitlines()),hashlib.sha256(raw).hexdigest(),st,log,
              n,len(ns),' '.join(ns),digest,missing,sep='\t')

if __name__ == '__main__':
    if len(sys.argv) > 1:
        if len(sys.argv) != 3 or sys.argv[1] != '--inventory':
            raise SystemExit('Usage: experiment.py [--inventory SOURCE_ROOT]')
        root = Path(sys.argv[2])
        if not (root/'proof').is_dir() or not (root/'logs').is_dir():
            raise SystemExit('Expected proof/ and logs/')
        inventory(root)
        sys.exit(0)
    if not __debug__:
        raise RuntimeError('Run without -O')
    print('python3 experiment.py / Python', platform.python_version())
    with Path(__file__).with_name('inventory.tsv').open(encoding='utf-8') as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    for status in sorted({r['status'] for r in rows}):
        group = [r for r in rows if r['status'] == status]
        print(status, 'modules', len(group), 'lines', sum(int(r['lines']) for r in group),
              'public', sum(int(r['public']) for r in group))
    passed = [r for r in rows if r['status'] == 'gb-pass']
    assert len(rows) == 164 and sum(int(r['lines']) for r in rows) == 87917
    assert len(passed) == 123 and sum(int(r['audited']) for r in passed) == 543
    assert len(set(r['pass_log_sha256'] for r in passed)) == 123
    assert all(len(r['declarations'].split()) == int(r['public']) for r in rows)
    for r in passed:
        missing = set() if r['unprinted_on_pass'] == '-' else set(r['unprinted_on_pass'].split())
        assert missing <= set(r['declarations'].split())
        assert int(r['public']) - len(missing) == int(r['audited'])
    full = [r for r in passed if r['unprinted_on_pass'] == '-']
    print('all public names printed', len(full), 'modules', sum(int(r['lines']) for r in full),
          'lines', sum(int(r['public']) for r in full), 'declarations')
    verify_cycle()
    verify_local_degrees()
    verify_deleted()
    verify_seven()
    examples()
    print('All finite cross-checks passed.')
