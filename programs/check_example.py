"""Section 2: the orthogonal polygon with 20 corners and 3 holes that needs 6 guards of one sign, for either sign.
Checks the polygon, its quads, the twelve points and the table of the paper; prints the table. usage: check_example.py [tex]"""
import sys
from itertools import combinations
from polygons import F, diagonals, example, tau

P, quads, points = example()
P.check()
P.check_quads(quads)
C = P.corner
assert (P.n, P.h, P.area2) == (20, 3, 108)

# the exterior inside the box [0,12] x [0,7]: five open rectangles
X = [(1, 11, 1, 2), (10, 11, 1, 5), (4, 6, 3, 5), (7, 9, 4, 6), (0, 3, 4, 7)]
for i in range(24):
    for j in range(14):
        p = (F(2*i+1, 4), F(2*j+1, 4))
        assert (P.where(p) == -1) == any(a < p[0] < b and c < p[1] < d for a, b, c, d in X)


def inside(p, q, r):
    """the length (as a part of the segment pq) that lies in the open rectangle r, and its middle"""
    lo, hi = F(0), F(1)
    for k in (0, 1):
        d, a, b = q[k]-p[k], r[2*k], r[2*k+1]
        if d == 0:
            if not a < p[k] < b:
                return 0, None
        else:
            s, t = sorted((F(a-p[k])/d, F(b-p[k])/d))
            lo, hi = max(lo, s), min(hi, t)
    m = (lo+hi)/2
    return max(hi-lo, 0), (p[0]+m*(q[0]-p[0]), p[1]+m*(q[1]-p[1]))


num = lambda v: str(v[1]) if v[0] == '+' else '%d-' % v[1]
tex = lambda v: str(v[1]) if v[0] == '+' else r'\m{%d}' % v[1]
frac = lambda x: str(x) if x.denominator == 1 else r'\frac{%d}{%d}' % (x.numerator, x.denominator)
for w, q in zip(points, quads):
    assert P.where(w) == 1 and P.seen_from(w) == set(q)
    rows = [[] for _ in X]
    for v in sorted(C):
        if v not in q:
            hit = [inside(w, C[v], r) for r in X]
            i = max(range(5), key=lambda i: hit[i][0])
            assert hit[i][0] > 0 and P.where(hit[i][1]) == -1
            rows[i].append(v)
    if len(sys.argv) > 1:
        print(r'$%s$ & $(%s,%s)$ & %s\\' % (r'\;'.join(map(tex, q)), frac(w[0]), frac(w[1]),
              r';\ \ '.join('$X_%d$: $%s$' % (i+1, r',\,'.join(map(tex, r))) for i, r in enumerate(rows) if r)))
    else:
        print('(%s, %s)' % w, 'seen from', ' '.join(map(num, q)), '|', '; '.join('X%d: %s' % (i+1, ' '.join(map(num, r))) for i, r in enumerate(rows) if r))
if len(sys.argv) == 1:
    E = {s: {frozenset(v[1] for v in e) for e in diagonals(quads, s)} for s in '+-'}
    common = [(1, 2), (2, 3), (3, 4), (4, 5), (5, 1), (6, 7), (7, 8), (8, 9), (9, 10)]
    assert E['+'] == {frozenset(e) for e in common+[(1, 6), (2, 10), (3, 8)]}
    assert E['-'] == {frozenset(e) for e in common+[(5, 6), (1, 10), (4, 10)]}
    six = {'+': (1, 2, 4, 7, 8, 9), '-': (1, 2, 4, 6, 7, 9)}
    assert all(set(e) & set(six[s]) for s in '+-' for e in E[s])
    five = [('+', 1), ('+', 7), ('+', 9), ('-', 2), ('-', 4)]
    assert all(set(q) & set(five) for q in quads)
    assert not any(all(set(q) & set(c) for q in quads) for c in combinations(C, 4))
    # black and white (Section 5): a corner is black if the edge that leaves it is horizontal; here these are the positive corners
    assert {v[0] for v, w in P.edges if C[v][1] == C[w][1]} == {'+'}
    print('n = 20, h = 3, floor((n+h)/4) = 5; positive guards needed:', tau(diagonals(quads, '+')), ' negative guards needed:', tau(diagonals(quads, '-')), ' guards of any sign needed: 5')
