"""Section 4: the polygons R(m, k), m blocks and a corridor of k pieces.
Checks the polygons and their quads, the points and the corners that see them, the statements about blocks and doors used
in the proof, and the number of guards."""
from polygons import BLOCK, F, POINTS, chain, diagonals, tau

H, K, L, INF = (2, 3, 0, 7), (4, 6, 1, 8), (0, 1, 4, 8), 10**6


def meets(p, q, r):
    """does the segment pq meet the open rectangle r = (x0, x1, y0, y1)?"""
    lo, hi = F(0), F(1)
    for k in (0, 1):
        d, a, b = q[k]-p[k], r[2*k], r[2*k+1]
        if d == 0:
            if not a < p[k] < b:
                return False
        else:
            s, t = sorted((F(a-p[k])/F(d), F(b-p[k])/F(d)))
            lo, hi = max(lo, s), min(hi, t)
    return lo < hi


# ---- the table: which rectangle blocks which corner of the same block (block coordinates)
own = {('+' if s == '+' else '-', str(j)): [c] for (s, j), c in BLOCK.items()}
own['+', "2'"] = [(0, 2), (0, 4)]                 # corner 2 of the block before; the second place is the one in the first block
own['-', "1''"] = [(7, 1), (6, 1)]                # corner 1 of the block after; the second place is the one in the last block
quads = [['-1', "+2'", '-2', '+1'], ['-2', '+2', '-3', '+1'], ['-3', '+2', "-1''", '+3'], ['-3', '+3', '-4', '+4'], ['-5', '+4', '-4', '+5'], ['+5', '-1', '+1', '-5']]
for i, (w, q) in enumerate(zip(POINTS, quads)):
    out = {}
    for (s, j), places in sorted(own.items()):
        if s+j not in q:
            name = [n for n, r in (('H', H), ('K', K), ('L', L)) if all(meets(w, c, r) for c in places)]
            assert name, (i, s, j)
            out.setdefault(name[0], []).append(s+j)
    print('w%d' % (i+1), '(%s, %s)' % w, 'seen from', ' '.join(q), '|', '; '.join('%s: %s' % (n, ' '.join(v)) for n, v in sorted(out.items())))

# ---- the doors: the ends of the doors are enough, because the rectangles are convex and the points of a door lie between them
left, right = [(0, 2), (0, 4)], [(6, -1), (6, 1)]
for i, (door, r) in {2: (left, H), 3: (left, H), 4: (left, H), 5: (left, H), 6: (left, L)}.items():
    assert all(meets(POINTS[i-1], (door[0][0], door[0][1]+F(t, 20)*(door[1][1]-door[0][1])), r) for t in range(21))
for i, r in {1: H, 4: K, 5: H, 6: H}.items():
    assert all(meets(POINTS[i-1], (6, -1+F(t, 10)), r) for t in range(21))
slope = lambda p, q: F(q[1]-p[1])/F(q[0]-p[0])
assert slope(POINTS[0], (0, 2)) == -4
for i in (2, 3):
    p = POINTS[i-1]
    s = [slope(p, (6, -1)), slope(p, (6, 1)) if i == 3 else slope(p, (3, 0))]   # the point w2 looks below the hole
    print('w%d looks through the right door with slopes from %s to %s' % (i, *s), '; heights at x = 6 and 8:', [str(p[1]+a*(x-p[0])) for a in s for x in (6, 8)])
    assert all(-3 < p[1]+a*(x-p[0]) < 4 for a in s for x in (6, 8))

# ---- the polygons
for m, k in [(m, 0) for m in range(1, 6)]+[(m, k) for m in (1, 2, 3) for k in range(1, 7)]:
    P, quads, points = chain(m, k)
    P.check()
    P.check_quads(quads)
    assert (P.n, P.h) == (10*m+2+2*k, m)
    for w, q in zip(points, quads):
        assert P.where(w) == 1 and P.seen_from(w) == set(q)
    E = {s: [frozenset(e) for e in diagonals(quads, s)] for s in '+-'}
    for i in range(1, m+1):                                                   # the 5-cycles and the paths
        assert all(frozenset(((s, j, i), (s, j % 5+1, i))) in E[s] for s in '+-' for j in range(1, 6))
    assert all(frozenset(((s, 0, j), (s, 0, j+1))) in E[s] for s in '+-' for j in range(1, k))
    assert {v[0] for v, w in P.edges if P.corner[v][1] == P.corner[w][1]} == {'-'}        # negative = black
    t = [tau(diagonals(quads, s)) for s in '+-']
    b = (P.n+2*P.h-2)//4
    assert t[0] == b == 3*m+k//2 and t[1] == (P.n+2*P.h)//4 and sum(t) <= len(quads)
    print('m = %d, k = %d: n = %d, h = %d; positive %d, negative %d; floor((n+2h-2)/4) = %d, floor((n+h)/4) = %d' % (m, k, P.n, P.h, *t, b, (P.n+P.h)//4))
