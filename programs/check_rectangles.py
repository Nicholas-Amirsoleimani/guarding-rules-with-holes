"""Section 6, "Disjoint maximal rectangles": checks the polygons, Table 4, the points and every number of the section.
usage: python3 check_rectangles.py            all checks (a minute or two)
       python3 check_rectangles.py --fault    control: plants eight faults, one after the other; each of them must be found
Only whole numbers and fractions. The program reads no files; all coordinates are below."""
import sys
from fractions import Fraction as F
from itertools import combinations, product


class Wrong(Exception):
    pass


def need(ok, text):
    if not ok:
        raise Wrong(text)


# ---------------------------------------------------------------- the coordinates of the section
HALF = F(1, 2)
# Y: 13 squares, 1 hole
Y = dict(
    outer=[(0, 0), (4, 0), (4, 3), (3, 3), (3, 4), (2, 4), (2, 5), (1, 5), (1, 4), (0, 4)],
    holes=[[(1, 1), (3, 1), (3, 2), (2, 2), (2, 3), (1, 3)]], squares=13,
    rects=dict(U1=(0, 1, 0, 4), U2=(1, 2, 3, 5), U3=(2, 3, 2, 4), U4=(3, 4, 0, 3), U5=(0, 3, 3, 4), U6=(2, 4, 2, 3), U7=(0, 4, 0, 1)),
    # o: a common rectangle, s: only a part of a side, p: only one point, -: disjoint
    table='''  U2 U3 U4 U5 U6 U7
             U1   s - - o - o
             U2     s - o p -
             U3       s o o -
             U4         p o o
             U5           s -
             U6             -''',
    points=[(HALF, F(3, 2)), (2, F(17, 4)), (2, F(11, 4)), (3, F(7, 4)), (F(3, 2), 1)],
    # what the points see at most: x from, x to, y from, y to (None: no claim); then a border line and its only seen point
    sees=[(None, 2, None, None), (None, 2, F(7, 4), None), (2, None, F(5, 4), None), (3, None, None, None), (None, None, None, 1)],
    only=[(0, 'x', 2, (2, 0))],
    # statements of the proof about single points: number of the point; where; what is true there
    steps=[(1, '1 <= x < 2', 'y >= 3', lambda x, y: 1 <= x < 2, lambda x, y: y >= 3),
           (1, 'x = 2', 'y >= 2', lambda x, y: x == 2, lambda x, y: y >= 2),
           (2, 'x <= 3', 'y >= 2', lambda x, y: x <= 3, lambda x, y: y >= 2)],
    hit=[(1, 4), (2, 3), (3, 1)])
# M: 15 squares, 1 hole; the door is the side y = 6, 1 <= x <= 2
M = dict(
    outer=[(2, 0), (5, 0), (5, 4), (2, 4), (2, 6), (1, 6), (1, 3), (0, 3), (0, 2), (1, 2), (1, 1), (2, 1)],
    holes=[[(3, 1), (4, 1), (4, 3), (2, 3), (2, 2), (3, 2)]], squares=15,
    rects=dict(V0=(1, 2, 1, 6), V1=(1, 5, 3, 4), V2=(0, 2, 2, 3), V3=(1, 3, 1, 2), V4=(2, 3, 0, 2), V5=(2, 5, 0, 1), V6=(4, 5, 0, 4)),
    table='''  V1 V2 V3 V4 V5 V6
             V0   o o o s p -
             V1     s - - - o
             V2       s p - -
             V3         o s -
             V4           o -
             V5             o''',
    points=[(F(7, 2), F(7, 2)), (HALF, 2), (F(5, 2), 2), (F(7, 2), 1), (4, F(3, 2))],
    sees=[(None, None, 2, F(13, 3)), (None, F(7, 2), 2, 5), (None, F(7, 2), None, 2), (None, None, None, 1), (4, None, None, 4)],
    only=[(0, 'y', 2, (5, 2))],
    steps=[(1, 'y <= 3', 'x <= 3', lambda x, y: y <= 3, lambda x, y: x <= 3),
           (2, 'y >= 1', 'x <= 3', lambda x, y: y >= 1, lambda x, y: x <= 3)],
    hit=[(2, 3), (2, 1), (4, 1)])
# Z: 60 squares, 2 holes
Z = dict(
    outer=[(1, 0), (9, 0), (9, 5), (14, 5), (14, 1), (15, 1), (15, 6), (9, 6), (9, 11), (0, 11), (0, 5), (1, 5)],
    holes=[[(3, 1), (8, 1), (8, 5), (3, 5)], [(2, 6), (8, 6), (8, 10), (2, 10)]], squares=60,
    rects=dict(W1=(0, 2, 5, 11), W2=(1, 2, 0, 11), W3=(1, 3, 0, 6), W4=(0, 9, 10, 11), W5=(0, 15, 5, 6), W6=(1, 9, 0, 1), W7=(8, 9, 0, 11), W8=(14, 15, 1, 6)),
    table='''  W2 W3 W4 W5 W6 W7 W8
             W1   o o o o - - -
             W2     o o o o - -
             W3       - o o - -
             W4         - - o -
             W5           - o o
             W6             o -
             W7               -''',
    points=[(5, 10), (0, F(13, 2)), (3, F(9, 2)), (F(13, 2), 1), (8, 7), (14, 2)],
    sees=[(None, 9, 10, None), (None, 6, 2, None), (None, 3, None, 9), (None, 9, None, 1), (8, 10, None, None), (14, None, None, None)],
    only=[], steps=[], hit=[(1, 10), (2, 1), (8, 0), (14, 5)])
# the two small polyominoes with squares that meet only at a corner; rows from the top
E11 = ['##..', '#.##', '#..#', '####']
E7 = ['.##.', '#..#', '#.#.', '.#..']


def squares_of(rows):
    return frozenset((x, len(rows)-1-y) for y, r in enumerate(rows) for x, c in enumerate(r) if c == '#')


def turn(j, p):
    """the map of the j-th copy of M, j >= 2: a quarter turn"""
    return (8-p[1], 6*(j-1)+p[0])


def turn_rect(j, r):
    (a, c), (b, d) = turn(j, (r[0], r[2])), turn(j, (r[1], r[3]))
    return (min(a, b), max(a, b), min(c, d), max(c, d))


# ---------------------------------------------------------------- polygons and squares
def fill(outer, holes):
    """the unit squares inside a polygon with holes (even-odd rule on the vertical edges)"""
    walls = [(p[0], min(p[1], q[1]), max(p[1], q[1])) for r in [outer]+holes for p, q in zip(r, r[1:]+r[:1]) if p[0] == q[0]]
    X = [p[0] for p in outer]
    Yy = [p[1] for p in outer]
    return frozenset((x, y) for x in range(min(X), max(X)) for y in range(min(Yy), max(Yy)) if sum(a <= x and b <= y < c for a, b, c in walls) % 2)


def corners(S):
    """the points where the walls make a turn"""
    out = []
    for x, y in {(x+a, y+b) for x, y in S for a in (0, 1) for b in (0, 1)}:
        q = [(x-1, y-1) in S, (x, y-1) in S, (x-1, y) in S, (x, y) in S]
        if sum(q) in (1, 3) or q in ([True, False, False, True], [False, True, True, False]):
            out.append((x, y))
    return sorted(out)


def clean(S):
    """no two squares meet only at a corner"""
    return not any(((x+1, y+1) in S and (x+1, y) not in S and (x, y+1) not in S) or ((x+1, y-1) in S and (x+1, y) not in S and (x, y-1) not in S) for x, y in S)


def pieces(S, near):
    S, n = set(S), 0
    while S:
        n += 1
        st = [S.pop()]
        while st:
            x, y = st.pop()
            for a, b in near:
                if (x+a, y+b) in S:
                    S.remove((x+a, y+b))
                    st.append((x+a, y+b))
    return n


ROOK = [(1, 0), (-1, 0), (0, 1), (0, -1)]
KING = ROOK+[(1, 1), (1, -1), (-1, 1), (-1, -1)]


def holes(S):
    X = [x for x, y in S]
    Yy = [y for x, y in S]
    return pieces({(x, y) for x in range(min(X)-1, max(X)+2) for y in range(min(Yy)-1, max(Yy)+2)}-S, ROOK)-1


def perimeter(S):
    return sum((x+a, y+b) not in S for x, y in S for a, b in ROOK)


# ---------------------------------------------------------------- rectangles
def full(S, a, b, c, d):
    return all((x, y) in S for x in range(a, b) for y in range(c, d))


def maximal(S):
    out = set()
    for a, c in S:
        width = None
        d = c
        while (a, d) in S:
            b = a
            while (b, d) in S:
                b += 1
            width = b if width is None else min(width, b)
            d += 1
            # [a,width] x [c,d] is the widest rectangle that begins at (a,c) and has this height
            if not (full(S, a-1, a, c, d) or full(S, a, width, c-1, c) or full(S, a, width, d, d+1)):
                out.add((a, width, c, d))
    return sorted(out)


def relation(r, s):
    a, b = min(r[1], s[1])-max(r[0], s[0]), min(r[3], s[3])-max(r[2], s[2])
    return '-' if a < 0 or b < 0 else 'o' if a > 0 and b > 0 else 'p' if a == b == 0 else 's'


def packing(R, apart='-'):
    """largest number of pairwise disjoint rectangles; apart: the relations that count as disjoint"""
    n = len(R)
    adj = [sum(1 << j for j in range(n) if j != i and relation(R[i], R[j]) not in apart) for i in range(n)]
    memo = {0: 0}

    def go(s):
        if s not in memo:
            v, t = max((bin(adj[i] & s).count('1'), i) for i in range(n) if s >> i & 1)
            if v == 0:
                memo[s] = bin(s).count('1')
            else:
                low = s & -s                                    # one connected piece
                while True:
                    new = low
                    for i in range(n):
                        if low >> i & 1:
                            new |= adj[i] & s
                    if new == low:
                        break
                    low = new
                memo[s] = go(low)+go(s & ~low) if low != s else max(go(s & ~(1 << t)), 1+go(s & ~(1 << t) & ~adj[t]))
        return memo[s]
    return go((1 << n)-1)


def pierced(R, m):
    """can m points meet all rectangles of R? (points with whole coordinates are enough)"""
    if not R:
        return True
    if m == 0:
        return False
    r = R[0]
    seen = set()
    for x in range(r[0], r[1]+1):
        for y in range(r[2], r[3]+1):
            left = tuple(s for s in R if not (s[0] <= x <= s[1] and s[2] <= y <= s[3]))
            if left not in seen:
                seen.add(left)
                if pierced(left, m-1):
                    return True
    return False


def loose_segments(S):
    """the horizontal and vertical segments, as long as possible, that lie in no maximal rectangle (a segment that is not on a grid line lies in one)"""
    R, out = maximal(S), []
    for axis in (0, 1):
        T = S if axis == 0 else {(y, x) for x, y in S}
        for y in sorted({y+b for x, y in T for b in (0, 1)}):
            free = [x for x in range(min(x for x, z in T), max(x for x, z in T)+2) if (x, y) in T or (x, y-1) in T]
            while free:
                a = b = free.pop(0)
                while free and free[0] == b+1:
                    b = free.pop(0)
                s = (a, b+1, y, y) if axis == 0 else (y, y, a, b+1)
                if not any(r[0] <= s[0] and s[1] <= r[1] and r[2] <= s[2] and s[3] <= r[3] for r in R):
                    out.append(s)
    return out


def read(table):
    L = [l.split() for l in table.split('\n')]
    names, rel = L[0], {}
    for row in L[1:]:
        for a, c in zip(names[len(names)-len(row)+1:], row[1:]):
            rel[row[0], a] = c
    return rel


# ---------------------------------------------------------------- sight
def fl(x):
    return x.numerator//x.denominator


def inside(S, x, y):
    a, b = fl(F(x)), fl(F(y))
    return any((u, v) in S for u in ([a, a-1] if a == x else [a]) for v in ([b, b-1] if b == y else [b]))


def sees(S, p, q):
    """is the segment pq in the union of the closed squares? It is cut at all grid lines; between two cuts one point decides"""
    if not (inside(S, *p) and inside(S, *q)):
        return False
    cuts = {F(0), F(1)}
    for k in (0, 1):
        if p[k] != q[k]:
            lo, hi = sorted((F(p[k]), F(q[k])))
            cuts |= {F(m-p[k])/(q[k]-p[k]) for m in range(-fl(-lo), fl(hi)+1)}
    cuts = sorted(cuts)
    return all(inside(S, *[p[k]+(s+t)/2*(q[k]-p[k]) for k in (0, 1)]) for s, t in zip(cuts, cuts[1:]))


def lines(S, C, W):
    """the grid lines and the lines through a point of W and a corner, as (a, b, c): ax + by = c"""
    n = max(max(p) for p in C)+1
    L = {(F(1), F(0), F(k)) for k in range(n)} | {(F(0), F(1), F(k)) for k in range(n)}
    for (x, y), (u, v) in product(W, C):
        a, b = F(v-y), F(x-u)
        if a or b:
            t = a or b
            L.add((a/t, b/t, (a*x+b*y)/t))
    return sorted(L), n


def cross(k, l):
    d = k[0]*l[1]-l[0]*k[1]
    return None if d == 0 else ((k[2]*l[1]-l[2]*k[1])/d, (k[0]*l[2]-l[0]*k[2])/d)


def places(S, C, W):
    """Finitely many places decide everything: the part of the polygon that a point w of W sees is a union of closed faces of the arrangement
    of the lines above. So if some place sees a set of points of W, then a crossing point of two of the lines sees them, too."""
    L, n = lines(S, C, W)
    P = {cross(k, l) for k, l in combinations(L, 2)}-{None}
    return [p for p in P if 0 <= p[0] < n and 0 <= p[1] < n and inside(S, *p)]


def seen_from(S, C, w):
    """the crossing points of the lines through w alone that w sees; the largest and the smallest x and y seen from w are among them"""
    L, n = lines(S, C, [w])
    own = [l for l in L if l[0]*w[0]+l[1]*w[1] == l[2]]
    P = {cross(k, l) for k, l in product(own, L)} | {(F(x), F(y)) for x in range(n) for y in range(n)}
    return [p for p in P-{None} if sees(S, w, p)]


def check_sight(S, C, W, claims, only, ring=5):
    """the claims about what each point sees; then, from the claims alone, that points which are not neighbors in the circle share no place"""
    for i, (w, box) in enumerate(zip(W, claims)):
        V = seen_from(S, C, w)
        for p in V:
            need((box[0] is None or p[0] >= box[0]) and (box[1] is None or p[0] <= box[1]) and (box[2] is None or p[1] >= box[2]) and (box[3] is None or p[1] <= box[3]),
                 'point %d sees %s' % (i+1, p))
        for j, axis, value, q in only:
            if i == j:
                need([p for p in V if p['xy'.index(axis)] == value] == [q], 'point %d on the border line' % (i+1))
    need_apart = [(i, j) for i, j in combinations(range(len(W)), 2) if i >= ring or j >= ring or (j-i) % ring not in (1, ring-1)]
    for i, j in need_apart:
        a, b = claims[i], claims[j]
        ok = False
        for k in (0, 1):
            lo = [c[2*k] for c in (a, b) if c[2*k] is not None]
            hi = [c[2*k+1] for c in (a, b) if c[2*k+1] is not None]
            if lo and hi:
                if max(lo) > min(hi):
                    ok = True
                elif max(lo) == min(hi):                      # only the border line is left: there one of the two sees a single point
                    for t, axis, value, q in only:
                        if t in (i, j) and axis == 'xy'[k] and value == max(lo):
                            o = claims[j if t == i else i]
                            ok = ok or any(o[2*m] is not None and q[m] < o[2*m] or o[2*m+1] is not None and q[m] > o[2*m+1] for m in (0, 1))
        need(ok, 'the claims do not separate the points %d and %d' % (i+1, j+1))
    return need_apart


def check_steps(S, C, W, steps):
    """the statements of the proof about single points, at the crossing points and at the points of a grid with the step 1/8"""
    n = max(max(p) for p in C)
    grid = [(F(a, 8), F(b, 8)) for a, b in product(range(8*n+1), repeat=2)]
    for i, where, what, here, true in steps:
        V = seen_from(S, C, W[i])+[p for p in grid if here(*p) and sees(S, W[i], p)]
        bad = [p for p in V if here(*p) and not true(*p)]
        need(any(here(*p) for p in V) and not bad, 'point %d sees (%s, %s), so with %s not always %s' % ((i+1,)+(bad+[('?', '?')])[0]+(where, what)))


def most_seen(S, C, W):
    P = places(S, C, W)
    masks = {sum(1 << i for i, w in enumerate(W) if sees(S, p, w)) for p in P}
    return len(P), masks


def guards(masks, n):
    """smallest number of places that see all n points"""
    full_, level, k = (1 << n)-1, {0}, 0
    while full_ not in level:
        level = {a | b for a in level for b in masks}
        k += 1
    return k


# ---------------------------------------------------------------- the checks
def check_polygon(name, d, nu, g, apart='-'):
    S = fill(d['outer'], d['holes'])
    C = sorted(d['outer']+sum(d['holes'], []))
    need(len(S) == d['squares'] and corners(S) == C and clean(S) and pieces(S, ROOK) == 1 and holes(S) == len(d['holes']), name+': the polygon')
    need(sorted(d['rects'].values()) == maximal(S), name+': the list of the maximal rectangles')
    names, rel = list(d['rects']), read(d['table'])
    need(sorted(rel) == sorted(combinations(names, 2)), name+': the pairs of the table')
    bad = [a+b for a, b in rel if rel[a, b] != relation(d['rects'][a], d['rects'][b])]
    need(not bad, name+': the table is wrong at '+' '.join(bad))
    R = list(d['rects'].values())
    need(packing(R, apart) == nu, name+': the packing number is not %d' % nu)
    need(len(d['hit']) == g and all(any(r[0] <= x <= r[1] and r[2] <= y <= r[3] for x, y in d['hit']) for r in R), name+': the points that meet all rectangles')
    W = d['points']
    need(all(inside(S, *w) for w in W), name+': a point outside')
    apart_ = check_sight(S, C, W, d['sees'], d['only'])
    check_steps(S, C, W, d['steps'])
    n, masks = most_seen(S, C, W)
    need(all(not (m >> i & 1 and m >> j & 1) for m in masks for i, j in apart_), name+': two points that should not share a place')
    need(max(bin(m & 31).count('1') for m in masks) == 2, name+': a place that sees three of the five')
    need(guards(masks, len(W)) == g, name+': fewer guards see all points')
    print('%s: %d squares, %d corners, %d hole(s), perimeter %d, %d maximal rectangles, packing number %d, %d guards needed (%d places tried)'
          % (name, len(S), len(C), len(d['holes']), perimeter(S), len(R), nu, g, n))
    return S, C, R


def family(k):
    """the polygon P_h of the paper with h = k holes, from the formulas: its squares, the copies of M, the maximal rectangles V_0..V_6 of each
    class (V_0 is the long one), the points and the hitting points"""
    m = fill(M['outer'], M['holes'])
    top = 6 if k == 1 else 6*k-4
    spine = {(1, y) for y in range(1, top)}
    copies, rects = [m], [[(1, 2, 1, top)]+[M['rects']['V%d' % i] for i in range(1, 7)]]
    W, hit = [M['points']], [M['hit']]
    for j in range(2, k+1):
        copies.append(frozenset(turn_rect(j, (x, x+1, y, y+1))[::2] for x, y in m))
        rects.append([(1, 7, 6*j-5, 6*j-4)]+[turn_rect(j, M['rects']['V%d' % i]) for i in range(1, 7)])
        W.append([turn(j, p) for p in M['points']])
        hit.append([turn(j, p) for p in M['hit']])
    return frozenset(spine.union(*copies)), copies, rects, W, hit


def check_family(k, sight, apart='-'):
    S, copies, rects, W, hit = family(k)
    C = corners(S)
    need(len(S) == (15 if k == 1 else 21*k-10) and clean(S) and pieces(S, ROOK) == 1 and holes(S) == k, 'P_%d: the polygon' % k)
    need(perimeter(S) == (30 if k == 1 else 40*k-18) and 3*k <= perimeter(S)//6, 'P_%d: the perimeter' % k)
    need(not any(full(S, x, x+2, y, y+2) for x, y in S), 'P_%d: four squares around a point' % k)
    for a, b in combinations(copies, 2):
        need(not any((x+u, y+v) in b for x, y in a for u in (-1, 0, 1) for v in (-1, 0, 1)), 'P_%d: two copies meet' % k)
    for j, c in enumerate(copies, 1):                         # a copy meets the rest of the polygon in its door only
        door = (1, 2, 6, 6) if j == 1 else (2, 2, 6*j-5, 6*j-4)
        for (x, y), (u, v) in product(c, S-c):
            t = (max(x, u), min(x, u)+1, max(y, v), min(y, v)+1)
            need(t[0] > t[1] or t[2] > t[3] or (door[0] <= t[0] and t[1] <= door[1] and door[2] <= t[2] and t[3] <= door[3]), 'P_%d: copy %d and the rest' % (k, j))
    R = sum(rects, [])
    need(len(set(R)) == 7*k and sorted(R) == maximal(S), 'P_%d: the list of the maximal rectangles' % k)
    for q in rects:
        need(packing(q, apart) == 2, 'P_%d: three disjoint rectangles in a class' % k)
    two = sum(([q[1], q[5]] for q in rects), [])
    need(all(relation(a, b) == '-' for a, b in combinations(two, 2)) and packing(R, apart) == 2*k, 'P_%d: the packing number' % k)
    H = sum(hit, [])
    need(len(H) == 3*k and all(any(r[0] <= x <= r[1] and r[2] <= y <= r[3] for x, y in H) for r in R), 'P_%d: the points that meet all rectangles' % k)
    if sight:
        for j, (c, w) in enumerate(zip(copies, W), 1):        # in the whole polygon: nobody outside the copy or on its door sees one of its points
            for p, box in zip(w, M['sees']):
                for x, y in seen_from(S, C, p):
                    u, v = (x, y) if j == 1 else (y-6*(j-1), 8-x)
                    need(0 <= u <= 5 and 0 <= v < 6 and inside(c, x, y), 'P_%d: a point of copy %d is seen from outside' % (k, j))
                    need((box[0] is None or u >= box[0]) and (box[1] is None or u <= box[1]) and (box[2] is None or v >= box[2]) and (box[3] is None or v <= box[3]),
                         'P_%d: what a point of copy %d sees' % (k, j))
    print('P_%d: %d squares, %d corners, %d hole(s), packing number %d, %d guards%s' % (k, len(S), len(C), k, 2*k, 3*k, ', sight checked' if sight else ''))


def canon(S):
    best = None
    for t in range(4):
        for m in (S, [(-x, y) for x, y in S]):
            a, b = min(x for x, y in m), min(y for x, y in m)
            c = tuple(sorted((x-a, y-b) for x, y in m))
            if best is None or c < best:
                best = c
        S = [(-y, x) for x, y in S]
    return best


def grow(level, near, never=frozenset()):
    """adds one square to every set of the level in all possible ways"""
    return {S | {(x+a, y+b)} for S in level for x, y in S for a, b in near if (x+a, y+b) not in S and (x+a, y+b) not in never}


def polyominoes(n):
    """all polyominoes with at most n squares, connected through sides, up to translations only (Redelmeier's method)"""
    W = 2*n+2                                                  # the square (x, y) has the number W*y+x+n

    def go(cells, count, untried, known):
        while untried:
            c = untried.pop()
            new = [d for d in (c+1, c-1, c+W, c-W) if d >= n and d not in known]
            yield cells | 1 << c, count+1
            if count+1 < n:
                yield from go(cells | 1 << c, count+1, untried+new, known.union(new))
    return go(0, 0, [n], frozenset([n]))


def has_hole(c, W):
    """squares - sides + corners is 1 minus the number of holes"""
    f = lambda z: bin(z).count('1')
    return f(c)-f(c | c << 1)-f(c | c << W)+f(c | c << 1 | c << W | c << W+1) < 1


def exceptions(rooms):
    """the rooms in which more points than the packing number are needed to meet all maximal rectangles;
    in all others the packing number of guards is enough"""
    out = []
    for S in rooms:
        R = tuple(maximal(set(S)))
        if not pierced(R, packing(R)):
            out.append(S)
    return out


def five_points(S, W, g=3):
    C = corners(S)
    need(all(inside(S, *w) for w in W), 'a point outside')
    n, masks = most_seen(S, C, W)
    need(max(bin(m).count('1') for m in masks) == 2 and guards(masks, len(W)) == g, 'five points in a polyomino with %d squares' % len(S))
    R = maximal(S)
    need(packing(R) == 2 and pierced(tuple(R), 3), 'the numbers of a polyomino with %d squares' % len(S))
    print('   %d squares: packing number 2, 3 guards needed (%d places tried)' % (len(S), n))


def check_smallest():
    # 1. No two squares meet only at a corner. Without a hole there is no exception (Shearer). With a hole H, all squares around H belong to the polyomino;
    #    they contain a closed chain around H, so they are at least 2(w+h)+4 if H has width w and height h, and w+h <= 4 if there are at most 13 squares.
    found = {}
    for w, h in ((1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 2)):
        box = list(product(range(w), range(h)))
        for n in range(1, w*h+1):
            for H in combinations(box, n):
                if pieces(H, ROOK) != 1:
                    continue
                ring = {(x+a, y+b) for x, y in H for a, b in KING}-set(H)
                level = {frozenset(ring)}
                for m in range(len(ring), 14):
                    found.setdefault(m, set()).update(canon(S) for S in level if clean(S))
                    if m < 13:
                        level = grow(level, ROOK, set(H))
    count = [len(found.get(m, ())) for m in range(8, 14)]
    need(count == [1, 2, 16, 70, 376, 1751] and sum(count) == 2216, 'the number of polyominoes with a hole: %s' % count)
    bad = [exceptions(found[m]) for m in range(8, 14)]
    need(not any(bad[:5]) and bad[5] == [canon(fill(Y['outer'], Y['holes']))], 'the smallest polyomino, no contact at a corner')
    print('at most 13 squares, a hole, no two squares that meet only at a corner: %d polyominoes, one exception (Y)' % sum(count))
    # 2. Connected through sides, contacts at corners allowed: up to 11 squares. If two squares meet only at a corner, there is a hole,
    #    because the squares are also connected in another way. So again there is no exception without a hole.
    count, found = [0]*12, [set() for m in range(12)]
    for c, m in polyominoes(11):
        count[m] += 1
        if has_hole(c, 24):
            found[m].add(canon([(i % 24, i//24) for i in range(c.bit_length()) if c >> i & 1]))
    need(count[1:] == [1, 2, 6, 19, 63, 216, 760, 2725, 9910, 36446, 135268], 'the number of polyominoes: %s' % count)
    need(all(holes(set(S)) for S in sum(map(list, found), [])), 'a polyomino without a hole')
    need([sum(clean(set(S)) for S in found[m]) for m in (8, 9, 10, 11)] == [1, 2, 16, 70], 'the two countings differ')
    total = sum(map(len, found))
    bad = [exceptions(F_) for F_ in found]
    need(not any(bad[:11]) and bad[11] == [canon(squares_of(E11))], 'the smallest polyomino, contacts at corners allowed')
    print('at most 11 squares, connected through sides, a hole: %d polyominoes, one exception' % total)
    five_points(squares_of(E11), [(F(7, 4), F(7, 2)), (3, F(5, 4)), (2, F(11, 4)), (0, F(7, 4)), (F(5, 2), 1)])
    # 3. Connected through sides or corners: up to 7 squares. (If a union has several pieces, all numbers add up, so one of the pieces is an exception, too.)
    level, bad = {((0, 0),)}, []
    for m in range(1, 8):
        bad.append(exceptions(level))
        if m < 7:
            level = {canon(S) for S in grow(set(map(frozenset, level)), KING)}
    need(len(level) == 3031, 'the number of polyominoes with 7 squares connected through sides or corners')
    need(not any(bad[:6]) and bad[6] == [canon(squares_of(E7))], 'the smallest polyomino, connected through sides or corners')
    print('at most 7 squares, connected through sides or corners: one exception')
    five_points(squares_of(E7), [(2, 2), (F(7, 4), F(15, 4)), (F(13, 4), F(5, 2)), (F(1, 4), F(9, 4)), (2, HALF)])


def check_bound():
    """f(k) = k + f(a) + f(k-1-a) with the best a: the bound of Proposition 6.3"""
    f = [0]
    for k in range(1, 400):
        f.append(k+min(f[a]+f[k-1-a] for a in range(k)))
        need(f[k] <= k*k.bit_length(), 'the bound k(1+log k)')              # bit_length = 1 + floor(log2 k)
    need(f[1:4] == [1, 3, 5], 'the first values of the bound')
    print('f(1), f(2), f(3) =', f[1:4])


def check_all():
    S, C, R = check_polygon('Y', Y, 2, 3)
    need(perimeter(S)//6 >= 3 and packing(R, '-sp') == 4, 'Y: perimeter, rectangles that touch')
    need(all(relation(Y['rects'][a], Y['rects'][b]) in '-sp' for a, b in combinations(('U1', 'U2', 'U3', 'U4'), 2)), 'Y: U_1, U_2, U_3, U_4')
    need((2, 2, 2, 5) in loose_segments(S) and packing([Y['rects']['U1'], Y['rects']['U4'], (2, 2, 2, 5)]) == 3, 'Y: the segment from (2,2) to (2,5)')
    S, C, R = check_polygon('M', M, 2, 3)
    need(all(relation(M['rects'][a], M['rects'][b]) in '-sp' for a, b in combinations(('V1', 'V2', 'V3', 'V5'), 2)), 'M: V_1, V_2, V_3, V_5')
    need(max(y for w in M['points'] for x, y in seen_from(S, C, w)) < 6, 'M: a point of the door is seen')
    three = [(1, 5, 1, 1), (0, 3, 2, 2), (0, 5, 3, 3)]
    need(set(three) <= set(loose_segments(S)) and packing(three) == 3, 'M: the segments at the heights 1, 2, 3')
    S, C, R = check_polygon('Z', Z, 3, 4)
    need(perimeter(S)//6 >= 4 and all(relation(a, b) in '-o' for a, b in combinations(R, 2)) and packing(R, '-sp') == 3, 'Z: rectangles that touch')
    need(not loose_segments(S), 'Z: segments in no maximal rectangle')
    for k in range(1, 7):
        check_family(k, k <= 3)
    check_bound()
    check_smallest()


def faults():
    def change(d, **new):
        e = dict(d)
        e.update(new)
        return e
    pts = list(Y['points'])
    pts[2] = (F(5, 2), F(11, 4))
    old = [(1, 'x >= 1', 'y >= 3', lambda x, y: x >= 1, lambda x, y: y >= 3)]
    zpts = list(Z['points'])
    zpts[1] = (HALF, F(13, 2))
    tests = [
        ('contact in one point counted as disjoint, Y', lambda: check_polygon('Y', Y, 2, 3, '-p')),
        ('contact in one point counted as disjoint, P_2', lambda: check_family(2, False, '-p')),
        ('one entry of a table of Y changed', lambda: check_polygon('Y', change(Y, table=Y['table'].replace('p o o', '- o o')), 2, 3)),
        ('one entry of a table of M changed', lambda: check_polygon('M', change(M, table=M['table'].replace('s p - -', 's s - -')), 2, 3)),
        ('one point of Y moved off its wall', lambda: check_polygon('Y', change(Y, points=pts), 2, 3)),
        ('a false statement about the second point of Y', lambda: check_polygon('Y', change(Y, steps=old), 2, 3)),
        ('one point of Z moved off its wall', lambda: check_polygon('Z', change(Z, points=zpts), 3, 4)),
        ('the hole of Y made smaller', lambda: check_polygon('Y', change(Y, holes=[[(1, 1), (3, 1), (3, 2), (1, 2)]], squares=14), 2, 3))]
    for name, test in tests:
        try:
            test()
        except Wrong as e:
            print('found:', name, '->', e)
        else:
            sys.exit('NOT FOUND: '+name)
    print('all planted faults were found')


if __name__ == '__main__':
    if sys.argv[1:] == ['--fault']:
        faults()
    else:
        try:
            check_all()
        except Wrong as e:
            sys.exit('WRONG: %s' % e)
        print('everything agrees with Section 6')
