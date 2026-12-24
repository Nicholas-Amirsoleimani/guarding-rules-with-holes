"""What the programs share: the polygons of the paper, exact visibility, and vertex covers.
Only whole numbers and fractions are used.

A polygon is given by its corners, a dictionary name -> (x, y), and by its boundary polygons, lists of names, the outer
one first, all of them directed so that the polygon lies on the left. A name is a tuple whose first entry is the sign."""
from fractions import Fraction as F


# ------------------------------------------------------------------ geometry
def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def area2(p):
    return sum(p[i-1][0]*p[i][1] - p[i-1][1]*p[i][0] for i in range(len(p)))


def edges(rings):
    return [(r[i-1], r[i]) for r in rings for i in range(len(r))]


class Polygon:
    def __init__(self, corner, rings):
        self.corner, self.rings = corner, rings
        self.edges = edges(rings)
        self.walls = [(corner[a], corner[b]) for a, b in self.edges]

    def check(self):
        """the boundary polygons are simple, disjoint, have horizontal and vertical edges in turn, and lie in each other as they should"""
        C = self.corner
        names = [v for r in self.rings for v in r]
        assert sorted(names) == sorted(C) and len(set(C.values())) == len(C)
        for r in self.rings:
            for i in range(len(r)):
                a, b, c = C[r[i-2]], C[r[i-1]], C[r[i]]
                assert (a[0] == b[0]) != (a[1] == b[1]) and (a[0] == b[0]) != (b[0] == c[0])
                assert r[i-1][0] != r[i][0]                     # the signs alternate
        for i, (a, b) in enumerate(self.edges):
            for c, d in self.edges[:i]:
                if not {a, b} & {c, d}:
                    A, B, G, H = C[a], C[b], C[c], C[d]
                    assert any(max(min(A[k], B[k]), min(G[k], H[k])) > min(max(A[k], B[k]), max(G[k], H[k])) for k in (0, 1))
        P = [[C[v] for v in r] for r in self.rings]
        assert area2(P[0]) > 0 and all(area2(r) < 0 for r in P[1:])
        for r in self.rings[1:]:
            outer = Polygon({v: C[v] for v in self.rings[0]}, self.rings[:1])
            assert all(outer.where(C[v]) == 1 for v in r)
            for s in self.rings[1:]:
                if s is not r:
                    other = Polygon({v: C[v] for v in s}, [s])
                    assert all(other.where(C[v]) == -1 for v in r)
        self.n, self.h = len(C), len(self.rings)-1
        self.area2 = sum(map(area2, P))
        return self

    def where(self, p):
        """1 inside, 0 on the boundary, -1 outside"""
        odd = False
        for a, b in self.walls:
            if a[0] == b[0]:
                if a[0] == p[0] and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]):
                    return 0
                if a[0] > p[0] and (a[1] > p[1]) != (b[1] > p[1]):
                    odd = not odd
            elif a[1] == p[1] and min(a[0], b[0]) <= p[0] <= max(a[0], b[0]):
                return 0
        return 1 if odd else -1

    def sees(self, p, q):
        """does the segment pq lie in the polygon? it is cut at all lines that contain an edge, and every piece is tested"""
        t = {F(0), F(1)}
        for a, b in self.walls:
            k = 0 if a[0] == b[0] else 1
            if p[k] != q[k]:
                u = F(a[k]-p[k])/F(q[k]-p[k])
                if 0 < u < 1:
                    t.add(u)
        t = sorted(t)
        m = [(a+b)/2 for a, b in zip(t, t[1:])]
        return all(self.where((p[0]+u*(q[0]-p[0]), p[1]+u*(q[1]-p[1]))) >= 0 for u in m)

    def seen_from(self, p):
        return {v for v, c in self.corner.items() if self.sees(p, c)}

    def check_quads(self, quads):
        """the quads, given counterclockwise, are strictly convex, their sides are the edges, once each, and other
        segments, once in each direction, and the signs alternate: so they are a convex quadrangulation"""
        C, side = self.corner, set()
        for q in quads:
            p = [C[v] for v in q]
            assert len(set(q)) == 4 and all(cross(p[i-2], p[i-1], p[i]) > 0 for i in range(4))
            for i in range(4):
                assert (q[i-1], q[i]) not in side and q[i-1][0] != q[i][0]
                side.add((q[i-1], q[i]))
        assert {(a, b) for a, b in side if (b, a) not in side} == set(self.edges)
        assert sum(area2([C[v] for v in q]) for q in quads) == self.area2
        assert len(quads) == self.n//2+self.h-1


# ------------------------------------------------------------------ graphs
def diagonals(quads, sign):
    """the edges of the diagonal graph of this sign"""
    return [tuple(v for v in q if v[0] == sign) for q in quads]


def tau(E):
    """the least size of a vertex cover of a graph (multigraph), exact: branch on a corner of largest degree"""
    best = [len({v for e in E for v in e})]

    def go(E, used):
        M = set()
        for a, b in E:
            if a not in M and b not in M:
                M |= {a, b}
        if used+len(M)//2 >= best[0]:
            return
        if not E:
            best[0] = used
            return
        near = {}
        for a, b in E:
            near.setdefault(a, set()).add(b)
            near.setdefault(b, set()).add(a)
        v = max(near, key=lambda x: (len(near[x]), x))
        go([e for e in E if v not in e], used+1)
        go([e for e in E if not near[v] & set(e)], used+len(near[v]))
    go(E, 0)
    return best[0]


# ------------------------------------------------------------------ the polygon with 20 corners (Section 2)
def example():
    """polygon, quads, points: the corners are ('+', 1..10) and ('-', 1..10)"""
    plus = [(12, 7), (7, 6), (6, 3), (9, 4), (10, 5), (11, 1), (0, 0), (1, 2), (3, 4), (4, 5)]
    minus = [(3, 7), (6, 5), (7, 4), (10, 2), (9, 6), (11, 5), (12, 0), (1, 1), (0, 4), (4, 3)]
    C = {('+', i+1): p for i, p in enumerate(plus)}
    C.update({('-', i+1): p for i, p in enumerate(minus)})
    at = {p: v for v, p in C.items()}
    rings = [[(0, 0), (12, 0), (12, 7), (3, 7), (3, 4), (0, 4)], [(1, 1), (1, 2), (10, 2), (10, 5), (11, 5), (11, 1)],
             [(4, 3), (4, 5), (6, 5), (6, 3)], [(7, 4), (7, 6), (9, 6), (9, 4)]]
    quads = [[(12, 7), (3, 7), (7, 6), (9, 6)], [(7, 6), (6, 5), (6, 3), (7, 4)], [(6, 3), (10, 2), (9, 4), (7, 4)],
             [(9, 4), (10, 2), (10, 5), (9, 6)], [(10, 5), (11, 5), (12, 7), (9, 6)], [(11, 1), (1, 1), (0, 0), (12, 0)],
             [(0, 0), (1, 1), (1, 2), (0, 4)], [(1, 2), (4, 3), (3, 4), (0, 4)], [(3, 4), (4, 3), (4, 5), (3, 7)],
             [(12, 7), (11, 5), (11, 1), (12, 0)], [(4, 5), (6, 5), (7, 6), (3, 7)], [(1, 2), (10, 2), (6, 3), (4, 3)]]
    points = [(F(8), F(25, 4)), (F(13, 2), F(9, 2)), (F(8), F(7, 2)), (F(19, 2), F(17, 4)), (F(21, 2), F(21, 4)),
              (F(3, 2), F(1, 2)), (F(1, 2), F(5, 4)), (F(2), F(7, 2)), (F(13, 4), F(9, 2)), (F(23, 2), F(3, 2)),
              (F(5), F(11, 2)), (F(5), F(14, 5))]
    return Polygon(C, [[at[p] for p in r] for r in rings]), [[at[p] for p in q] for q in quads], points


# ------------------------------------------------------------------ the chain R(m, k) (Section 4)
BLOCK = {('+', 1): (2, 0), ('+', 2): (6, -1), ('+', 3): (4, 1), ('+', 4): (3, 7), ('+', 5): (1, 8),
         ('-', 1): (1, 4), ('-', 2): (0, -1), ('-', 3): (3, 0), ('-', 4): (4, 8), ('-', 5): (2, 7)}
POINTS = [(F(1, 8), F(3, 2)), (F(5, 2), F(-1, 10)), (F(17, 4), F(1, 2)), (F(7, 2), F(2)), (F(5, 2), F(15, 2)), (F(5, 4), F(6))]


def chain(m, k=0):
    """polygon, quads, points: m blocks and a corridor of k pieces. The corners are (sign, j, i), where i is the number of
    the block, and (sign, 0, j) for the corners of the corridor (r_j is ('+', 0, j), s_j is ('-', 0, j))"""
    C = {}
    for i in range(1, m+1):
        for (s, j), (x, y) in BLOCK.items():
            C[s, j, i] = (x+6*(i-1), y-3*(i-1))
    X, Y = 6*(m-1), -3*(m-1)
    C['+', 2, 0] = (0, 4)
    C['-', 1, m+1] = (X+(7 if k else 6), Y+1)
    P = lambda j, i: ('+', j, i)
    N = lambda j, i: ('-', j, i)
    quads, points = [], []
    for i in range(1, m+1):
        quads += [[N(1, i), P(2, i-1), N(2, i), P(1, i)], [N(2, i), P(2, i), N(3, i), P(1, i)], [N(3, i), P(2, i), N(1, i+1), P(3, i)],
                  [N(3, i), P(3, i), N(4, i), P(4, i)], [N(5, i), P(4, i), N(4, i), P(5, i)], [P(5, i), N(1, i), P(1, i), N(5, i)]]
        points += [(x+6*(i-1), y-3*(i-1)) for x, y in POINTS]
    down, up = [], []                                       # the two sides of the corridor
    r, s = P(2, m), N(1, m+1)
    for j in range(1, k+1):
        i = j//2
        last = 1 if j == k else 0
        rj, sj = P(0, j), N(0, j)
        if j % 2:
            C[sj], C[rj] = (X+6+7*i, Y-7-7*i), (X+7+7*i, Y-6-7*i-last)
            quads.append([r, sj, rj, s])
            points.append((X+F(13, 2)+7*i, Y-F(3)-7*i))
            down.append(sj), up.append(rj)
        else:
            C[sj], C[rj] = (X+7+7*i, Y+1-7*i), (X+6+7*i+last, Y-7*i)
            quads.append([s, rj, sj, r])
            points.append((X+F(3)+7*i, Y+F(1, 2)-7*i))
            down.append(rj), up.append(sj)
        r, s = rj, sj
    outer = [P(2, 0)]
    for i in range(1, m+1):
        outer += [N(2, i), P(2, i)]
    outer += down+up[::-1]
    for i in range(m, 0, -1):
        outer += [N(1, i+1), P(3, i), N(4, i), P(5, i)]
    outer.append(N(1, 1))
    holes = [[P(1, i), N(5, i), P(4, i), N(3, i)] for i in range(1, m+1)]
    return Polygon(C, [outer]+holes), quads, points
