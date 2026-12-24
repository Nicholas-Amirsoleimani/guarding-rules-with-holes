"""Writes the figures of the paper to paper/figs/, from the same coordinates as the checks. The styles are defined in main.tex."""
import os
from math import cos, pi, sin
from polygons import chain, example

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'paper', 'figs')


def num(x):
    s = '%.3f' % float(x)
    return s.rstrip('0').rstrip('.') if '.' in s else s


class Pic:
    def __init__(self, scale, dx=0, dy=0):
        self.k, self.dx, self.dy, self.out = scale, dx, dy, []

    def at(self, p):
        return '(%s,%s)' % (num(self.k*float(p[0])+self.dx), num(self.k*float(p[1])+self.dy))

    def path(self, style, pts, closed=False, cmd='draw'):
        self.out.append(r'\%s[%s] %s%s;' % (cmd, style, ' -- '.join(map(self.at, pts)), ' -- cycle' if closed else ''))

    def node(self, style, p, text='', off=(0, 0)):
        x, y = self.k*float(p[0])+self.dx+off[0], self.k*float(p[1])+self.dy+off[1]
        self.out.append(r'\node[%s] at (%s,%s) {%s};' % (style, num(x), num(y), text))

    def polygon(self, P, quads):
        C = P.corner
        for r in P.rings[1:]:
            self.path('hole', [C[v] for v in r], True, 'fill')
        done = {frozenset(e) for e in P.edges}
        for q in quads:
            for i in range(4):
                e = frozenset((q[i-1], q[i]))
                if e not in done:
                    done.add(e)
                    self.path('link', [C[q[i-1]], C[q[i]]])
        for r in P.rings:
            self.path('wall', [C[v] for v in r], True)

    def dots(self, P, style=('bc', 'wc')):
        for v, p in P.corner.items():
            self.node(style[v[0] == '-'], p)

    def points(self, pts):
        for p in pts:
            self.node('pt', p)


def outward(P, v, r):
    """a place at distance r (in cm) from the corner v, on the side of the exterior or, at the corners of holes, inside the hole"""
    p = P.corner[v]
    e = 0.05
    s = [(a, b) for a in (-1, 1) for b in (-1, 1) if P.where((p[0]+a*e, p[1]+b*e)) == -1]
    if len(s) == 3:                                   # a corner of 90 degrees: the diagonal direction away from the polygon
        a = [t for t in s if (-t[0], -t[1]) not in s][0]
    else:
        a = s[0]
    return (a[0]*r, a[1]*r)


def save(name, pics):
    with open(os.path.join(OUT, name), 'w') as f:
        f.write('% written by programs/figures.py; do not edit\n\\begin{tikzpicture}\n'+'\n'.join(x for p in pics for x in p.out)+'\n\\end{tikzpicture}\n')


def graph(pic, place, edges, style, mark):
    for a, b in edges:
        pic.path('line width=0.6pt', [place[a], place[b]])
    for v, (x, y, lx, ly) in place.items():
        pic.node(style, (x, y))
        pic.node('slab', (x, y), '$%s$' % (mark % v), (lx, ly))


# ---- Figure 1
P, quads, points = example()
A = Pic(0.6)
A.polygon(P, quads)
A.points(points)
A.dots(P)
for v in P.corner:
    A.node('slab', P.corner[v], ('$%d$' if v[0] == '+' else r'$\m{%d}$') % v[1], outward(P, v, 0.17))
A.node('lab', (6, 0), '(a)', (0, -0.55))
ring = [(1, 2), (2, 3), (3, 4), (4, 5), (5, 1)]
path = [(6, 7), (7, 8), (8, 9), (9, 10)]
B = Pic(1, 10.35, 2.2)
pent = lambda a, r=0.62: (r*cos(a*pi/180), r*sin(a*pi/180))
place = {1: (*pent(162), .17, -.1), 2: (*pent(90), 0, -.2), 3: (*pent(18), -.17, -.1), 4: (*pent(-54), -.1, .17), 5: (*pent(-126), .1, .17),
         6: (*pent(170, 1.45), -.17, 0), 7: (*pent(-100, 1.45), 0, -.2), 8: (*pent(8, 1.45), .17, 0), 9: (*pent(50, 1.45), .15, .1), 10: (*pent(90, 1.35), 0, .2)}
graph(B, place, ring+path+[(1, 6), (2, 10), (3, 8)], 'bc', '%d')
B.node('lab', (0, 0), '(b)', (0, -2.75))
E = Pic(1, 14.1, 2.2)
place = {5: (0, -.75, 0, -.2), 1: (-1.15, -.35, -.17, .05), 2: (-.6, -1.45, -.1, -.18), 3: (.6, -1.45, .1, -.18), 4: (1.15, -.35, .17, .05),
         6: (-.3, -.4, .19, .02), 7: (-.4, .08, -.17, 0), 8: (0, .35, .17, -.08), 9: (.12, .85, -.17, 0), 10: (0, 1.45, 0, .2)}
graph(E, place, ring+path+[(5, 6), (1, 10), (4, 10)], 'wc', r'\m{%d}')
E.node('lab', (0, 0), '(c)', (0, -2.75))
save('fig_example.tex', [A, B, E])

# ---- Figure 2
P, quads, points = chain(3)
A = Pic(0.66)
C = {v: p for v, p in chain(1, 1)[0].corner.items() if v[1]}            # the first block, drawn like a middle block: left door open
C['+', 2, 0] = (0, 2)
A.path('hole', [(2, 0), (2, 7), (3, 7), (3, 0)], True, 'fill')
walls = {frozenset(e) for e in P.edges if ('-', 1, 2) not in e or ('+', 2, 1) not in e}
done = set()
for q in quads[:6]:
    for i in range(4):
        e = frozenset((q[i-1], q[i]))
        if e not in walls | done or e == {('-', 1, 1), ('+', 2, 0)}:      # the last one is a side only behind a left door
            done.add(e)
            A.path('link', [C[q[i-1]], C[q[i]]])
A.path('wall', [(-1.3, 2), (0, 2), (0, -1), (6, -1), (6, -2)])
A.path('wall', [(-1.3, 4), (1, 4), (1, 8), (4, 8), (4, 1), (7, 1), (7, 1.9)])
A.path('wall', [(2, 0), (2, 7), (3, 7), (3, 0)], True)
A.path('door', [(0, 2), (0, 4)])
A.path('door', [(6, -1), (6, 1)])
place = {('+', 1, 1): (.16, .14), ('+', 2, 1): (.24, -.05), ('+', 3, 1): (.18, .17), ('+', 4, 1): (-.14, -.17), ('+', 5, 1): (-.17, .12), ('-', 1, 1): (-.17, .17), ('-', 2, 1): (-.12, -.19),
         ('-', 3, 1): (-.14, .17), ('-', 4, 1): (.17, .12), ('-', 5, 1): (.16, -.14), ('+', 2, 0): (-.2, -.17), ('-', 1, 2): (.26, -.1)}
for v, p in C.items():
    A.node('bc' if v[0] == '+' else 'wc', p)
    A.node('slab', p, ('$%d%s$' if v[0] == '+' else r'$\m{%d}%s$') % (v[1], '' if v[2] == 1 else "'" if v[0] == '+' else "''"), place[v])
for i, p in enumerate(points[:6]):
    A.node('pt', p)
    A.node('slab', p, '$w_%d$' % (i+1), [(.2, -.03), (0.03, -.2), (.2, .06), (-.02, .19), (0, .17), (.27, .02)][i])
A.node('lab', (3, -2), '(a)', (0, -0.55))
B = Pic(0.29, 6.9, 3.55)
P, quads, points = chain(3, 2)
B.polygon(P, quads)
B.dots(P, ('sbc', 'swc'))
B.node('lab', (13, 0), '(b)', (0, -5.42))
save('fig_chain.tex', [A, B])

# ---- Figure 3: a turn
A = Pic(1)
a, b, a2, b2 = (0, 1.5), (1.7, 2.2), (3.4, 1.5), (1.7, 0)
A.path('lightq', [b2, a, (-1.5, 0.9), (0.2, -0.75)], True, 'fill')
A.path('lightq', [b2, a2, (4.9, 0.9), (3.2, -0.75)], True, 'fill')
A.path('wall', [a, b, a2, b2], True)
A.path('link', [a, a2])
A.path('link', [b, b2])
A.out.append(r'\draw[line width=0.6pt] %s .. controls %s and %s .. %s;' % tuple(map(A.at, (a, (-0.6, 2.9), (1.0, 3.5), b))))
A.out.append(r'\draw[line width=0.6pt] %s .. controls %s and %s .. %s;' % tuple(map(A.at, (b, (2.4, 3.5), (4.0, 2.9), a2))))
for p, s, t, o in ((a, 'bc', 'a', (-.2, .02)), (b, 'wc', 'b', (.15, -.24)), (a2, 'bc', "a'", (.24, .02)), (b2, 'wc', "b'", (0, -.24))):
    A.node(s, p)
    A.node('lab', p, '$%s$' % t, o)
A.node('lab', (.55, 2.45), '$D_1$')
A.node('lab', (2.85, 2.45), '$D_2$')
A.node('lab', (1.2, 1.1), '$Q$')
A.node('lab', (-.05, .4), 'ring')
A.node('lab', (3.45, .4), 'ring')
save('fig_turn.tex', [A])
