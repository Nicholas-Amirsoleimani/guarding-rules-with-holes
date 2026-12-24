"""Writes the three figures of Section 6 to paper/figs/, from the same coordinates as check_rectangles.py. The styles are defined in main.tex."""
import os
import sys
from math import cos, pi, sin
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_rectangles import E7, E11, M, ROOK, Y, Z, family, corners, squares_of, turn  # noqa: E402

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'paper', 'figs')


def num(x):
    s = '%.3f' % float(x)
    s = s.rstrip('0').rstrip('.')
    return '0' if s == '-0' else s


class Pic:
    def __init__(self, scale, dx=0, dy=0):
        self.k, self.dx, self.dy, self.out = scale, dx, dy, []

    def at(self, p, off=(0, 0)):
        return '(%s,%s)' % (num(self.k*float(p[0])+self.dx+off[0]), num(self.k*float(p[1])+self.dy+off[1]))

    def path(self, style, pts, closed=False, cmd='draw'):
        self.out.append(r'\%s[%s] %s%s;' % (cmd, style, ' -- '.join(map(self.at, pts)), ' -- cycle' if closed else ''))

    def node(self, style, p, text='', off=(0, 0)):
        self.out.append(r'\node[%s] at %s {%s};' % (style, self.at(p, off), text))

    def polygon(self, d):
        for r in d['holes']:
            self.path('hole', r, True, 'fill')
        for r in [d['outer']]+d['holes']:
            self.path('wall', r, True)

    def squares(self, S):
        """a set of squares: the holes hatched, the walls as long lines"""
        S = set(S)
        X, Yy = [x for x, y in S], [y for x, y in S]
        rest = {(x, y) for x in range(min(X)-1, max(X)+2) for y in range(min(Yy)-1, max(Yy)+2)}-S
        st = [min(rest)]
        rest -= set(st)
        while st:
            x, y = st.pop()
            for a, b in ROOK:
                if (x+a, y+b) in rest:
                    rest.remove((x+a, y+b))
                    st.append((x+a, y+b))
        for x, y in sorted(rest):
            self.path('hole', [(x, y), (x+1, y), (x+1, y+1), (x, y+1)], True, 'fill')
        C = set(corners(S))
        for axis in (0, 1):
            for x, y in sorted(C):
                n = 0
                while True:                                   # a wall that begins at the corner (x, y) and goes to the right or upward
                    a, b = ((x+n, y), (x+n, y-1)) if axis == 0 else ((x, y+n), (x-1, y+n))
                    if (a in S) == (b in S):
                        break
                    n += 1
                    if ((x+n, y) if axis == 0 else (x, y+n)) in C:
                        break
                if n:
                    self.path('wall', [(x, y), (x+n, y) if axis == 0 else (x, y+n)])

    def middle(self, r, text, at, off):
        """the middle line of a rectangle of width 1 and its name; at: the place of the name along the line"""
        a, b, c, d = map(float, r)
        p, q = ((a+.5, (c+d)/2), (b-.5, (c+d)/2)) if b-a > d-c else (((a+b)/2, c+.5), ((a+b)/2, d-.5))
        self.path('|-|,line width=0.45pt', [p, q])
        self.node('slab', (p[0]+at*(q[0]-p[0]), p[1]+at*(q[1]-p[1])), '$%s$' % text, off)

    def outline(self, r, inset):
        a, b, c, d = map(float, r)
        i = inset
        self.path('line width=0.45pt,dash pattern=on 2.2pt off 1.6pt,rounded corners=1pt', [(a+i, c+i), (b-i, c+i), (b-i, d-i), (a+i, d-i)], True)

    def points(self, W, name, offs):
        for i, (w, o) in enumerate(zip(W, offs)):
            self.node('bc', w)
            self.node('slab', w, '$%s$' % (name % (i+1)), o)


def save(name, pics):
    with open(os.path.join(OUT, name), 'w') as f:
        f.write('% written by programs/figures_rectangles.py; do not edit\n\\begin{tikzpicture}\n'+'\n'.join(x for p in pics for x in p.out)+'\n\\end{tikzpicture}\n')


# ---- Figure 4: 13 squares; the circle; 11 and 7 squares
low = -0.42
A = Pic(0.78)
A.polygon(Y)
for i, at, off in ((1, .3, (-.2, 0)), (2, .6, (.2, 0)), (3, .55, (.2, 0)), (4, .5, (.2, 0)), (5, .2, (0, .17)), (6, .75, (0, -.18)), (7, .5, (0, -.18))):
    A.middle(Y['rects']['U%d' % i], 'U_%d' % i, at, off)
A.node('lab', (2, 0), '(a)', (0, low))
B = Pic(0.78, 4.0)
B.polygon(Y)
B.points(Y['points'], 'p_%d', [(0, -.23), (-.24, 0), (.24, .04), (.24, .04), (0, -.22)])
B.node('lab', (2, 0), '(b)', (0, low))
P = Pic(1, 8.75, 1.6)
ring = [(0.78*cos((162-72*i)*pi/180), 0.78*sin((162-72*i)*pi/180)) for i in range(5)]
P.path('line width=0.6pt', ring, True)
for i, (x, y) in enumerate(ring):
    P.node('bc', (x, y))
    P.node('slab', (x, y), '$p_%d$' % (i+1), (.29*x, .27*y))
P.node('lab', (0, 0), '(c)', (0, low-1.6))
D = Pic(0.6, 10.7, .45)
D.squares(squares_of(E11))
D.node('lab', (2, 0), '(d)', (0, low-.45))
G = Pic(0.6, 13.9, .45)
G.squares(squares_of(E7))
G.node('lab', (2, 0), '(e)', (0, low-.45))
save('fig_rect_small.tex', [A, B, P, D, G])

# ---- Figure 5: the polygons M and P_3
A = Pic(0.82)
A.polygon(M)
for i, at, off in ((0, .85, (.21, 0)), (1, .62, (0, .18)), (2, .25, (0, .18)), (3, .5, (0, .18)), (4, .45, (.21, 0)), (5, .62, (0, -.18)), (6, .4, (.21, 0))):
    A.middle(M['rects']['V%d' % i], 'V_%d' % i, at, off)
A.node('lab', (2.5, 0), '(a)', (0, low))
B = Pic(0.82, 5.3)
B.path('hole', M['holes'][0], True, 'fill')
B.path('wall', M['holes'][0], True)
o = M['outer']
i = o.index((1, 6))
B.path('wall', o[i:]+o[:i])
B.path('door', [(1, 6), (2, 6)])
B.node('slab', (2, 6), 'door', (.36, -.04))
B.points(M['points'], "p_%d'", [(.28, 0), (0, .25), (0, -.26), (0, -.26), (.27, 0)])
B.node('lab', (2.5, 0), '(b)', (0, low))
S, copies, rects, W, hit = family(3)
E = Pic(0.32, 11.0)
E.squares(S)
for j in (1, 2, 3):
    f = (lambda p: p) if j == 1 else (lambda p, j=j: turn(j, p))
    E.path('door', [f((1, 6)), f((2, 6))])
for r, t, at, off in ((rects[0][0], 'V_0^1', .7, (-.36, 0)), (rects[1][0], 'V_0^2', 0, (-.36, 0)), (rects[2][0], 'V_0^3', 0, (-.36, 0))):
    E.middle(r, t, at, off)
for j, p in ((1, (5, 2.5)), (2, (8, 8.5)), (3, (8, 14.5))):
    E.node('lab,right', p, '$M_%d$' % j, (.05, 0))
E.node('lab', (4, 0), '(c)', (0, low))
save('fig_rect_family.tex', [A, B, E])

# ---- Figure 6: 60 squares
A = Pic(0.47)
A.polygon(Z)
for n, i in (('W1', .2), ('W3', .2)):
    A.outline(Z['rects'][n], i)
for i, at, off in ((2, .3, (-.47, 0)), (4, .5, (0, .43)), (5, .75, (0, .43)), (6, .5, (0, -.43)), (7, .25, (.47, 0)), (8, .5, (.47, 0))):
    A.middle(Z['rects']['W%d' % i], 'W_%d' % i, at, off)
A.node('slab', (.85, 8), '$W_1$')
A.node('slab', (2.15, 4.2), '$W_3$')
A.node('lab', (7.5, 0), '(a)', (0, low-.1))
B = Pic(0.47, 8.3)
B.polygon(Z)
B.points(Z['points'], "p_%d''", [(0, .24), (.28, 0), (-.28, 0), (0, -.24), (.28, 0), (.25, 0)])
B.node('lab', (7.5, 0), '(b)', (0, low-.1))
save('fig_rect_touch.tex', [A, B])
