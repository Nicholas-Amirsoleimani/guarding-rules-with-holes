"""Section 3: tests Proposition 3.1, tau(G+) + tau(G-) <= number of quads, on complexes of quads.
A complex: q quads with the corners 0, 1, 2, 3 counterclockwise, corners 0 and 2 positive; side i goes from corner i to corner
i+1; a side with an even number is glued to a side with an odd number. usage: check_gluings.py [number of random complexes]"""
import random
import sys
from itertools import combinations, permutations
from polygons import tau


class Complex:
    def __init__(self, q):
        self.q, self.d, self.up = q, 0, list(range(4*q))

    def find(self, x):
        while self.up[x] != x:
            x = self.up[x]
        return x

    def glue(self, s, t):
        """s even, t odd, given as 4*quad+number. False if condition (2) or (3) would fail"""
        s2, t2 = s-s % 4+(s+1) % 4, t-t % 4+(t+1) % 4
        a, a2, b, b2 = map(self.find, (s, t2, s2, t))
        if a == a2 or b == b2:
            return False                                    # the quads around a corner would close up
        self.up[a], self.up[b], self.d = a2, b2, self.d+1
        return all(self.find(4*i) != self.find(4*i+2) and self.find(4*i+1) != self.find(4*i+3) for i in range(self.q))

    def connected(self, pairs):
        c = list(range(self.q))
        for s, t in pairs:
            a, b = c[s//4], c[t//4]
            c = [b if x == a else x for x in c]
        return len(set(c)) == 1

    def taus(self):
        return [tau([(self.find(4*i+e), self.find(4*i+2+e)) for i in range(self.q)]) for e in (0, 1)]


def all_with(q):
    """every complex of q quads with q glued pairs"""
    ev, od = [s for s in range(4*q) if s % 2 == 0], [s for s in range(4*q) if s % 2]
    n = eq = 0
    for S in combinations(ev, q):
        for T in permutations(od, q):
            K, pairs = Complex(q), list(zip(S, T))
            if any(s//4 == t//4 for s, t in pairs) or not K.connected(pairs) or not all(K.glue(s, t) for s, t in pairs):
                continue
            t = sum(K.taus())
            assert t <= q, pairs
            n, eq = n+1, eq+(t == q)
    print('all complexes with %d quads and %d glued pairs: %d (numbered quads), equality in %d; no failure' % (q, q, n, eq), flush=True)


def random_one(rng):
    q = rng.randrange(3, 41)
    K, free = Complex(q), list(range(4))
    for i in range(1, q):                                   # first a tree
        s = rng.choice(free)
        t = 4*i+rng.choice([x for x in range(4) if (x+s) % 2])
        assert K.glue(*sorted((s, t), key=lambda x: x % 2))
        free = [x for x in free if x != s]+[x for x in range(4*i, 4*i+4) if x != t]
    want = q-1+rng.choice((1, 1, 1, 2, 3, 4, 6, 10))
    for _ in range(200):                                    # then further pairs
        if K.d == want:
            break
        s, t = rng.choice([x for x in free if x % 2 == 0] or [0]), rng.choice([x for x in free if x % 2] or [0])
        old = K.up[:], K.d
        if s in free and t in free and t % 2 and K.glue(s, t):
            free = [x for x in free if x not in (s, t)]
        else:
            K.up, K.d = old
    return K


if __name__ == '__main__':
    for q in (2, 3):
        all_with(q)
    rng, count, eq = random.Random(1), {}, {}
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    while sum(count.values()) < N:
        K = random_one(rng)
        if K.d < K.q:
            continue
        t, h = sum(K.taus()), K.d-K.q+1
        assert t <= K.q
        count[h], eq[h] = count.get(h, 0)+1, eq.get(h, 0)+(t == K.q)
    print('random complexes by the number of independent cycles:', dict(sorted(count.items())), 'equality:', dict(sorted(eq.items())), '; no failure')
