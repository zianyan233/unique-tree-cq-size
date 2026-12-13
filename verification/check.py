"""Exact finite tests for the clock, templates, witness and atom sensitivity.

No products of exponentially many colors are stored. A Python integer represents
a set of states exactly. The two independent tests of negative rejection use
(i) bottom-up query evaluation in the fixed template and
(ii) least closure on an entirely different structure, the query tree.
"""
from functools import lru_cache
from itertools import product

I, F, A, B = 1, 2, 4, 8
U = A | B


def ticks(k):
    word = (0,)
    for i in range(k + 1):
        if i:
            word = (0,) + word
        word = word + (1,) + word + (0,)
    return word


class Structure:
    def __init__(self, marks, edges):
        self.marks = tuple(marks)
        self.ok = [sum(1 << i for i,m in enumerate(marks) if m & req == req)
                   for req in range(16)]
        n = len(marks)
        self.out = [[0]*n for _ in range(2)]
        self.inc = [[0]*n for _ in range(2)]
        for u,d,v in edges:
            self.out[d][u] |= 1 << v
            self.inc[d][v] |= 1 << u

    @lru_cache(None)
    def step(self, backwards, d, allowed):
        rows = self.inc[d] if backwards else self.out[d]
        return sum(1 << j for j,r in enumerate(rows) if r & allowed)

    def facts(self):
        return sum(m.bit_count() for m in self.marks) + sum(
            v.bit_count() for arr in self.out for v in arr)


def cell(i, phase, bit):
    return 4*i + 2*phase + bit


def bit_structure(k,j):
    # Modes: 0 for return, 1 for carry; all cells (even unreachable) used.
    marks = [U] * (4*(k+2))
    marks[cell(k,0,0)] |= I
    for z in (0,1):
        marks[cell(k+1,1,z)] |= F
    edges = []
    for i,z in product(range(k+1), (0,1)):
        r, c = cell(i,0,z), cell(i,1,z)
        if i == 0:
            edges.append((r,0,c))
        elif i-1 != j or z == 0:
            edges.append((r,0,cell(i-1,0,z)))
        if i != j or z == 0:
            edges.append((c,1,cell(i,0,1 if i == j else z)))
        if i != j or z == 1:
            edges.append((c,0,cell(i+1,1,0 if i == j else z)))
    return Structure(marks, edges)


def tag_structure():
    return Structure([I|F|A,I|F|B,I|F|U],
                     [(u,d,v) for u,d,v in product(range(3),(0,1),range(3))
                      if u == 2 or v != 2])


def check_clock(k):
    factors = [bit_structure(k,j) for j in range(k+1)]

    def neighbors(x, reverse):
        for d in (0,1):
            m = [(g.inc if reverse else g.out)[d][v] for g,v in zip(factors,x)]
            if all(m):
                # Enumerate the entire synchronized relation, not only snapshots.
                yield from ((d,t) for t in product(*[
                    [a for a in range(y.bit_length()) if y & 1 << a] for y in m]))

    t = (cell(k,0,0),)*(k+1)
    path = [t]
    word = []
    assert not list(neighbors(t, True))
    while True:
        pairs = list(neighbors(t, False))
        if not pairs:
            break
        assert len(pairs) == 1
        d,u = pairs[0]
        assert list(neighbors(u, True)) == [(d,t)]
        path.append(u)
        word.append(d)
        t = u
        assert len(word) <= 4*(2**(k+1)-1)
    assert t == (cell(k+1,1,0),)*(k+1)
    assert len(set(path)) == len(path) == 4*(2**(k+1)-1)+1
    assert tuple(word) == ticks(k)
    for i,x in enumerate(path):
        marks = 15
        for g,v in zip(factors,x):
            marks &= g.marks[v]
        assert marks == U | (I if not i else 0) | (F if i==len(word) else 0)
    return factors, word


def negatives():
    codes = []
    for n in range(1 << 12):
        b = [n >> i & 1 for i in range(12)]
        if b[2] and b[3] and (b[0] or b[7]) and not b[4]:
            continue
        if b[2] and b[3] and (b[1] or b[9]) and not b[5]:
            continue
        if (b[0] or b[8]) and (b[1] or (b[10] and b[11])) and not b[6]:
            continue
        codes.append(b)
    cols = [sum(1 << j for j,c in enumerate(codes) if c[i]) for i in range(12)]
    alltypes = (1 << len(codes))-1
    g = Structure([sum(c[j] << j for j in range(4)) for c in codes], [])
    for i,c in enumerate(codes):
        out = inc = alltypes
        if c[4]:
            out &= cols[7]
            if c[5]:
                out &= cols[8]
        if not c[9]:
            out &= ~cols[5]
        if not c[10]:
            out &= ~(cols[2] & cols[6])
        if not c[11]:
            out &= ~(cols[3] & cols[6])
        if not c[7]:
            inc &= ~cols[4]
        if not c[8]:
            inc &= ~(cols[4] & cols[5])
        if c[5]:
            inc &= cols[9]
        if c[6]:
            if c[2]:
                inc &= cols[10]
            if c[3]:
                inc &= cols[11]
        assert out
        for d in (0,1):
            g.out[d][i], g.inc[d][i] = out, inc
    # Check the two generated orientations really are transposes.
    a = [v.to_bytes((len(codes)+7)//8, "little") for v in g.out[0]]
    b = [v.to_bytes((len(codes)+7)//8, "little") for v in g.inc[0]]
    for i,row in enumerate(a):
        for j,col in enumerate(b):
            assert row[j//8] >> (j%8) & 1 == col[i//8] >> (i%8) & 1
    return g, alltypes & ~(cols[2] & cols[6])


class Trial:
    def __init__(self, word):
        self.unary, self.level, self.arcs = [], [], []
        L = len(word)

        def vertex(z,m):
            i = len(self.level)
            self.level.append(z)
            self.unary.append(m | (I if z == 0 else 0) | (F if z == L else 0))
            return i

        def edge(x,y):
            assert self.level[y] == self.level[x]+1
            self.arcs.append((x,word[self.level[x]],y))

        frontier = [vertex(0,A)]
        for i in range(L):
            after = []
            for x in frontier:
                for color in (A,B):
                    y = vertex(i+1,color)
                    after.append(y)
                    edge(x,y)
                    chain = [vertex(z,U) for z in range(L+1)]
                    for v,w in zip(chain,chain[1:]):
                        edge(v,w)
                    edge(chain[i],y)
            frontier = after
        self.n = len(self.level)
        assert self.n == 1 + (2**(L+1) - 2)*(L+2)
        assert len(self.arcs)+1 == self.n
        self.darts = [[] for _ in self.unary]
        for a,(x,d,y) in enumerate(self.arcs):
            self.darts[x].append((a,d,y,False))
            self.darts[y].append((a,d,x,True))
        self.parent = [None]*self.n
        self.order = [0]
        for x in self.order:
            for a,d,y,rev in self.darts[x]:
                if self.parent[x] is not None and self.parent[x][0] == y:
                    continue
                assert self.parent[y] is None and y != 0
                self.parent[y] = (x,a,d,rev)
                self.order.append(y)
        assert len(self.order) == self.n

    def evaluate(self, g, cut=None):
        result = [g.ok[v] for v in self.unary]
        for y in reversed(self.order[1:]):
            x,a,d,rev = self.parent[y]
            if a != cut:
                result[x] &= g.step(rev,d,result[y])
        return result[0]

    def horn(self, cut=None):
        # Least closure by topological sweeps on the explicit query.
        inc = [[] for _ in self.unary]
        out = [[] for _ in self.unary]
        for a,(x,d,y) in enumerate(self.arcs):
            if a != cut:
                inc[y].append(x)
                out[x].append(y)
        order = sorted(range(self.n), key=self.level.__getitem__)
        past, future, good = set(),set(),set()
        for x in order:
            m = self.unary[x]
            if m & U == U and (m & I or any(v in past for v in inc[x])):
                past.add(x)
        for x in reversed(order):
            m = self.unary[x]
            if m & U == U and (m & F or any(v in future for v in out[x])):
                future.add(x)
        for x in reversed(order):
            m = self.unary[x]
            if m & I or any(v in past and v in future for v in inc[x]):
                if m & F or all(any(v in good and self.unary[v] & b for v in out[x])
                                for b in (A,B)):
                    good.add(x)
        return 0 in good and bool(self.unary[0] & A)


def main():
    n,bad = negatives()
    print("negative types, bad roots, facts per instance:",len(n.marks),bad.bit_count(),n.facts())
    g = tag_structure()
    for k in range(10):
        fs,w = check_clock(k)
        assert sum(f.facts() for f in fs)+g.facts() == 14*k*k + 36*k + 47
        print("k, positive facts, exact path length:",k,sum(f.facts() for f in fs)+g.facts(),len(w))
        if k > 1:
            continue
        t = Trial(w)
        assert all(t.evaluate(f) & (1 << cell(k,0,0)) for f in fs)
        assert t.evaluate(g) & 1
        assert not (t.evaluate(n) & bad)
        assert t.horn()
        print("  explicit tree vertices, binary atoms, distinct unary atoms:",
              t.n,len(t.arcs),sum(m.bit_count() for m in t.unary))
        if k == 0:
            def reject(cut=None):
                assert not t.horn(cut)
                assert t.evaluate(n,cut) & bad
            for i,m in enumerate(t.unary):
                for b in (I,F,A,B):
                    if m & b:
                        t.unary[i] ^= b
                        reject()
                        t.unary[i] ^= b
            for a in range(len(t.arcs)):
                reject(a)
            print("  all single unary deletions and rooted edge prunings fail")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()
