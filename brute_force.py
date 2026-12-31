from functools import lru_cache
from itertools import product

def creases(m, n):  # crease = (face, face, side of the folded square); faces are (row, col)
    cr = []
    for r in range(m):
        for c in range(n):
            if r: cr.append(((r-1, c), (r, c), 'y%d' % (r % 2)))
            if c: cr.append(((r, c-1), (r, c), 'x%d' % (c % 2)))
    return cr

@lru_cache(None)
def foldable(m, n):  # all flat-foldable M/V assignments, as tuples in creases() order
    cr, F = creases(m, n), [(r, c) for r in range(m) for c in range(n)]
    pos, out = dict.fromkeys(F, -1), set()
    def ok(f):  # closing crease {g,f} must not cross a crease on the same side
        for a, b, s in cr:
            g = b if a == f else a if b == f else None
            if g is not None and pos[g] >= 0 and any(t == s and not {c, d} & {f, g} and
                    (pos[c] > pos[g]) != (pos[d] > pos[g]) for c, d, t in cr):
                return False
        return True
    def rec(h):
        if h == len(F):  # face (r,c) is face-up iff r+c even; valley: face-up face below
            out.add(tuple('M' if (pos[a] > pos[b]) == (sum(a) % 2 == 0) else 'V' for a, b, s in cr))
            return
        for f in F:
            if pos[f] < 0 and ok(f):
                pos[f] = h; rec(h + 1); pos[f] = -1
    rec(0)
    return frozenset(out)

def a(m, n): return len(foldable(m, n))

def minimal(m, n):  # Maekawa-valid, not foldable, every proper sub-rectangle foldable
    cr = creases(m, n)
    subs = [(r0, 0, m-1, n) for r0 in (0, 1) if m > 2] + [(0, c0, m, n-1) for c0 in (0, 1) if n > 2]
    def restrict(d, r0, c0, h, w):
        return tuple(d[(r0+p[0], c0+p[1]), (r0+q[0], c0+q[1])] for p, q, s in creases(h, w))
    cnt = 0
    for lab in product('MV', repeat=len(cr)):
        d = {(p, q): x for (p, q, s), x in zip(cr, lab)}
        maekawa = all(sum(d[e] == 'M' for e in [((r-1, c-1), (r, c-1)), ((r-1, c), (r, c)),
                      ((r-1, c-1), (r-1, c)), ((r, c-1), (r, c))]) % 2 for r in range(1, m) for c in range(1, n))
        if maekawa and lab not in foldable(m, n) and all(restrict(d, *s) in foldable(*s[2:]) for s in subs):
            cnt += 1
    return cnt

if __name__ == '__main__':
    print([a(2, n) for n in range(1, 7)], [a(3, n) for n in range(1, 5)], [a(n, n) for n in range(1, 4)])
    print([minimal(2, n) for n in range(1, 7)], [minimal(3, n) for n in range(1, 5)])
