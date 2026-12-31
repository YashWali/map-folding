"""MapFold core: flat-foldability of an m x n map with a prescribed mountain/valley pattern.

Model (Arkin et al., "When can you fold a map?", cs/0011026; Morgan 2012; Nishat 2013):
  * the paper is an m x n grid of unit squares (faces); every one of the grid creases is folded by 180 deg;
  * in the folded state all mn faces stack on one unit square; face (r,c) is face-up iff r+c is even
    (w.l.o.g., flipping the whole folded state over keeps the M/V pattern and reverses the order);
  * a folded state is a total order (bottom -> top) of the faces such that
      (1) M/V consistency: a valley crease between a face-up face U and a face-down face D puts U below D,
          a mountain puts U above D (paper top sides face each other in a valley);
      (2) taco-taco non-crossing: two creases whose images lie on the same side of the folded square
          (vertical crease at x=c -> side 'x(c mod 2)', horizontal crease at y=r -> side 'y(r mod 2)')
          must not interleave: never a < c < b < d for creases {a,b},{c,d}  (Justin 1997; Bern-Hayes 1996;
          Demaine-O'Rourke GFALOP ch. 11; Lunnon 1968/1971 for maps);
      (3) taco-tortilla: a face whose image's interior meets a crease image cannot lie between the two faces
          of that crease.  For unit maps every crease maps to the boundary of the unit square and every face
          to its open interior, so (3) generates no constraints -- `taco_tortilla_constraints` computes this
          from geometry and the validator asserts it is empty;
      (4) tortilla-tortilla (unfolded creases) is vacuous since every crease is folded.
  * Transitivity is enforced by forbidding 3-cycles of the order tournament.

Crease indexing (bit k of a pattern mask; bit = 1 means Mountain):
  H(r,c): horizontal crease on line y=r (1<=r<m) between faces (r-1,c) and (r,c);
  V(r,c): vertical   crease on line x=c (1<=c<n) between faces (r,c-1) and (r,c).
"""
import itertools

from pysat.solvers import Solver


def creases(m, n):
    """List of (kind, r, c, faceA, faceB, side). Face index = r*n + c."""
    C = []
    for r in range(1, m):
        for c in range(n):
            C.append(('H', r, c, (r - 1) * n + c, r * n + c, 'y%d' % (r % 2)))
    for c in range(1, n):
        for r in range(m):
            C.append(('V', r, c, r * n + c - 1, r * n + c, 'x%d' % (c % 2)))
    return C


def face_up(f, n):
    return ((f // n) + (f % n)) % 2 == 0


def up_down(cr, n):
    a, b = cr[3], cr[4]
    return (a, b) if face_up(a, n) else (b, a)


def taco_tortilla_constraints(m, n):
    """Geometric taco-tortilla generator. Folded images: face = open unit square (0,1)^2; crease on side x0/x1/y0/y1
    = closed segment on the boundary. A constraint arises iff a crease segment meets the open interior of a face
    image. Returns the list of (crease, face) pairs -- always empty for unit maps."""
    out = []
    for k, cr in enumerate(creases(m, n)):
        side = cr[5]
        coord = float(side[1])  # the crease lies on x=coord or y=coord, coord in {0,1}
        for f in range(m * n):
            if 0.0 < coord < 1.0:  # would meet the open interior (0,1) in that coordinate
                out.append((k, f))
    return out


def mask_to_mv(mask, E):
    return ''.join('M' if (mask >> k) & 1 else 'V' for k in range(E))


def maekawa_ok(m, n, mask):
    """Every interior degree-4 vertex needs an odd number of mountains (|M-V| = 2)."""
    C = creases(m, n)
    idx = {(cr[0], cr[1], cr[2]): k for k, cr in enumerate(C)}
    for r in range(1, m):
        for c in range(1, n):
            ks = [idx[('H', r, c - 1)], idx[('H', r, c)], idx[('V', r - 1, c)], idx[('V', r, c)]]
            if sum((mask >> k) & 1 for k in ks) % 2 == 0:
                return False
    return True


def maekawa_masks(m, n):
    """All Maekawa-valid masks (an affine GF(2) subspace of dimension E - (m-1)(n-1)).
    Free creases: all V creases and H(r,0); H(r,c) for c>=1 is fixed by the parity at vertex (r,c)."""
    C = creases(m, n)
    E = len(C)
    idx = {(cr[0], cr[1], cr[2]): k for k, cr in enumerate(C)}
    free = [k for k, cr in enumerate(C) if cr[0] == 'V' or cr[2] == 0]
    out = []
    for bits in range(1 << len(free)):
        mask = 0
        for i, k in enumerate(free):
            if (bits >> i) & 1:
                mask |= 1 << k
        for r in range(1, m):
            for c in range(1, n):
                s = ((mask >> idx[('H', r, c - 1)]) & 1) + ((mask >> idx[('V', r - 1, c)]) & 1) + \
                    ((mask >> idx[('V', r, c)]) & 1)
                if s % 2 == 0:  # need odd total -> H(r,c) = 1
                    mask |= 1 << idx[('H', r, c)]
        out.append(mask)
    return out, E


class Folder:
    """Incremental SAT oracle: pattern-independent clauses once; M/V as assumptions."""

    def __init__(self, m, n, solver='cadical195'):
        self.m, self.n = m, n
        self.N = N = m * n
        self.C = creases(m, n)
        self.E = len(self.C)
        self.var = {}
        v = 0
        for i in range(N):
            for j in range(i + 1, N):
                v += 1
                self.var[(i, j)] = v
        self.nvars = v
        self.clauses = self.base_clauses()
        assert not taco_tortilla_constraints(m, n)
        # assumption literal for crease k: [lit if V, lit if M]
        self.alits = []
        for cr in self.C:
            u, d = up_down(cr, n)
            self.alits.append((self.lt(u, d), self.lt(d, u)))
        self.s = Solver(name=solver, bootstrap_with=self.clauses)

    def lt(self, i, j):
        return self.var[(i, j)] if i < j else -self.var[(j, i)]

    def base_clauses(self):
        cl = []
        N, lt = self.N, self.lt
        for i, j, k in itertools.combinations(range(N), 3):
            a, b, c = self.var[(i, j)], self.var[(j, k)], self.var[(i, k)]
            cl.append([-a, -b, c])
            cl.append([a, b, -c])
        bys = {}
        for cr in self.C:
            bys.setdefault(cr[5], []).append((cr[3], cr[4]))
        for side, lst in bys.items():
            for (a, b), (c, d) in itertools.combinations(lst, 2):
                assert len({a, b, c, d}) == 4
                for p, q in ((a, b), (b, a)):
                    for r, t in ((c, d), (d, c)):
                        cl.append([-lt(p, r), -lt(r, q), -lt(q, t)])
                        cl.append([-lt(r, p), -lt(p, t), -lt(t, q)])
        return cl

    def assumptions(self, mask):
        return [self.alits[k][(mask >> k) & 1] for k in range(self.E)]

    def foldable(self, mask):
        return self.s.solve(assumptions=self.assumptions(mask))

    def order(self):
        """Bottom->top order from the last SAT model."""
        model = set(l for l in self.s.get_model() if l > 0)
        below = [0] * self.N
        for (i, j), v in self.var.items():
            if v in model:
                below[j] += 1
            else:
                below[i] += 1
        return sorted(range(self.N), key=lambda f: below[f])

    def cnf_for(self, mask):
        return self.clauses + [[l] for l in self.assumptions(mask)]


def check_order(m, n, order, mask=None):
    """Independent validity check of a full order (laminar-interval formulation). Returns (valid, derived_mask)."""
    C = creases(m, n)
    pos = {f: h for h, f in enumerate(order)}
    derived = 0
    bys = {}
    for k, cr in enumerate(C):
        u, d = up_down(cr, n)
        if pos[u] > pos[d]:
            derived |= 1 << k  # up face above down face -> mountain
        lo, hi = sorted((pos[cr[3]], pos[cr[4]]))
        bys.setdefault(cr[5], []).append((lo, hi))
    for side, ivs in bys.items():
        for (a, b), (c, d) in itertools.combinations(ivs, 2):
            if (a < c < b) != (a < d < b):
                return False, derived
    if mask is not None and mask != derived:
        return False, derived
    return True, derived


def enumerate_states(m, n):
    """Independent brute force: DFS over all bottom->top orders, pruning on crossings, no SAT.
    Returns dict mask -> number of valid folded states (with face (0,0) face-up)."""
    N = m * n
    C = creases(m, n)
    inc = [[] for _ in range(N)]  # face -> list of (other face, side)
    side_cr = {}
    for cr in C:
        inc[cr[3]].append((cr[4], cr[5]))
        inc[cr[4]].append((cr[3], cr[5]))
        side_cr.setdefault(cr[5], []).append((cr[3], cr[4]))
    ups = [(up_down(cr, n)) for cr in C]
    pos = [-1] * N
    counts = {}

    def rec(h):
        if h == N:
            mask = 0
            for k, (u, d) in enumerate(ups):
                if pos[u] > pos[d]:
                    mask |= 1 << k
            counts[mask] = counts.get(mask, 0) + 1
            return
        for f in range(N):
            if pos[f] >= 0:
                continue
            ok = True
            for g, side in inc[f]:
                pg = pos[g]
                if pg < 0:
                    continue
                # closing interval (pg, h): every other crease on this side must be fully in or fully out
                for c, d in side_cr[side]:
                    if c == f or c == g or d == f or d == g:
                        continue
                    cin = pos[c] > pg
                    din = pos[d] > pg
                    if cin != din:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                pos[f] = h
                rec(h + 1)
                pos[f] = -1

    rec(0)
    return counts


def simple_foldable(m, n, mask, want_order=False):
    """All-layers simple folds (Arkin et al. Sec. 2), simulated geometrically by DFS over folded states.
    State: per face (x, y, faceup) + global bottom->top list. Returns (bool, final_order or None)."""
    C = creases(m, n)
    N = m * n
    need = {}
    for k, cr in enumerate(C):
        need[frozenset((cr[3], cr[4]))] = 'M' if (mask >> k) & 1 else 'V'
    adj = {}
    for cr in C:
        adj.setdefault(cr[3], []).append(cr[4])
        adj.setdefault(cr[4], []).append(cr[3])
    start = (tuple((f % n, f // n, True) for f in range(N)), tuple(range(N)), n, m)
    seen = set()

    def rec(state):
        P, order, W, H = state
        if W == 1 and H == 1:
            return True, order
        if state in seen:
            return False, None
        seen.add(state)
        for axis in (0, 1):
            L = W if axis == 0 else H
            for k in range(1, L):
                for move_low in (True, False):  # moving side: coordinate < k, or >= k
                    for over in (True, False):  # moved part goes over the top / under the bottom
                        moved = [f for f in range(N) if (P[f][axis] < k) == move_low]
                        mset = set(moved)
                        ok = True
                        for f in moved:
                            for g in adj[f]:
                                if g in mset:
                                    continue
                                # crease between stationary g and moving f: must straddle line k
                                cf, cg = P[f][axis], P[g][axis]
                                if {cf, cg} != {k - 1, k} or P[f][1 - axis] != P[g][1 - axis]:
                                    ok = False
                                    break
                                gup = P[g][2]
                                dirn = 'V' if gup == over else 'M'
                                if need[frozenset((f, g))] != dirn:
                                    ok = False
                                    break
                            if not ok:
                                break
                        if not ok:
                            continue
                        NP = list(P)
                        for f in moved:
                            x, y, up = P[f]
                            if axis == 0:
                                x = 2 * k - 1 - x
                            else:
                                y = 2 * k - 1 - y
                            NP[f] = (x, y, not up)
                        mn = min(p[axis] for p in NP)
                        NP = [(p[0] - mn, p[1], p[2]) if axis == 0 else (p[0], p[1] - mn, p[2]) for p in NP]
                        stat = [f for f in order if f not in mset]
                        mov = [f for f in order if f in mset][::-1]
                        norder = tuple(stat + mov) if over else tuple(mov + stat)
                        nW = max(p[0] for p in NP) + 1
                        nH = max(p[1] for p in NP) + 1
                        res = rec((tuple(NP), norder, nW, nH))
                        if res[0]:
                            return res
        return False, None

    ok, order = rec(start)
    return ok, (list(order) if ok else None)


# ---------------- symmetry ----------------

def symmetry_perms(m, n):
    """Group elements as (perm, complement) acting on crease indices: dihedral symmetries of the rectangle
    (in-plane reflections/rotations keep M/V) x global M/V complement."""
    C = creases(m, n)
    E = len(C)
    key = {}
    for k, cr in enumerate(C):
        # geometric key: crease as segment between face centres (unordered)
        a, b = cr[3], cr[4]
        key[frozenset(((a // n, a % n), (b // n, b % n)))] = k
    maps = [lambda r, c: (r, c), lambda r, c: (m - 1 - r, c), lambda r, c: (r, n - 1 - c),
            lambda r, c: (m - 1 - r, n - 1 - c)]
    if m == n:
        maps += [lambda r, c: (c, r), lambda r, c: (n - 1 - c, r), lambda r, c: (c, m - 1 - r),
                 lambda r, c: (n - 1 - c, m - 1 - r)]
    G = []
    for g in maps:
        perm = [0] * E
        for k, cr in enumerate(C):
            a, b = cr[3], cr[4]
            fa, fb = g(a // n, a % n), g(b // n, b % n)
            perm[k] = key[frozenset((fa, fb))]
        for comp in (False, True):
            G.append((perm, comp))
    return G


def apply_sym(mask, perm, comp, E):
    out = 0
    for k in range(E):
        if (mask >> k) & 1:
            out |= 1 << perm[k]
    if comp:
        out ^= (1 << E) - 1
    return out


_SUB = {}


def sub_mask(m, n, mask, r0, c0, h, w):
    """Restrict a pattern to the h x w sub-rectangle with top-left face (r0,c0)."""
    key = (m, n, r0, c0, h, w)
    src = _SUB.get(key)
    if src is None:
        idx = {(cr[0], cr[1], cr[2]): k for k, cr in enumerate(creases(m, n))}
        src = _SUB[key] = [idx[(cr[0], cr[1] + r0, cr[2] + c0)] for cr in creases(h, w)]
    out = 0
    for k, K in enumerate(src):
        if (mask >> K) & 1:
            out |= 1 << k
    return out


def ascii_map(m, n, mask):
    """Picture: faces are '.', horizontal creases drawn between rows, vertical creases between columns.
    M = mountain, v = valley."""
    C = creases(m, n)
    idx = {(cr[0], cr[1], cr[2]): k for k, cr in enumerate(C)}
    ch = lambda k: 'M' if (mask >> k) & 1 else 'v'
    lines = []
    for r in range(m):
        if r > 0:
            row = ''
            for c in range(n):
                row += ' ' + ch(idx[('H', r, c)]) + ' '
                if c < n - 1:
                    row += '+'
            lines.append(row)
        row = ''
        for c in range(n):
            row += ' . '
            if c < n - 1:
                row += ch(idx[('V', r, c + 1)])
        lines.append(row)
    return '\n'.join(lines)
