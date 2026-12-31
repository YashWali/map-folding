"""Enumerate all flat states of the window maps from .lake/cnf/{G1,G2,Gend,Q6}.cnf (written by
GenCnf.lean) with CaDiCaL and blocking clauses (the same clauses as Cnf.blockClause); writes
MapFold/WindowStates.lean. Run from lean/ with the venv python."""
import sys, time
from pysat.formula import CNF
from pysat.solvers import Solver
S = '.lake'
out = []
for name, w in [('G1', 4), ('G2', 4), ('Gend', 4), ('Q6', 6)]:
    m = 3; N = m * w
    f = CNF(from_file=f'{S}/cnf/{name}.cnf')
    var = lambda i, j: (j + i * N) + 1 if i < j else -((i + j * N) + 1)
    sts = []
    t = time.time()
    with Solver(name='cadical195', bootstrap_with=f.clauses) as s:
        while s.solve():
            mod = set(l for l in s.get_model() if l > 0)
            below = [0] * N
            for i in range(N):
                for j in range(i + 1, N):
                    if (j + i * N) + 1 in mod: below[j] += 1
                    else: below[i] += 1
            o = sorted(range(N), key=lambda x: below[x])
            sts.append(o)
            s.add_clause([-var(o[h], o[h + 1]) for h in range(N - 1)])
    print(name, len(sts), 'states', '%.2fs' % (time.time() - t), file=sys.stderr)
    lst = ', '.join('[' + ', '.join(f'({x // w}, {x % w})' for x in o) + ']' for o in sts)
    out.append(f'def states{name} : List (List Face) := [{lst}]\n')
open('MapFold/WindowStates.lean', 'w').write('/-\nMapFold: complete lists of flat states (bottom to top) of the W_n window maps, enumerated by\nCaDiCaL with blocking clauses; completeness is certified in WindowCerts.lean.\n-/\nimport MapFold.Defs\n\nnamespace MapFold\n\n' + '\n'.join(out) + '\nend MapFold\n')
