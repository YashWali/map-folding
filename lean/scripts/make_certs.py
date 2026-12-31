"""For each name, refute .lake/cnf/<name>.cnf with CaDiCaL 1.9.5 (pysat, DRAT proof), check and trim the
proof with drat-trim -L (LRAT), renumber the LRAT ids (renumber_lrat.py) and write certs/<name>.lrat.
Run from lean/:  python scripts/make_certs.py <drat-trim> obs33 W4 W6 sG1 sG2 sGend sQ6"""
import os
import subprocess
import sys

from pysat.formula import CNF
from pysat.solvers import Solver

D = sys.argv[1]
here = os.path.dirname(os.path.abspath(__file__))
for name in sys.argv[2:]:
    base = f'.lake/cnf/{name}'
    f = CNF(from_file=base + '.cnf')
    with Solver(name='cadical195', bootstrap_with=f.clauses, with_proof=True) as s:
        assert not s.solve(), name + ' is satisfiable'
        open(base + '.drat', 'w').write('\n'.join(s.get_proof()) + '\n')
    r = subprocess.run([D, base + '.cnf', base + '.drat', '-L', base + '.lrat'], capture_output=True, text=True)
    assert 's VERIFIED' in r.stdout, name + ': drat-trim failed'
    subprocess.run([sys.executable, os.path.join(here, 'renumber_lrat.py'), str(len(f.clauses)),
                    base + '.lrat', f'certs/{name}.lrat'], check=True)
    print(name, 'clauses', len(f.clauses), 'lrat bytes', os.path.getsize(f'certs/{name}.lrat'))
