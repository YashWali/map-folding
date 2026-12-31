"""Renumber the clause ids of a textual LRAT proof so that added clauses get consecutive ids after the
original clauses. Lean's LRAT checker (Std.Tactic.BVDecide.LRAT) stores added clauses in an array and
ignores the ids written in the proof, while drat-trim -L leaves gaps.
Usage: python renumber_lrat.py <num_original_clauses> <in.lrat> <out.lrat>"""
import sys

n0, src, dst = int(sys.argv[1]), sys.argv[2], sys.argv[3]
idmap = {}
nxt = n0 + 1


def m(i):
    a = abs(i)
    r = idmap.get(a, a) if a > n0 else a
    return r if i > 0 else -r


out = []
for line in open(src):
    t = line.split()
    if not t:
        continue
    cid = int(t[0])
    if t[1] == 'd':
        out.append(f'{nxt - 1} d ' + ' '.join(str(m(int(x))) for x in t[2:-1]) + ' 0')
        continue
    z = t.index('0', 1)
    lits, hints = t[1:z], t[z + 1:-1]
    idmap[cid] = nxt
    out.append(' '.join([str(nxt)] + lits + ['0'] + [str(m(int(x))) for x in hints] + ['0']))
    nxt += 1
open(dst, 'w').write('\n'.join(out) + '\n')
