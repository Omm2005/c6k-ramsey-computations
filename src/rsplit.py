"""Exhaustive search for 2-colourings of K_n (n = 2k+5) with no monochromatic C_6^k,
split by the maximum colour degree r (symmetry reduction of Remark 1.3 / Appendix A):

  some vertex attains the maximum colour degree r over all vertices and colours; swapping colours
  and relabelling, vertex 0 is red exactly to 1..r, and every vertex has red and blue degree <= r.
  Since r >= k+2, the cases r = k+2, ..., n-1 are exhaustive.

Lazy loop: solve; search the model for a monochromatic C_6^k; for each one found (centre c, colour col,
6-cycle C through c) add the clause  (C monochromatic in col) -> (#col-neighbours of c off C <= k-1)
(a totalizer bound); repeat until UNSAT or until a model with no monochromatic C_6^k appears.

  python rsplit.py k r solver      (solver: cadical153 | glucose4)
"""
import sys, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import c6k

def run(k, r, solver, n=None):
    n = n or 2 * k + 5
    idx, nv = c6k.edge_index(n)
    pool = IDPool(start_from=nv + 1)
    s = Solver(name=solver)
    for j in range(1, n):
        s.add_clause([idx[(0, j)]] if j <= r else [-idx[(0, j)]])
    for u in range(n):
        red = [idx[(u, w)] for w in range(n) if w != u]
        for lits in (red, [-x for x in red]):
            for cl in CardEnc.atmost(lits=lits, bound=r, vpool=pool, encoding=EncType.seqcounter).clauses:
                s.add_clause(cl)
    blk = c6k.Blocker(s, idx, n, k, pool)
    it = 0; t0 = time.time()
    while True:
        it += 1
        if not s.solve():
            return "UNSAT", it, len(blk.added), time.time() - t0
        ms = set(x for x in s.get_model() if x > 0)
        found = c6k.find_c6k(n, k, lambda i, j: idx[(i, j)] in ms, limit=200)
        if not found:
            return "SAT", it, len(blk.added), time.time() - t0
        for (c, col, cyc) in found:
            blk.block(c, col, cyc)

if __name__ == "__main__":
    k, r, solver = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 2 * k + 5
    res, it, nb, dt = run(k, r, solver, n)
    print(f"k={k} n={n} r={r} solver={solver}: {res}  iterations={it} lazy_constraints={nb} time={dt:.1f}s", flush=True)
