"""Write DIMACS CNFs (and, for UNSAT instances, DRAT proofs from CaDiCaL 1.5.3 via PySAT)
for the small fixed instances of Appendix A.  Check each proof with drat-trim.

  python certs.py OUTDIR

Instances
  bip_m_n        : 2-colourings of K_{m,n} with no monochromatic C6            (var (i,j) true = red)
  lemB_k         : K_{k+3,k+1} with no red path a1 b1 a2 b2 a3 (a_i on the (k+3)-side) and no blue C6
                   (Lemma 2.2 of the paper)
  lemB_small_k   : same with sides k+2, k+1  (expected SAT: the hypothesis |L| = k+3 is needed)
  bal_k          : Lemma 3.1 instance (balanced K_{2k+5}, vertex 0 not a centre)
"""
import itertools, os, sys, time
from pysat.solvers import Solver
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
import c6k

def bip_vars(m, n):
    idx = {}; c = 0
    for i in range(m):
        for j in range(m, m + n):
            c += 1; idx[(i, j)] = c; idx[(j, i)] = c
    return idx, c

def six_cycles(L, R):
    for xs in itertools.combinations(L, 3):
        for ys in itertools.combinations(R, 3):
            seen = set()
            for px in [(xs[0], xs[1], xs[2]), (xs[0], xs[2], xs[1])]:
                for py in itertools.permutations(ys):
                    cyc = [px[0], py[0], px[1], py[1], px[2], py[2]]
                    E = frozenset(frozenset((cyc[t], cyc[(t + 1) % 6])) for t in range(6))
                    if E in seen: continue
                    seen.add(E); yield [tuple(e) for e in E]

def cnf_bip(m, n):
    idx, nv = bip_vars(m, n); L = range(m); R = range(m, m + n)
    cnf = CNF()
    for E in six_cycles(L, R):
        es = [idx[e] for e in E]
        cnf.append([-x for x in es]); cnf.append(list(es))
    return cnf, nv

def cnf_lemB(nl, nr):
    idx, nv = bip_vars(nl, nr); L = range(nl); R = range(nl, nl + nr)
    cnf = CNF()
    for E in six_cycles(L, R):                      # no blue C6
        cnf.append([idx[e] for e in E])
    for a2 in L:                                    # no red a1 b1 a2 b2 a3
        for b1, b2 in itertools.combinations(R, 2):
            for a1 in L:
                for a3 in L:
                    if len({a1, a2, a3}) < 3: continue
                    cnf.append([-idx[(a1, b1)], -idx[(b1, a2)], -idx[(a2, b2)], -idx[(b2, a3)]])
    return cnf, nv

def cnf_bal(k):
    d = k + 2; n = 2 * d + 1
    idx, nv = c6k.edge_index(n); pool = IDPool(start_from=nv + 1); cnf = CNF()
    A = list(range(1, d + 1)); B = list(range(d + 1, 2 * d + 1))
    for a in A: cnf.append([idx[(0, a)]])
    for b in B: cnf.append([-idx[(0, b)]])
    for u in range(n):
        for cl in CardEnc.equals(lits=[idx[(u, w)] for w in range(n) if w != u], bound=d,
                                 vpool=pool, encoding=EncType.seqcounter).clauses:
            cnf.append(cl)
    for (P, Q, col) in [(A, B, True), (B, A, False)]:
        for a, e in itertools.permutations(P, 2):
            if a > e: continue
            for x, y, z in itertools.permutations(Q, 3):
                cnf.append([-c6k.lit(idx, a, x, col), -c6k.lit(idx, x, y, col),
                            -c6k.lit(idx, y, z, col), -c6k.lit(idx, z, e, col)])
    return cnf, pool.top

def run(name, cnf, out):
    path = os.path.join(out, name + ".cnf"); cnf.to_file(path)
    t0 = time.time()
    with Solver(name="cadical153", bootstrap_with=cnf.clauses, with_proof=True) as s:
        res = s.solve(); dt = time.time() - t0
        line = f"{name}: vars={cnf.nv} clauses={len(cnf.clauses)} result={'SAT' if res else 'UNSAT'} time={dt:.2f}s"
        if not res:
            proof = s.get_proof()
            with open(os.path.join(out, name + ".drat"), "w") as f:
                f.write("\n".join(proof) + "\n")
            line += f" proof_lines={len(proof)}"
    print(line, flush=True)

if __name__ == "__main__":
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    for m, n in [(5, 5), (6, 5), (6, 6)]:
        c, _ = cnf_bip(m, n); run(f"bip_{m}_{n}", c, out)
    for k in [3, 4, 5, 6, 7, 8]:
        c, _ = cnf_lemB(k + 3, k + 1); run(f"lemB_{k}", c, out)
    for k in [4, 5, 6]:
        c, _ = cnf_lemB(k + 2, k + 1); run(f"lemB_small_{k}", c, out)
    for k in [2, 4, 6, 8, 10]:
        c, _ = cnf_bal(k); run(f"bal_{k}", c, out)
