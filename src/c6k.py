"""SAT checks for R(C_6^k) = 2k+5 (even k >= 4).  Lemma numbers refer to the paper.

Edge variable e(i,j) TRUE = red, FALSE = blue.

  bip  m n          : 2-colourings of K_{m,n} with no monochromatic C6          (UNSAT = b(C6,C6) <= ...)
  bal  k            : Lemma 3.1 -- balanced colouring of K_{2k+5} in which vertex 0 is NOT the
                      centre of a monochromatic C6^k (exact encoding)            (UNSAT = lemma holds)
  unbal k MODE      : Lemma 4.1 -- K_{2k+5}, vertex 0 (= v) red to 1..k+3 (= A_0)
      full          : forbid every monochromatic C6^k (lazily)                  (UNSAT = lemma holds for k)
      the remaining modes fix the blue hexagon on X={1,2,3}, U={k+4,k+5,k+6} and impose
        (i)  no good hexagon (red, through v, <= 3 vertices of A_0), explicit clauses
        (ii) every hexagon vertex has <= k-1 blue neighbours off the hexagon (hypothesis of (5))
      proof-redv    : (i)+(ii)+(iii) no red C6^k centred at v (lazy)  -- ingredients of the proof
      proof         : (i)+(ii)+(iv)  no blue C6^k centred in beta (lazy) -- ending of Remark 4.2
      proof-noiii   : (i)+(ii)                                         -- control (expected SAT)
      proof-noii    : (i)+(iv)                                         -- control
  lower k           : the colouring of Lemma 2.5 has no monochromatic C6^k (direct search)
"""
import itertools, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool

def edge_index(n):
    idx = {}
    c = 0
    for i in range(n):
        for j in range(i + 1, n):
            c += 1
            idx[(i, j)] = c
            idx[(j, i)] = c
    return idx, c

def lit(idx, i, j, col):  # col True=red
    v = idx[(i, j)]
    return v if col else -v

# ---------------------------------------------------------------- bipartite C6
def check_bip(m, n):
    L = list(range(m)); R = list(range(m, m + n))
    idx = {}
    c = 0
    for i in L:
        for j in R:
            c += 1; idx[(i, j)] = c; idx[(j, i)] = c
    s = Cadical153()
    ncyc = 0
    for xs in itertools.combinations(L, 3):
        for ys in itertools.combinations(R, 3):
            # 6-cycles on K_{3,3}: x0 y_a x1 y_b x2 y_c x0, fix x0 first, (y order perms)/2 by reflection
            x0, x1, x2 = xs
            seen = set()
            for perm_x in [(x0, x1, x2), (x0, x2, x1)]:
                for py in itertools.permutations(ys):
                    cyc = [perm_x[0], py[0], perm_x[1], py[1], perm_x[2], py[2]]
                    edges = frozenset(frozenset((cyc[t], cyc[(t + 1) % 6])) for t in range(6))
                    if edges in seen:
                        continue
                    seen.add(edges)
                    es = [idx[tuple(e)] for e in edges]
                    s.add_clause([-v for v in es])  # not all red
                    s.add_clause([v for v in es])   # not all blue
                    ncyc += 1
    r = s.solve()
    model = s.get_model() if r else None
    return r, ncyc, model, idx

# ---------------------------------------------------------------- balanced lemma
def check_bal(k):
    d = k + 2; n = 2 * d + 1
    idx, nv = edge_index(n)
    pool = IDPool(start_from=nv + 1)
    s = Cadical153()
    A = list(range(1, d + 1)); B = list(range(d + 1, 2 * d + 1))
    for a in A: s.add_clause([idx[(0, a)]])
    for b in B: s.add_clause([-idx[(0, b)]])
    for u in range(n):
        lits = [idx[(u, w)] for w in range(n) if w != u]
        cnf = CardEnc.equals(lits=lits, bound=d, vpool=pool, encoding=EncType.seqcounter)
        for cl in cnf.clauses: s.add_clause(cl)
    ncl = 0
    for (P, Q, col) in [(A, B, True), (B, A, False)]:
        # forbid col-path a x y z e with a != e in P, distinct x,y,z in Q
        for a, e in itertools.permutations(P, 2):
            if a > e: continue
            for x, y, z in itertools.permutations(Q, 3):
                cl = [-lit(idx, a, x, col), -lit(idx, x, y, col), -lit(idx, y, z, col), -lit(idx, z, e, col)]
                s.add_clause(cl); ncl += 1
    r = s.solve()
    return r, ncl

# ---------------------------------------------------------------- mono C6^k finder
def find_c6k(n, k, colour_of, centres=None, colours=(True, False), limit=50):
    """Return list of (centre, col, cycle_vertices_tuple) for mono C6^k with that centre.
    colour_of(i,j) -> bool."""
    out = []
    seenkeys = set()
    for c in (centres if centres is not None else range(n)):
        for col in colours:
            N = [w for w in range(n) if w != c and colour_of(c, w) == col]
            if len(N) < k + 2: continue
            Nset = set(N)
            adj = {u: [w for w in range(n) if w != u and colour_of(u, w) == col] for u in range(n)}
            # paths c a1 a2 a3 a4 a5 with a1,a5 in N
            for a1 in N:
                for a2 in adj[a1]:
                    if a2 == c: continue
                    for a3 in adj[a2]:
                        if a3 in (c, a1): continue
                        for a4 in adj[a3]:
                            if a4 in (c, a1, a2): continue
                            for a5 in adj[a4]:
                                if a5 in (c, a1, a2, a3) or a5 not in Nset or a5 < a1: continue
                                cyc = (a1, a2, a3, a4, a5)
                                outside = Nset - set(cyc)
                                if len(outside) >= k:
                                    key = (c, col, frozenset(cyc))
                                    if key in seenkeys: continue
                                    seenkeys.add(key)
                                    out.append((c, col, (c,) + cyc))
                                    if len(out) >= limit: return out
    return out

class Blocker:
    """Adds: (cycle mono col) -> (#col-nbrs of centre outside cycle <= k-1)."""
    def __init__(self, s, idx, n, k, pool):
        self.s, self.idx, self.n, self.k, self.pool = s, idx, n, k, pool
        self.tots = {}
        self.added = set()
    def block(self, c, col, cyc):
        key = (c, col, tuple(cyc))
        if key in self.added: return False
        self.added.add(key)
        verts = set(cyc)
        out = [w for w in range(self.n) if w not in verts]
        tkey = (c, col, frozenset(verts))
        if tkey not in self.tots:
            lits = [lit(self.idx, c, w, col) for w in out]
            if not hasattr(self, 'top'): self.top = self.pool.top
            tot = ITotalizer(lits=lits, ubound=self.k, top_id=self.top)
            self.top = tot.top_id
            for cl in tot.cnf.clauses: self.s.add_clause(cl)
            self.tots[tkey] = tot
        tot = self.tots[tkey]
        cyc_l = [lit(self.idx, cyc[t], cyc[(t + 1) % 6], col) for t in range(6)]
        self.s.add_clause([-x for x in cyc_l] + [-tot.rhs[self.k - 1]])
        return True

def check_unbal(k, mode="full", verbose=True):
    n = 2 * k + 5
    idx, nv = edge_index(n)
    pool = IDPool(start_from=nv + 1)
    s = Cadical153()
    A = list(range(1, k + 4)); B = list(range(k + 4, n))
    for a in A: s.add_clause([idx[(0, a)]])
    centres = None
    if mode.startswith("proof"):
        X = [1, 2, 3]; U = [k + 4, k + 5, k + 6]
        alpha = [a for a in A if a not in X]; beta = [b for b in B if b not in U]
        cyc = [1, k + 4, 2, k + 5, 3, k + 6]
        for t in range(6): s.add_clause([-idx[(cyc[t], cyc[(t + 1) % 6])]])  # blue
        D0 = alpha + beta + [0]
        for z in (X + U if mode != "proof-noii" else []):
            lits = [-idx[(z, w)] for w in D0]   # blue edges
            cnf = CardEnc.atmost(lits=lits, bound=k - 1, vpool=pool, encoding=EncType.seqcounter)
            for cl in cnf.clauses: s.add_clause(cl)
        # (i) red 6-cycles through 0 with <= 3 vertices of A
        others = list(range(1, n)); Aset = set(A); ncl = 0
        for seq in itertools.permutations(others, 5):
            if seq[0] > seq[4]: continue
            if sum(1 for x in seq if x in Aset) > 3: continue
            cv = (0,) + seq
            s.add_clause([-idx[(cv[t], cv[(t + 1) % 6])] for t in range(6)]); ncl += 1
        if verbose: print(f"  proof-mode: {ncl} red-cycle clauses", flush=True)
        centres = beta
        colours = (False,)
        if mode == "proof-redv":   # forbid only red C6^k centred at v (stronger conclusion of Remark 4.5)
            centres = [0]; colours = (True,)
        if mode == "proof-noiii":
            r = s.solve(); return r, 1, 0, 0.0, None
    else:
        colours = (True, False)
    blk = Blocker(s, idx, n, k, pool)
    it = 0; t0 = time.time()
    while True:
        it += 1
        if not s.solve():
            return False, it, len(blk.added), time.time() - t0, None
        m = s.get_model(); ms = set(x for x in m if x > 0)
        col_of = lambda i, j: idx[(i, j)] in ms
        found = find_c6k(n, k, col_of, centres=centres, colours=colours, limit=200)
        if not found:
            return True, it, len(blk.added), time.time() - t0, (m, idx)
        for (c, col, cyc) in found: blk.block(c, col, cyc)
        if verbose and it % 50 == 0:
            print(f"  iter {it}: {len(blk.added)} blocks, {time.time()-t0:.0f}s", flush=True)

def check_lower(k):
    n = 2 * k + 4
    P = set(range(k + 2))
    col_of = lambda i, j: (i in P) == (j in P)  # red inside parts
    return find_c6k(n, k, col_of, limit=1)

if __name__ == "__main__":
    what = sys.argv[1]
    if what == "bip":
        m, n = int(sys.argv[2]), int(sys.argv[3])
        r, ncyc, model, idx = check_bip(m, n)
        print(f"K_{{{m},{n}}}: {ncyc} six-cycles; satisfiable (mono-C6-free colouring exists) = {r}")
        if r:
            L = range(m); R = range(m, m + n)
            ms = set(x for x in model if x > 0)
            for i in L: print("   ", "".join("R" if idx[(i, j)] in ms else "B" for j in R))
    elif what == "bal":
        k = int(sys.argv[2])
        t0 = time.time(); r, ncl = check_bal(k)
        print(f"balanced k={k} (K_{2*k+5}, d={k+2}): {ncl} path clauses; SAT={r}  [{time.time()-t0:.1f}s]")
    elif what == "unbal":
        k = int(sys.argv[2]); mode = sys.argv[3] if len(sys.argv) > 3 else "full"
        r, it, nb, dt, extra = check_unbal(k, mode)
        print(f"unbalanced k={k} mode={mode} (K_{2*k+5}, vertex 0 red to k+3): SAT={r}; iterations={it}, lazy blocks={nb}, {dt:.1f}s")
    elif what == "lower":
        k = int(sys.argv[2])
        f = check_lower(k)
        print(f"lower k={k}: two red K_{k+2} + blue K_{{{k+2},{k+2}}} on {2*k+4} vertices; mono C6^k found: {f}")
