# Control: drop the path clauses (or keep only one colour's) -> must be SAT, else the encoding is vacuous.
import itertools, c6k
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def run(k, which):
    d=k+2; n=2*d+1; idx,nv=c6k.edge_index(n); pool=IDPool(start_from=nv+1); s=Cadical153()
    A=list(range(1,d+1)); B=list(range(d+1,2*d+1))
    for a in A: s.add_clause([idx[(0,a)]])
    for b in B: s.add_clause([-idx[(0,b)]])
    for u in range(n):
        for cl in CardEnc.equals(lits=[idx[(u,w)] for w in range(n) if w!=u],bound=d,vpool=pool,encoding=EncType.seqcounter).clauses: s.add_clause(cl)
    for (P,Q,col) in [(A,B,True),(B,A,False)][:which]:
        for a,e in itertools.permutations(P,2):
            if a>e: continue
            for x,y,z in itertools.permutations(Q,3):
                s.add_clause([-c6k.lit(idx,a,x,col),-c6k.lit(idx,x,y,col),-c6k.lit(idx,y,z,col),-c6k.lit(idx,z,e,col)])
    return s.solve()
for k in (4,6):
    print(f"k={k}: regularity only SAT={run(k,0)}; regularity + red-path clauses only SAT={run(k,1)}")
