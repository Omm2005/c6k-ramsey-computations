# Max number of edges of a C6-free subgraph of K_{m,n} (to see whether b(C6,C6)<=6 follows from a pure edge count).
import itertools, sys
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
m,n=int(sys.argv[1]),int(sys.argv[2])
L=range(m); R=range(m,m+n); idx={}; c=0
for i in L:
    for j in R: c+=1; idx[(i,j)]=c; idx[(j,i)]=c
w=WCNF()
for xs in itertools.combinations(L,3):
    for ys in itertools.combinations(R,3):
        seen=set()
        for px in [(xs[0],xs[1],xs[2]),(xs[0],xs[2],xs[1])]:
            for py in itertools.permutations(ys):
                cyc=[px[0],py[0],px[1],py[1],px[2],py[2]]
                E=frozenset(frozenset((cyc[t],cyc[(t+1)%6])) for t in range(6))
                if E in seen: continue
                seen.add(E); w.append([-idx[tuple(e)] for e in E])
for v in range(1,c+1): w.append([v],weight=1)
r=RC2(w); mdl=r.compute(); print(f"ex(K_{{{m},{n}}}, C6) = {sum(1 for x in mdl if 0<x<=c)}  (total edges {c})")
