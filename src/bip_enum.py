# Exhaustive (no SAT) enumeration: 2-colourings of K_{m,n} with no monochromatic C6.
# Rows = left vertices as n-bit masks of red neighbours; rows taken in non-decreasing order (left-vertex symmetry).
# Three left vertices i,j,l carry a C6 in colour c iff the pairwise common c-neighbourhoods admit distinct representatives.
import sys, itertools
m, n = int(sys.argv[1]), int(sys.argv[2]); FULL = (1 << n) - 1
def sdr3(A, B, C):
    for a in range(n):
        if not A >> a & 1: continue
        for b in range(n):
            if b == a or not B >> b & 1: continue
            if C & ~((1 << a) | (1 << b)): return True
    return False
def has_c6(r1, r2, r3):
    for S1, S2, S3 in ((r1, r2, r3), (FULL ^ r1, FULL ^ r2, FULL ^ r3)):
        if sdr3(S1 & S2, S2 & S3, S3 & S1): return True
    return False
count = 0
def rec(rows, start):
    global count
    if len(rows) == m: count += 1; return
    for r in range(start, FULL + 1):
        if any(has_c6(rows[i], rows[j], r) for i, j in itertools.combinations(range(len(rows)), 2)): continue
        rows.append(r); rec(rows, r); rows.pop()
rec([], 0)
print(f"K_{{{m},{n}}}: mono-C6-free colourings with sorted rows: {count}")
