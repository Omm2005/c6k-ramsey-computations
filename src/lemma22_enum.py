# Exhaustive check of Lemma 2.2 of the paper:
#   |A| = m, |B| = n, H bipartite with no path a b a' b' a'' (a's in A, b's in B, distinct).
#   Claim: exist X subset A, U subset B, |X|=|U|=3, with every vertex of X u U having <= 1 H-neighbour in the other set.
# Usage: python lemma22_enum.py m n
# Rows (neighbourhoods of A-vertices, as n-bit masks) are enumerated as nondecreasing sequences (A is symmetric).
import sys, itertools
m, n = int(sys.argv[1]), int(sys.argv[2])
def pc(x): return bin(x).count('1')
def path_mid(Na, Nm, Nc):  # path a b m b' c with b in Na&Nm, b' in Nc&Nm, b != b'
    P, Q = Na & Nm, Nc & Nm
    if not P or not Q: return False
    return not (P == Q and pc(P) == 1)
def bad(rows, new):
    k = len(rows)
    for i in range(k):
        for j in range(i + 1, k):
            a, b = rows[i], rows[j]
            if path_mid(a, new, b) or path_mid(new, a, b) or path_mid(new, b, a): return True
    return False
Us = list(itertools.combinations(range(n), 3))
def good(rows):
    for X in itertools.combinations(range(m), 3):
        for U in Us:
            um = sum(1 << u for u in U)
            if any(pc(rows[x] & um) > 1 for x in X): continue
            if any(sum((rows[x] >> u) & 1 for x in X) > 1 for u in U): continue
            return True
    return False
cnt = 0; fails = []
def rec(rows, start):
    global cnt
    if len(rows) == m:
        cnt += 1
        if not good(rows): fails.append(tuple(rows))
        return
    for r in range(start, 1 << n):
        if bad(rows, r): continue
        rows.append(r); rec(rows, r); rows.pop()
rec([], 0)
print(f"|A|={m} |B|={n}: path-free H (sorted rows) = {cnt}; counterexamples to Lemma 2.2 = {len(fails)}")
for f in fails[:3]: print('   example rows (bitmasks of B-neighbourhoods):', [format(x, f'0{n}b') for x in f])
