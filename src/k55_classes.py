# Isomorphism classes of the 2-colourings of K_{5,5} with no monochromatic C6, compared with Zhang-Sun-Wu, Lemma 2 (Remark 2.4 of the paper).
import itertools, sys
n = 5; FULL = (1 << n) - 1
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
def free(rows):
    return not any(has_c6(rows[i], rows[j], rows[l]) for i, j, l in itertools.combinations(range(len(rows)), 3))
sols = []
def rec(rows, start):
    if len(rows) == n: sols.append(tuple(rows)); return
    for r in range(start, FULL + 1):
        if any(has_c6(rows[i], rows[j], r) for i, j in itertools.combinations(range(len(rows)), 2)): continue
        rows.append(r); rec(rows, r); rows.pop()
rec([], 0)
def transpose(rows):
    return tuple(sum(((rows[i] >> j) & 1) << i for i in range(n)) for j in range(n))
def canon(rows, allow_swap_colours=True, allow_transpose=True):
    best = None
    variants = [rows]
    if allow_transpose: variants.append(transpose(rows))
    if allow_swap_colours: variants += [tuple(FULL ^ r for r in v) for v in variants]
    for v in variants:
        for p in itertools.permutations(range(n)):
            w = tuple(sorted(sum(((r >> p[j]) & 1) << j for j in range(n)) for r in v))
            if best is None or w < best: best = w
    return best
cls_all = {canon(s) for s in sols}
cls_noswap = {canon(s, allow_swap_colours=False) for s in sols}
cls_plain = {canon(s, False, False) for s in sols}
print('C6-free colourings with sorted rows:', len(sols))
print('classes under row/column permutations only:', len(cls_plain))
print('  + transposition:', len({canon(s, False, True) for s in sols}))
print('  + colour exchange (and transposition):', len(cls_all))
# ZSW: red G1 = {x_i y_j: i,j<=2} u {x_i y_j: 3<=i,j<=4} u {x5 y_j: all j};  G1' = G1 - x5 y4
def mat(edges): return tuple(sum(1 << (j - 1) for j in range(1, 6) if (i, j) in edges) for i in range(1, 6))
G1 = {(i, j) for i in (1, 2) for j in (1, 2)} | {(i, j) for i in (3, 4) for j in (3, 4)} | {(5, j) for j in range(1, 6)}
G1p = G1 - {(5, 4)}
for name, E in (('ZSW G1 (with G2 = complement)', G1), ("ZSW G1' = G1 - x5y4", G1p)):
    m = mat(E); print(name, ': C6-free =', free(list(m)), '; class found =', canon(m) in cls_all)
print('the two ZSW colourings are non-isomorphic:', canon(mat(G1)) != canon(mat(G1p)))
print('ZSW colourings cover all classes:', {canon(mat(G1)), canon(mat(G1p))} == cls_all)
