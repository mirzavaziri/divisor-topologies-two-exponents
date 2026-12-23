#!/usr/bin/env python3
# Checks of the large tables in data/ -- the evidence for the conjectures of Section 9
# and the comparison of independent programs described in Section 10 of the paper
#     "Divisor topologies on p^alpha q^beta and p^alpha q^beta r".
# Needs Python 3 with sympy, and closed_forms.py.  Exact integer arithmetic throughout.
#
# Part 1  each table times the stated denominator, as a series in a,b, is the stated numerator,
#         and every other coefficient inside the table vanishes
# Part 2  lowering any exponent of the denominator by one destroys this
# Part 3  T(alpha,beta,gamma) from the mergings (m3.c) against the transfer matrices (transfer.c)
# Part 4  the brute-force counts (enum3.c) against the tables
import os, sys
from math import comb
import sympy as sp
from closed_forms import a, b, N1, K1, N2, K2, N3

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
def ok(name, cond):
    print(("pass  " if cond else "FAIL  ")+name)
    if not cond: sys.exit(1)
def load(name):
    rows = [[int(t) for t in l.split()] for l in open(os.path.join(DATA, name)) if l[0] != "#"]
    return {(m, n): v for n, r in enumerate(rows) for m, v in enumerate(r)}, len(rows)-1
def to_ab(f, N):                 # substitute X = a(1-b), Y = b(1-a)
    return {(i, j): sum(f[(m, n)]*(-1)**(i-m+j-n)*comb(n, i-m)*comb(m, j-n)
                        for m in range(i+1) for n in range(j+1))
            for i in range(N+1) for j in range(N+1)}
def times(g, factor, N):
    out = {}
    for (i, j), x in g.items():
        for (p, q), y in factor:
            if i+p <= N and j+q <= N: out[(i+p, j+q)] = out.get((i+p, j+q), 0)+x*y
    return out
ONE_A = [((0, 0), 1), ((1, 0), -1)]; ONE_B = [((0, 0), 1), ((0, 1), -1)]
ONE_AB = [((0, 0), 1), ((1, 1), -1)]; ONE_S = [((0, 0), 1), ((1, 0), -1), ((0, 1), -1)]
def product(g, N, e, eab, es):   # times (1-a)^e (1-b)^e (1-ab)^eab (1-a-b)^es
    for fac, k in ((ONE_A, e), (ONE_B, e), (ONE_AB, eab), (ONE_S, es)):
        for _ in range(k): g = times(g, fac, N)
    return {k: v for k, v in g.items() if v}

def main():
    print("Parts 1 and 2: closed forms against the tables")
    CASES = (("F_k1.txt", N1, 1, 0, 5, "Theorem 7.1"), ("M_k1.txt", K1, 1, 3, 5, "Theorem 8.1"),
             ("F_k2.txt", N2, 2, 0, 11, "Conjecture 9.2"), ("M_k2.txt", K2, 2, 5, 11, "Conjecture 9.2"),
             ("F_k3.txt", N3, 4, 0, 17, "Conjecture 9.3"))
    for name, num, e, eab, es, where in CASES:
        f, N = load(name)
        ok("%s is symmetric, 0 <= m,n <= %d" % (name, N), all(f[(m, n)] == f[(n, m)] for (m, n) in f))
        g = to_ab(f, N)
        got = product(g, N, e, eab, es)
        P = sp.Poly(sp.expand(num), a, b)
        want = {m: int(c) for m, c in zip(P.monoms(), P.coeffs())}
        deg = max(max(m) for m in want)
        ok("%s: %s holds in the whole table: %d terms, degree %d in each variable, %d coefficients vanish beyond that degree"
           % (name, where, len(want), deg, (N+1)**2-(deg+1)**2), got == want and deg < N)
        low = [(e-1, eab, es), (e, eab, es-1)]+([(e, eab-1, es)] if eab else [])
        ok("%s: no exponent can be lowered by one" % name,
           all(max(max(m) for m in product(g, N, *x)) == N for x in low))

    print("Part 3: mergings against transfer matrices")
    M = {k: load("M_k%d.txt" % k) for k in range(1, 6)}
    H = {}
    for l in open(os.path.join(DATA, "transfer.txt")):
        if l[0] != "#":
            r = [int(t) for t in l.split()]; H[(r[0], r[1])] = r[2:]
    def T_transfer(al, be, ga):
        return sum(comb(al-1, i)*2**(al-1-i)*h for i, h in enumerate(H[(be, ga)]) if i < al)
    def T_merg(al, be, ga):
        return sum(comb(al-1, m-1)*comb(be-1, n-1)*comb(ga-1, k-1)*M[k][0][(m, n)]
                   for k in range(1, ga+1) for m in range(1, al+1) for n in range(1, be+1))
    for gmax, label in ((2, "gamma <= 2"), (5, "gamma <= 5")):
        triples = set(); good = True
        for (be, ga) in H:
            for al in range(1, 15):
                for (x, y, z) in ((al, be, ga), (al, ga, be)):
                    if 1 <= z <= gmax and y >= 1 and max(x, y) <= min(M[k][1] for k in range(1, z+1)):
                        triples.add((max(x, y), min(x, y), z)); good &= T_merg(x, y, z) == T_transfer(al, be, ga)
        count = len(set(t for (x, y, z) in triples for t in ((x, y, z), (y, x, z))))
        ok("%d values T(alpha,beta,gamma) with alpha,beta <= 14, %s, agree" % (count, label), good)
        if gmax == 2: ok("among them all T(alpha,beta,1) with alpha,beta <= 13",
                         all((x, y, 1) in triples for x in range(1, 14) for y in range(1, x+1)))

    print("Part 4: brute force")
    F = {k: load("F_k%d.txt" % k)[0] for k in (1, 2, 3)}
    cnt = 0
    for l in open(os.path.join(DATA, "brute_force.txt")):
        if l[0] == "#": continue
        t = l.split(); size = tuple(int(x) for x in t[1:t.index(next(y for y in t if y[:2] == "T="))])
        if len(size) != 3: continue
        val = {x[0]: int(x[2:]) for x in t if x[:2] in ("T=", "M=", "N=", "F=")}
        m, n, k = size; cnt += 1
        if (val["T"], val["M"], val["F"]) != (T_merg(*size), M[k][0][(m, n)], F[k][(m, n)]): ok(str(size), False)
    ok("brute force agrees with the tables for %d size triples" % cnt, cnt > 0)
    print("all checks passed")

if __name__ == "__main__":
    main()
