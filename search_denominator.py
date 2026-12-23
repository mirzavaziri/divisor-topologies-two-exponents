#!/usr/bin/env python3
# Search for a denominator of Phi_2, with no assumption on its shape (Section 9 of the paper):
# finds all symmetric polynomials Q(a,b) of degree <= d in each variable such that Q * Phi_2,
# as a series in a,b, has no coefficient of degree > e inside the table data/F_k2.txt.
#   usage: search_denominator.py [k d e]      default: 2 14 18
import sys
import sympy as sp
from sympy import QQ
from sympy.polys.matrices import DomainMatrix
from check_tables import load, to_ab
k, d, e = [int(x) for x in sys.argv[1:4]] if len(sys.argv) > 3 else (2, 14, 18)
f, N = load("F_k%d.txt" % k); g = to_ab(f, N)
basis = [(p, q) for p in range(d+1) for q in range(p, d+1)]
rows = []
for i in range(N+1):
    for j in range(max(i, e+1), N+1):
        rows.append([QQ(g.get((i-p, j-q), 0)+(g.get((i-q, j-p), 0) if p != q else 0)) for p, q in basis])
ns = DomainMatrix(rows, (len(rows), len(basis)), QQ).nullspace().to_Matrix()
print("k=%d: %d equations, %d unknowns, solution space of dimension %d" % (k, len(rows), len(basis), ns.shape[0]))
a, b = sp.symbols('a b')
G = 0
for r in range(ns.shape[0]):
    Q = sum(ns[r, c]*(a**p*b**q+(a**q*b**p if p != q else 0)) for c, (p, q) in enumerate(basis))
    G = sp.gcd(G, sp.numer(sp.together(Q)))
print("greatest common divisor of all solutions:", sp.factor(G))
