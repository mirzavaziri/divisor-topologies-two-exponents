#!/usr/bin/env python3
# Checks for the paper
#     "Divisor topologies on p^alpha q^beta and p^alpha q^beta r"
# (everything except the diagonal, which is in check_diagonal.py).
# Needs Python 3 with sympy and numpy, and closed_forms.py.  Runtime: about half a minute.
#
#   T(al,be,ga) = number of divisor topologies on p^al q^be r^ga = admissible preorders on three chains
#   M(m,n,k)    = mergings                (no two elements of one chain equivalent)
#   Mo(m,n,k)   = mergings without a class meeting all three chains
#   F(m,n,k)    = partial orders extending the three chains
#
# Part 1  brute force (transitivity test on all relations) for four small size triples
# Part 2  the insertion algorithm of Section 10 (Python port of m3.c); comparison with Part 1;
#         Proposition 9.1
# Part 3  closed forms in the parameters a,b  (X = a(1-b), Y = b(1-a)): Theorems 4.2, 7.1, 8.1
#         and Conjectures 9.2, 9.3, expanded by Lemma 3.4, against Part 2
# Part 4  Lemma 3.3; the residues in the proof of Theorem 7.1; the simplification in the proof
#         of Theorem 8.1
# Part 5  Table 2, the case y = 0, Corollary 8.2, and the predictions for c(q^be r^2), c(q^be r^3)
import itertools, sys, time
from math import comb
import numpy as np
import sympy as sp

t00 = time.time()
def ok(name, cond):
    print(("pass  " if cond else "FAIL  ") + name)
    if not cond: sys.exit(1)

# ----------------------------------------------------------------------------- Part 1
def brute(sizes):
    """all preorders on the disjoint union of chains containing the chain orders"""
    pts = [(c, i) for c, s in enumerate(sizes) for i in range(s)]
    n = len(pts)
    idx = {p: k for k, p in enumerate(pts)}
    base = [[False]*n for _ in range(n)]
    for (c, i) in pts:
        for j in range(i, sizes[c]): base[idx[(c, i)]][idx[(c, j)]] = True
    cross = [(x, y) for x in range(n) for y in range(n) if pts[x][0] != pts[y][0]]
    back = [(idx[(c, j)], idx[(c, i)]) for c, s in enumerate(sizes) for i in range(s) for j in range(i+1, s)]
    free = cross + back
    T = M = Mo = F = 0
    triples = [(x, y, z) for x in range(n) for y in range(n) for z in range(n)
               if pts[x][0] == 0 and pts[y][0] == 1 and pts[z][0] == 2]
    for bits in itertools.product((False, True), repeat=len(free)):
        R = [row[:] for row in base]
        for (x, y), bt in zip(free, bits): R[x][y] = bt
        good = True
        for x in range(n):
            Rx = R[x]
            for y in range(n):
                if Rx[y]:
                    Ry = R[y]
                    for z in range(n):
                        if Ry[z] and not Rx[z]: good = False; break
                    if not good: break
            if not good: break
        if not good: continue
        same = any(R[x][y] for (x, y) in back)          # two elements of one chain equivalent
        sym = any(R[x][y] and R[y][x] for (x, y) in cross)
        T += 1
        if not same:
            M += 1
            if not sym: F += 1
            if not any(R[x][y] and R[y][x] and R[y][z] and R[z][y] for (x, y, z) in triples): Mo += 1
    return T, M, Mo, F

print("Part 1: brute force")
BR = {}
for sizes, expect in (((1, 1, 1), (29, 29, 28, 19)), ((2, 1, 1), (129, 100, 98, 66)), ((3, 1, 1), (478, 249, 246, 170)), ((2, 2, 1), (780, 551, 541, 355))):
    BR[sizes] = brute(sizes)
    ok("sizes %s: (T, M, Mo, F) = %s" % (sizes, BR[sizes]), BR[sizes] == expect)

# ----------------------------------------------------------------------------- Part 2
def insertion_counts(n, c, mmax, posets_only=False):
    """M(m,n,c) (or F(m,n,c)) for m = 0..mmax by inserting the chain A into a merging of B and C"""
    cnt = [0]*(mmax+1)
    us = [0]*(c+2); vs = [0]*(c+2); es = [0]*(c+2)
    def process():
        U = [0]*(c+2); V = [0]*(c+2)
        for s in range(1, c+1): U[s] = us[s]+es[s]; V[s] = vs[s]-es[s]
        U[c+1] = n; V[c+1] = n
        kind = np.zeros((n+1, n+1, c+1, c+1), dtype=np.int64)
        for j in range(n+1):
            for l in range(j, n+1):
                for jc in range(c+1):
                    for lc in range(jc, c+1):
                        if U[jc] <= j <= V[jc+1] and j <= U[lc+1] and U[lc] <= l and V[jc] <= l <= V[lc+1]:
                            kind[j, l, jc, lc] = 1
        if not posets_only:              # positions "a is equivalent to an existing class"
            for s in range(1, c+1): kind[U[s], V[s], s, s-1] = 2
            for t in range(1, n+1):
                if any(es[s] and vs[s] == t for s in range(1, c+1)): continue
                kind[t, t-1, sum(1 for s in range(1, c+1) if V[s] < t), sum(1 for s in range(1, c+1) if U[s] < t)] = 2
        new = (kind == 1); joined = (kind == 2)
        f = (kind > 0).astype(object)
        cnt[0] += 1
        if mmax >= 1: cnt[1] += int(f.sum())
        for m in range(2, mmax+1):
            g = f.copy()
            for ax in range(4): g = np.cumsum(g, axis=ax)
            f = np.where(new, g, np.where(joined, g-f, 0))
            cnt[m] += int(f.sum())
    def rec(s):
        if s > c: process(); return
        pu, pv, pe = (us[s-1], vs[s-1], es[s-1]) if s > 1 else (0, 0, 0)
        for e in ((0,) if posets_only else (0, 1)):
            for a in range(pu, n+1):
                for b in range(max(pv, a), n+1):
                    if e and b != a+1: continue
                    if (e or pe) and s > 1 and a < pv: continue
                    us[s] = a; vs[s] = b; es[s] = e
                    rec(s+1)
    rec(1)
    return cnt

print("Part 2: the insertion algorithm")
NM = 7
Mtab = {}; Ftab = {}
for c in (1, 2):
    for n in range(NM+1):
        rowM = insertion_counts(n, c, NM); rowF = insertion_counts(n, c, NM, True)
        for m in range(NM+1): Mtab[(m, n, c)] = rowM[m]; Ftab[(m, n, c)] = rowF[m]
N3MAX = 6
for n in range(N3MAX+1):
    rowF = insertion_counts(n, 3, N3MAX, True)
    for m in range(N3MAX+1): Ftab[(m, n, 3)] = rowF[m]
    if n <= 3:
        rowM = insertion_counts(n, 3, 3)
        for m in range(4): Mtab[(m, n, 3)] = rowM[m]
def Tval(al, be, ga):
    return sum(comb(al-1, m-1)*comb(be-1, n-1)*comb(ga-1, c-1)*Mtab[(m, n, c)]
               for c in range(1, ga+1) for m in range(1, al+1) for n in range(1, be+1))
two = {}
for n in range(NM+1):
    row = insertion_counts(n, 0, NM)
    for m in range(NM+1): two[(m, n)] = row[m]
def Mo1(m, n):      # Proposition 9.1 for a third chain with one element
    return Mtab[(m, n, 1)] - sum(two[(i, j)]*two[(m-1-i, n-1-j)] for i in range(m) for j in range(n))
ok("insertion algorithm reproduces the brute-force values of T, M, F",
   all((Tval(*s), Mtab[s], Ftab[s]) == (BR[s][0], BR[s][1], BR[s][3]) for s in BR))
ok("Proposition 9.1 reproduces the brute-force values of Mo", all(Mo1(s[0], s[1]) == BR[s][2] for s in BR))
ok("M(m,n,c) and F(m,n,c) symmetric in (m,n) for c=1,2, m,n<=7, and under all permutations for m,n,c<=3",
   all(Mtab[(m, n, c)] == Mtab[(n, m, c)] and Ftab[(m, n, c)] == Ftab[(n, m, c)] for c in (1, 2) for m in range(NM+1) for n in range(NM+1))
   and all(Mtab[(m, n, c)] == Mtab[(c, m, n)] == Mtab[(n, c, m)] and Ftab[(m, n, c)] == Ftab[(c, m, n)] for m in range(1, 4) for n in range(1, 4) for c in range(1, 4)))
ok("T(1,1,1), T(2,2,2), T(3,3,3) = 29, 6426, 2667538 ; F(3,3,3) = 900521",
   (Tval(1, 1, 1), Tval(2, 2, 2), Tval(3, 3, 3), Ftab[(3, 3, 3)]) == (29, 6426, 2667538, 900521))
T1 = [[29, 129, 478, 1592, 4936], [129, 780, 3687, 15075, 55888], [478, 3687, 21304, 103516, 446977],
      [1592, 15075, 103516, 584423, 2884247], [4936, 55888, 446977, 2884247, 16043045]]
T2 = [[129, 780, 3687, 15075, 55888], [780, 6426, 38909, 195889, 869991], [3687, 38909, 289619, 1741196, 9040895],
      [15075, 195889, 1741196, 12219019, 72800049], [55888, 869991, 9040895, 72800049, 490590238]]
ok("Tables 2 and 3 (gamma = 1, 2; 1 <= alpha, beta <= 5)",
   all(Tval(i+1, j+1, 1) == T1[i][j] and Tval(i+1, j+1, 2) == T2[i][j] for i in range(5) for j in range(5)))

# ----------------------------------------------------------------------------- Part 3
from closed_forms import a, b, s, p, N1, K1, N2, K2, N3
dPhi = (1-a)*(1-b)
closed = {
    "two chains, posets      1/((1-a)(1-b))": (sp.Integer(1), dPhi),
    "two chains, mergings    1/((1-a)(1-b)(1-ab))": (sp.Integer(1), dPhi*(1-p)),
    "F(m,n,1)  Theorem 7.1": (N1, dPhi*(1-s)**5),
    "M(m,n,1)  Theorem 8.1": (K1, dPhi*(1-p)**3*(1-s)**5),
    "F(m,n,2)  Conjecture 9.2": (N2, dPhi**2*(1-s)**11),
    "M(m,n,2)  Conjecture 9.2": (K2, dPhi**2*(1-p)**5*(1-s)**11),
    "F(m,n,3)  Conjecture 9.3": (N3, dPhi**4*(1-s)**17),
}
def series_ab(num, den, N):
    """power series of num/den in a,b up to degree N in each variable (integer coefficients)"""
    P = sp.Poly(sp.expand(num), a, b); Q = sp.Poly(sp.expand(den), a, b)
    pn = {m: int(cf) for m, cf in zip(P.monoms(), P.coeffs())}
    qd = {m: int(cf) for m, cf in zip(Q.monoms(), Q.coeffs())}
    assert qd[(0, 0)] == 1
    r = {}
    for i in range(N+1):
        for j in range(N+1):
            v = pn.get((i, j), 0)
            for (di, dj), cf in qd.items():
                if (di, dj) != (0, 0) and di <= i and dj <= j: v -= cf*r[(i-di, j-dj)]
            r[(i, j)] = v
    return r
def XY_coeffs(num, den, N):
    """[X^m Y^n] of the function, X = a(1-b), Y = b(1-a):
       [X^m Y^n] R = [a^m b^n] R (1-a-b) / ((1-a)^(n+1) (1-b)^(m+1))   (Lemma 3.4)"""
    r = series_ab(num*(1-a-b), den, N)
    out = {}
    for m in range(N+1):
        for n in range(N+1):
            out[(m, n)] = sum(r[(i, j)]*comb(n+m-i, n)*comb(m+n-j, m) for i in range(m+1) for j in range(n+1))
    return out
print("Part 3: closed forms in a, b")
nar = lambda m, n: comb(m+n+1, m)*comb(m+n+1, n)//(m+n+1)
co = XY_coeffs(*closed["two chains, posets      1/((1-a)(1-b))"], 10)
ok("two chains, posets: Narayana numbers, m,n <= 10", all(co[(m, n)] == nar(m, n) for m in range(11) for n in range(11)))
coJ = XY_coeffs(sp.Integer(1), (1-s)**2, 10)
ok("Lemma 3.5: [X^m Y^n] 1/(1-a-b)^2 = C(2m+2n+2, 2m+1)/2, m,n <= 10",
   all(2*coJ[(m, n)] == comb(2*m+2*n+2, 2*m+1) for m in range(11) for n in range(11)))
def ideals_total(m, n):          # sum over nested pairs f <= g of the number of lattice points between the paths
    tot = 0
    for g in itertools.combinations_with_replacement(range(n+1), m):
        for f in itertools.combinations_with_replacement(range(n+1), m):
            if all(f[i] <= g[i] for i in range(m)):
                F_ = (0,)+f+(n,); G_ = (0,)+g+(n,)
                tot += sum(1 for i in range(m+1) for j in range(n+1) if F_[i] <= j <= G_[i+1])
    return tot
ok("Lemma 3.5: direct count of order ideals for m,n <= 4", all(ideals_total(m, n) == coJ[(m, n)] for m in range(5) for n in range(5)))
co2 = XY_coeffs(*closed["two chains, mergings    1/((1-a)(1-b)(1-ab))"], NM)
ok("Theorem 4.2: two chains, mergings: 1/((1-a)(1-b)(1-ab)), m,n <= %d" % NM, all(co2[(m, n)] == two[(m, n)] for m in range(NM+1) for n in range(NM+1)))
ok("Theorem 4.2: M(m,n) = sum_r (r+1)/(m+n+1-r) C(m+n+1-r,m-r) C(m+n+1-r,n-r), m,n <= %d" % NM,
   all(sum(sp.Rational(r+1, m+n+1-r)*comb(m+n+1-r, m-r)*comb(m+n+1-r, n-r) for r in range(min(m, n)+1)) == two[(m, n)]
       for m in range(NM+1) for n in range(NM+1)))
def comp(al, m): return (1 if m == 0 else 0) if al == 0 else (comb(al-1, m-1) if m >= 1 else 0)
TAB1 = [[1, 1, 2, 4, 8, 16, 32], [1, 4, 12, 33, 86, 216, 528], [2, 12, 49, 172, 551, 1658, 4764], [4, 33, 172, 736, 2795, 9778, 32191],
        [8, 86, 551, 2795, 12299, 49062, 181957], [16, 216, 1658, 9778, 49062, 220100, 908410], [32, 528, 4764, 32191, 181957, 908410, 4133672]]
ok("Table 1 (two primes, 0 <= alpha, beta <= 6)",
   all(sum(comp(al, m)*comp(be, n)*two[(m, n)] for m in range(al+1) for n in range(be+1)) == TAB1[al][be] for al in range(7) for be in range(7)))
series = {}
for name, tab, c in (("F(m,n,1)  Theorem 7.1", Ftab, 1), ("M(m,n,1)  Theorem 8.1", Mtab, 1),
                     ("F(m,n,2)  Conjecture 9.2", Ftab, 2), ("M(m,n,2)  Conjecture 9.2", Mtab, 2)):
    series[name] = XY_coeffs(*closed[name], NM)
    ok("%s agrees with the insertion algorithm for m,n <= %d" % (name, NM),
       all(series[name][(m, n)] == tab[(m, n, c)] for m in range(NM+1) for n in range(NM+1)))
co3 = XY_coeffs(*closed["F(m,n,3)  Conjecture 9.3"], N3MAX)
ok("F(m,n,3)  Conjecture 9.3 agrees with the insertion algorithm for m,n <= %d" % N3MAX,
   all(co3[(m, n)] == Ftab[(m, n, 3)] for m in range(N3MAX+1) for n in range(N3MAX+1)))
print("      (for the conjectures this small range only tests the transcription; see Section 9 of the paper)")

# ----------------------------------------------------------------------------- Part 4
print("Part 4: Lemma 3.3, the constant term in the proof of Theorem 7.1, the proof of Theorem 8.1")
Xs, Ys = sp.symbols('X Y')
rD = sp.sqrt((1-Xs-Ys)**2-4*Xs*Ys)
aa = (1+Xs-Ys-rD)/2; bb = (1-Xs+Ys-rD)/2
ok("Lemma 3.3: a = (1+X-Y-sqrt D)/2, b = (1-X+Y-sqrt D)/2 satisfy a(1-b) = X, b(1-a) = Y, and Phi = 1/((1-a)(1-b))",
   sp.simplify(sp.expand(aa*(1-bb))-Xs) == 0 and sp.simplify(sp.expand(bb*(1-aa))-Ys) == 0
   and sp.simplify(sp.expand((1-aa)*(1-bb)*(1-Xs-Ys-rD))-2*Xs*Ys) == 0)
x, y = sp.symbols('x y')
sP = 1/(1-a); tQ = 1/(1-b); X = a*(1-b); Y = b*(1-a)
rho = lambda x, y: (1-x)*(1-y)/((1-tQ*x)*(1-sP*y)*(1-x-y))
sig1 = lambda x, y: y*(1-y)/((1-sP*y)**2*(1-x-y))
sig2 = lambda x, y: x*(1-x)/((1-tQ*x)**2*(1-x-y))
F1 = sp.cancel(sp.together(rho(x, y)*rho(X/x, Y/y)/(x*y)))
F2 = sp.cancel(sp.together(sig1(x, y)*sig2(X/x, Y/y)/(x*y)))
ystar = sp.cancel(b*(1-a)*x/(x-a*(1-b)))
def residue(Fn, var, pt):
    num, den = sp.fraction(sp.cancel(sp.together(Fn)))
    q = den; mlt = 0
    while sp.cancel(q.subs(var, pt)) == 0:
        q = sp.cancel(q/(var-pt)); mlt += 1
    if mlt == 0: return sp.Integer(0), 0
    g = sp.cancel(num/q)
    return sp.cancel((sp.diff(g, var, mlt-1)/sp.factorial(mlt-1)).subs(var, pt)), mlt
def constant_term(Fn):
    r1, _ = residue(Fn, y, b); r2, _ = residue(Fn, y, ystar)
    H = sp.cancel(sp.together(r1+r2))
    den = sp.factor(sp.fraction(H)[1])
    r, order = residue(H, x, a)
    return sp.factor(r), den, order
H1, den1, o1 = constant_term(F1)
H2, den2, o2 = constant_term(F2)
print("      denominators in x after the y-integration:", den1, " and ", den2)
ok("Step 5: first residue  = (1-a)(1-b)(N1 + ab(1-a)^2(1-b)^2)/(1-a-b)^5, pole of order %d at x=a" % o1,
   sp.cancel(H1 - (1-a)*(1-b)*(N1+a*b*(1-a)**2*(1-b)**2)/(1-a-b)**5) == 0)
ok("Step 5: second residue = ab(1-a)^3(1-b)^3/(1-a-b)^5, pole of order %d at x=a" % o2, sp.cancel(H2 - a*b*(1-a)**3*(1-b)**3/(1-a-b)**5) == 0)
G4 = sp.cancel(H1-H2)
ok("Theorem 7.1: Phi^2 (first residue - second residue) = N1/((1-a)(1-b)(1-a-b)^5)",
   sp.cancel(G4/((1-a)**2*(1-b)**2) - N1/((1-a)*(1-b)*(1-a-b)**5)) == 0)
# the decomposition of Theorem 6.1
d = 1-a-b
Mfun = 1/((1-a)*(1-b)*(1-a*b))
XdX = lambda f: X*((1-a)*sp.diff(f, a)+b*sp.diff(f, b))/d
YdY = lambda f: Y*(a*sp.diff(f, a)+(1-b)*sp.diff(f, b))/d
M1 = XdX(Mfun)+YdY(Mfun)-X*Y*Mfun**2 + N1/((1-a)*(1-b)*d**5)/(1-a*b)**2 + X*Y/d**4/(1-a*b)**3
ok("proof of Theorem 8.1: the five terms add up to K1/((1-a)(1-b)(1-ab)^3(1-a-b)^5)",
   sp.cancel(M1 - K1/((1-a)*(1-b)*(1-a*b)**3*d**5)) == 0)
ok("proof of Theorem 8.1: the first three terms are (sigma+tau-sigma tau)/((1-a)(1-b)(1-ab)^2(1-a-b))",
   sp.cancel(XdX(Mfun)+YdY(Mfun)-X*Y*Mfun**2 - (s+p-s*p)/((1-a)*(1-b)*(1-a*b)**2*d)) == 0)
ok("K1 = (sigma+tau-sigma tau)(1-tau)(1-sigma)^4 + (1-tau) N1 + tau (1-sigma+tau)^2 (1-sigma)",
   sp.expand(K1 - ((s+p-s*p)*(1-p)*(1-s)**4 + (1-p)*N1 + p*(1-s+p)**2*(1-s))) == 0)

# ----------------------------------------------------------------------------- Part 5
print("Part 5: corollaries")
NT = 9
m1 = XY_coeffs(*closed["M(m,n,1)  Theorem 8.1"], NT)
def T_gamma1(al, be):
    if al == 0 and be == 0: return m1[(0, 0)]
    if al == 0: return sum(comb(be-1, n-1)*m1[(0, n)] for n in range(1, be+1))
    if be == 0: return sum(comb(al-1, m-1)*m1[(m, 0)] for m in range(1, al+1))
    return sum(comb(al-1, m-1)*comb(be-1, n-1)*m1[(m, n)] for m in range(1, al+1) for n in range(1, be+1))
TAB2 = [[1, 4, 12, 33, 86, 216, 528], [4, 29, 129, 478, 1592, 4936, 14528], [12, 129, 780, 3687, 15075, 55888, 192897],
        [33, 478, 3687, 21304, 103516, 446977, 1769675], [86, 1592, 15075, 103516, 584423, 2884247, 12888281],
        [216, 4936, 55888, 446977, 2884247, 16043045, 79928106], [528, 14528, 192897, 1769675, 12888281, 79928106, 439773327]]
ok("Theorem 8.1 reproduces Table 2 (0 <= alpha, beta <= 6)", all(T_gamma1(i, j) == TAB2[i][j] for i in range(7) for j in range(7)))
ok("y = 0: T(al,0,1) = (al^2+13 al+18) 2^(al-4)  (EMM, Corollary 3.6), 1 <= al <= %d" % NT,
   all(16*T_gamma1(al, 0) == (al*al+13*al+18)*2**al for al in range(1, NT+1)))
ok("al = be = 0 and symmetry", T_gamma1(0, 0) == 1 and all(T_gamma1(i, j) == T_gamma1(j, i) for i in range(NT+1) for j in range(NT+1)))
t = sp.symbols('t')
def lead(H, nmax):          # [w^n] H(t) with t = w(1+t)^2
    out = []
    for n in range(nmax+1):
        e = sp.series(H*(1+t)**(2*n-1)*(1-t), t, 0, n+1).removeO()
        out.append(int(sp.Poly(e, t).coeff_monomial(t**n)) if n > 0 else int(e.subs(t, 0)))
    return out
c1 = lead((1+t)**3*(1+3*t**2+t**3)/(1-t)**5, 8)
c1b = [sum(comb(2*be+2, be-j)*(comb(j+3, 3)+3*comb(j+1, 3)+comb(j, 3)) for j in range(be+1)) for be in range(9)]
u, om = sp.symbols('u omega')
def ell_u(be):
    e = sp.series((1-3*u+6*u**2-3*u**3)/((1-u)**(be+2)*(1-2*u)**4), u, 0, be+1).removeO()
    return int(sp.Poly(e, u).coeff_monomial(u**be)) if be > 0 else 1
ell_closed = [sp.Rational(5*be*be+29*be+30, 12)*comb(2*be+2, be+1)-(be+2)*2**(2*be+1) for be in range(9)]
sq = sp.sqrt(1-4*om)
ser = sp.series((5-3*sq+3*sq**2+3*sq**3)/(4*sq**5*(1+sq)), om, 0, 9).removeO()
ell_gf = [int(sp.Poly(ser, om).coeff_monomial(om**k)) for k in range(9)]
ok("Corollary 8.2: ell_beta = 1, 8, 52, 305, 1674, 8764, 44288, 217743 (transfer-matrix values of c(q^be r)); four expressions agree",
   c1[:8] == [1, 8, 52, 305, 1674, 8764, 44288, 217743] and c1 == c1b == [ell_u(be) for be in range(9)] == ell_closed == ell_gf)
ep = sp.Symbol('epsilon')
subs_cor = {a: (1-ep)/(1-ep*u), b: ep*u}          # X = 1-epsilon, b = epsilon*u, a = X/(1-b)
N1lead = sp.cancel(N1.subs(subs_cor, simultaneous=True)/ep**3).subs(ep, 0)
ok("Corollary 8.2: N1 = eps^3 (1-3u+6u^2-3u^3) + O(eps^4) for X = 1-eps, b = eps u", sp.expand(N1lead-(1-3*u+6*u**2-3*u**3)) == 0)
M1full = K1/((1-a)*(1-b)*(1-a*b)**3*(1-a-b)**5)
Theta0 = sp.cancel((M1full.subs(subs_cor, simultaneous=True)*ep**3)).subs(ep, 0)
ok("Corollary 8.2: eps^3 M_1 -> (1-3u+6u^2-3u^3)/((1-u)(1-2u)^5) as eps -> 0",
   sp.cancel(Theta0-(1-3*u+6*u**2-3*u**3)/((1-u)*(1-2*u)**5)) == 0)
def cat_u(be):
    e = sp.series((1-2*u)/(1-u)**(be+2), u, 0, be+1).removeO()
    return int(sp.Poly(e, u).coeff_monomial(u**be)) if be > 0 else 1
ok("two primes: [u^be] (1-2u)/(1-u)^(be+2) is the Catalan number", all(cat_u(be) == comb(2*be, be)//(be+1) for be in range(9)))
n2 = 2+20*t+112*t**2+378*t**3+712*t**4+733*t**5+274*t**6-13*t**7-8*t**8
# n2 is the leading part of N2 at a -> 1, b = eps*t
eps = sp.symbols('eps')
lim = sp.limit(sp.cancel(N2.subs({a: 1-eps, b: eps*t})/eps**8), eps, 0)
ok("leading part of N2 at a = 1-eps, b = eps t is eps^8 n2(t)", sp.expand(lim-n2) == 0)
c2 = lead((1+t)**5*n2/(1-t)**11, 7)
ser2 = sp.series((1105-540*sq-1798*sq**2+1900*sq**3-4*sq**4-692*sq**5+326*sq**6-28*sq**7-13*sq**8)/(32*sq**11*(1+sq)**2), om, 0, 8).removeO()
ok("conjectural values for c(q^be r^2): 2, 52, 798, 9298, 90580, 776445, 6043342, 43618435 (transfer-matrix values); both forms",
   c2 == [2, 52, 798, 9298, 90580, 776445, 6043342, 43618435] == [int(sp.Poly(ser2, om).coeff_monomial(om**k)) for k in range(8)])
n3 = (5+185*t+2783*t**2+23858*t**3+126102*t**4+428465*t**5+937648*t**6+1279479*t**7+998561*t**8+355481*t**9
      +4467*t**10-16773*t**11+420*t**12+539*t**13+30*t**14)
lim3 = sp.expand(sp.expand(N3.subs({a: 1-eps, b: eps*t}))/eps**14).subs(eps, 0)
ok("leading part of N3 at a = 1-eps, b = eps t is eps^14 n3(t)", sp.expand(lim3-n3) == 0)
ok("conjectural values for c(q^be r^3): 5, 305, 9298, 193292, 3109380, 41478961, 479300040 (transfer-matrix values)",
   lead((1+t)**7*n3/(1-t)**17, 6) == [5, 305, 9298, 193292, 3109380, 41478961, 479300040])
print("all checks passed in %.0f s" % (time.time()-t00))
