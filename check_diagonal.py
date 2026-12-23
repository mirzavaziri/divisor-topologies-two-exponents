#!/usr/bin/env python3
"""
Checks for Section 5 (the diagonal d_n = T(n,n)) of the paper
    "Divisor topologies on p^alpha q^beta and p^alpha q^beta r".
Requires Python 3 with sympy and mpmath.

It checks, in exact arithmetic unless stated otherwise:
  1. the values T(alpha,beta) from the explicit formula of Theorem 4.2;
  2. the telescoping identity (2) behind the differential equation of Theorem 5.2,
     by Hermite reduction with a certificate; and that the zeros of the factor
     q_1(t) are apparent singularities;
  3. the differential equation on the power series of J and of V = t(2D-1);
  4. the recurrence of Theorem 5.3 on the computed values;
  5. that the order-10 recurrence read off from the differential equation is a left
     multiple of the order-4 recurrence (this is what proves Theorem 5.3);
  6. the asymptotic constant 32*sqrt(35)/(63*pi) of Theorem 5.4, numerically.
In the code, f is the integrand of J (phi in the paper), a6 is q_1, q6 is q_0,
U is the series V, b_n are its coefficients v_n, and A6, B1, B2, B3 are E_0,...,E_3.
Running time: well under a minute.
"""
import time
import sympy as sp
import mpmath as mp

t, u, n = sp.symbols('t u n')

# ----------------------------------------------------------------------
# Formulas as printed in the paper
# ----------------------------------------------------------------------
q6 = 1865*t**6 - 6276*t**5 + 4089*t**4 + 4138*t**3 - 1948*t**2 + 104*t - 64
a6 = 1775*t**6 - 6751*t**5 - 5693*t**4 + 26483*t**3 - 2866*t**2 - 60*t + 72
P_NOTE = [
    -480*q6,
    240*(2*t + 3)*q6,
    3*(44375*t**10 - 319700*t**9 + 6270*t**8 + 3681988*t**7 - 9772877*t**6
       + 10907800*t**5 - 5712840*t**4 + 394600*t**3 + 108272*t**2 - 60288*t + 960),
    t*(221875*t**10 - 1861100*t**9 + 4315254*t**8 + 3684128*t**7 - 30817609*t**6
       + 49181776*t**5 - 30242136*t**4 + 3571980*t**3 + 192056*t**2 - 115632*t + 3168),
    t**2*(t - 4)*(t - 2)*(t - 1)*(25*t - 1)*a6,
]
A6 = 1386*n**6 + 14928*n**5 + 55915*n**4 + 82054*n**3 + 41385*n**2 + 41862*n + 63288
B1 = (121968*n**8 + 2254758*n**7 + 16785079*n**6 + 64672237*n**5 + 139315340*n**4
      + 174991907*n**3 + 144015249*n**2 + 95270298*n + 38027460)
B2 = (164934*n**9 + 3659082*n**8 + 34047873*n**7 + 172475157*n**6 + 517487989*n**5
      + 945444815*n**4 + 1079587476*n**3 + 875309450*n**2 + 629801816*n + 295546400)
B3 = (148302*n**9 + 3579276*n**8 + 36190565*n**7 + 197449370*n**6 + 622443365*n**5
      + 1126291727*n**4 + 1126693634*n**3 + 767454443*n**2 + 804285102*n + 596323080)
C_NOTE = [
    25*n**2*(n + 1)*(n + 2)*A6.subs(n, n + 1),
    -2*(n + 1)*(n + 2)*B1,
    3*(n + 2)*B2,
    -2*(n + 4)*B3,
    4*(n + 4)*(n + 5)**2*(2*n + 11)*A6,
]


def section(title):
    print("\n== " + title, flush=True)


# ----------------------------------------------------------------------
# 1. Values of T(alpha,beta)
# ----------------------------------------------------------------------
def binomial_table(m):
    rows = [[1]]
    for k in range(1, m + 1):
        prev = rows[-1]
        rows.append([1] + [prev[j - 1] + prev[j] for j in range(1, k)] + [1])
    return rows


def mergings_table(N, B):
    """M(a,b) = sum_r (r+1)/(a+b-r+1) C(a+b-r+1,a-r) C(a+b-r+1,b-r)."""
    M = [[0]*(N + 1) for _ in range(N + 1)]
    for a in range(N + 1):
        for b in range(a, N + 1):
            s = 0
            for r in range(a + 1):
                m = a + b - r + 1
                val, rem = divmod((r + 1)*B[m][a - r]*B[m][b - r], m)
                assert rem == 0
                s += val
            M[a][b] = M[b][a] = s
    return M


def T_table(N):
    B = binomial_table(2*N + 2)
    M = mergings_table(N, B)

    def comp(al, k):          # number of compositions of al into k parts
        if k == 0:
            return 1 if al == 0 else 0
        return B[al - 1][k - 1] if al >= k else 0

    return [[sum(comp(al, a)*comp(be, b)*M[a][b]
                 for a in range(al + 1) for b in range(be + 1))
             for be in range(N + 1)] for al in range(N + 1)]


def diagonal(N):
    B = binomial_table(2*N + 2)
    M = mergings_table(N, B)
    d = [1]
    for m in range(1, N + 1):
        row = B[m - 1]
        d.append(sum(row[a - 1]*sum(row[b - 1]*M[a][b] for b in range(1, m + 1))
                     for a in range(1, m + 1)))
    return d


section("1. values of T")
expected = [[1, 1, 2, 4, 8, 16, 32],
            [1, 4, 12, 33, 86, 216, 528],
            [2, 12, 49, 172, 551, 1658, 4764],
            [4, 33, 172, 736, 2795, 9778, 32191],
            [8, 86, 551, 2795, 12299, 49062, 181957],
            [16, 216, 1658, 9778, 49062, 220100, 908410],
            [32, 528, 4764, 32191, 181957, 908410, 4133672]]
assert T_table(6) == expected
NDATA = 140
d = diagonal(NDATA)
print("table of T(alpha,beta), 0<=alpha,beta<=6: ok")
print("d_0..d_9 =", d[:10])

# ----------------------------------------------------------------------
# 2. Hermite reduction with certificate
#    f = (1-u) Delta / (u Y),  Y^2 = P4 = Delta*Gamma
# ----------------------------------------------------------------------
section("2. telescoping identity L(f) = d/du (C/Y)")
t0 = time.time()
Delta = (1 - 2*u)**2 - 2*t + t**2
Gamma = (u + t)**2 - 4*t
P4 = sp.expand(Delta*Gamma)
K = sp.QQ.frac_field(t)


def P(e):
    return sp.Poly(sp.expand(e), u, domain=K)


P4p = P(P4)
dP4 = P4p.diff(u)
P4t = P(sp.diff(P4, t))
S_, T_, g_ = sp.gcdex(P4p, dP4)
assert g_.degree() == 0
T_ = T_*P(1/g_.as_expr())            # T_*P4' = 1 (mod P4)
JMAX = 3                             # the certificate is kept as  num/(P4^JMAX Y)


def reduce(N, j):
    """N/(u P4^j Y) = (a0 + a1 u + a2 u^2)/Y + a/(u Y) + d/du( cert/(P4^JMAX Y) )."""
    cert = P(0)
    a = sp.cancel(N.eval(0)/P4p.eval(0)**j)
    N1, rem = sp.div(N - P(a)*P4p**j, P(u))
    assert rem.is_zero
    while j >= 1:
        Bp = (N1*T_).rem(P4p)
        Ap, rem = sp.div(N1 - Bp*dP4, P4p)
        assert rem.is_zero
        N1 = Ap + Bp.diff(u)*P(sp.Rational(2, 2*j - 1))
        # B P4'/(P4^j Y) = B'/((j-1/2) P4^(j-1) Y) - (1/(j-1/2)) d/du( B/(P4^(j-1) Y) )
        cert += P(-sp.Rational(2, 2*j - 1))*Bp*P4p**(JMAX - j + 1)
        j -= 1
    lc4 = P4p.LC()
    while N1.degree() >= 3:
        m = N1.degree() - 3
        c = sp.cancel(N1.LC()/((m + 2)*lc4))
        N1 = N1 - P(c)*(P(m*u**(m - 1) if m > 0 else 0)*P4p
                        + P(u**m)*dP4*P(sp.Rational(1, 2)))
        # d/du( c u^m Y ) = c (m u^(m-1) P4 + u^m P4'/2)/Y,  and  u^m Y = u^m P4/Y
        cert += P(c)*P(u**m)*P4p**(JMAX + 1)
    return [sp.cancel(N1.coeff_monomial(u**k)) for k in range(3)] + [a], cert


N_, j_ = P((1 - u)*Delta), 0
vecs, certs, forms = [], [], []
for i in range(5):
    forms.append((N_, j_))
    v, c = reduce(N_, j_)
    vecs.append(v)
    certs.append(c)
    N_, j_ = (P(sp.diff(N_.as_expr(), t))*P4p - P(sp.Rational(2*j_ + 1, 2))*N_*P4t,
              j_ + 1)
# the reductions of f and of its first three t-derivatives are independent over Q(t) ...
assert sp.cancel(sp.Matrix(vecs[:4]).det()) != 0
# ... and the combination with the coefficients printed in the paper vanishes
assert all(sp.cancel(sum(P_NOTE[i]*vecs[i][k] for i in range(5))) == 0 for k in range(4))
print("reductions of f, f_t, f_tt, f_ttt are independent; L of the paper is a telescoper: ok")
# certificate G = Cnum/(P4^JMAX Y):  dG/du = (Cnum' P4 - (JMAX + 1/2) Cnum P4')/(P4^(JMAX+1) Y)
Cnum = sum((P(P_NOTE[i])*certs[i] for i in range(5)), P(0))
lhs = sum((P(P_NOTE[i])*forms[i][0]*P4p**(JMAX + 1 - forms[i][1]) for i in range(5)), P(0))
rhs = P(u)*(Cnum.diff(u)*P4p - P(sp.Rational(2*JMAX + 1, 2))*Cnum*dP4)
assert (lhs - rhs).is_zero
print("identity  sum_i p_i d^i f/dt^i = d/du (C/Y)  holds identically: ok")
tden = sp.factor(sp.lcm([sp.fraction(sp.cancel(c))[1] for c in Cnum.all_coeffs()]))
print("C = Cnum/(D(t) P4^3), Cnum of degree %d in u, D(t) = %s" % (Cnum.degree(), tden))
print("time %.0f s" % (time.time() - t0))

# trivial solutions
for sol in (2*t + 3, (1 - t)/sp.sqrt(t*(t - 4))):
    assert sp.simplify(sum(P_NOTE[i]*sp.diff(sol, t, i) for i in range(5))) == 0
print("2t+3 and (1-t)/sqrt(t(t-4)) are solutions of L: ok")

# the zeros of a(t) are apparent singularities: exponents 0,1,2,4 and no logarithm
r_, x_ = sp.symbols('r x')
a_r = sp.Poly(a6.subs(t, r_), r_)


def mod_a(e):
    return sp.Poly(sp.expand(e), r_).rem(a_r).as_expr()


ys = sp.symbols('y0:6')
yser = sum(ys[k]*x_**k for k in range(6))
Ly = sp.Poly(sp.expand(sum(sp.expand(P_NOTE[i].subs(t, r_ + x_))*sp.diff(yser, x_, i)
                           for i in range(5))), x_)
eq0, eq1 = Ly.coeff_monomial(1), Ly.coeff_monomial(x_)
assert mod_a(sp.Poly(eq1, *ys).coeff_monomial(ys[4])) == 0          # exponent 4
k0, k1 = sp.Poly(eq0, *ys).coeff_monomial(ys[3]), sp.Poly(eq1, *ys).coeff_monomial(ys[3])
assert mod_a(P_NOTE[3].subs(t, r_)) != 0
comb = sp.Poly(sp.expand(eq1*k0 - eq0*k1), *ys)
assert all(mod_a(comb.coeff_monomial(v)) == 0 for v in ys)          # no logarithm
print("the zeros of q_1(t) are apparent singularities (exponents 0,1,2,4, no logarithm): ok")

# ----------------------------------------------------------------------
# 3. The differential equation on power series
# ----------------------------------------------------------------------
section("3. L on the series of J and U")
pc = [[int(c) for c in sp.Poly(sp.expand(p), t).all_coeffs()[::-1]] for p in P_NOTE]


def falling(x, i):
    r = 1
    for k in range(i):
        r *= (x - k)
    return r


def L_coefficient(seq, m):
    s = 0
    for i in range(5):
        for k, c in enumerate(pc[i]):
            idx = m + i - k
            if c and 0 <= idx < len(seq):
                s += c*falling(idx, i)*seq[idx]
    return s


J = [-3, -1 - 2*d[0]] + [-2*x for x in d[1:]]           # J = -3 - t - 2 t D(t)
U = [0, 2*d[0] - 1] + [2*x for x in d[1:]]              # U = t (2 D(t) - 1)
top = NDATA - 12
assert all(L_coefficient(J, m) == 0 for m in range(top))
assert all(L_coefficient(U, m) == 0 for m in range(top))
print("L J = 0 and L V = 0 through t^%d: ok" % (top - 1))

# ----------------------------------------------------------------------
# 4. Recurrence of order 4
# ----------------------------------------------------------------------
section("4. recurrence of order 4")
cpoly = [[int(x) for x in sp.Poly(sp.expand(c), n).all_coeffs()] for c in C_NOTE]


def cval(i, m):
    r = 0
    for x in cpoly[i]:
        r = r*m + x
    return r


assert all(sum(cval(i, m)*d[m + i] for i in range(5)) == 0 for m in range(NDATA - 3))
print("sum_i c_i(n) d_{n+i} = 0 for 0 <= n <= %d: ok" % (NDATA - 4))
lead = [sp.Poly(sp.expand(c), n).LC() for c in C_NOTE]
lam = sp.symbols('lambda')
print("characteristic polynomial:", sp.factor(sum(lead[i]*lam**i for i in range(5))))

# ----------------------------------------------------------------------
# 5. The order-10 recurrence from L is a left multiple of the order-4 one
# ----------------------------------------------------------------------
section("5. right division of the order-10 recurrence")
m_ = sp.symbols('m')
Cs = {}
for i in range(5):
    for k, c in enumerate(pc[i]):
        if c:
            Cs[i - k] = Cs.get(i - k, 0) + c*sp.prod([(m_ + i - k - j) for j in range(i)])
smin, smax = min(Cs), max(Cs)
# recurrence for b_n = [t^(n+1)] U:  sum_j R10[j](n) b_{n+j} = 0  (n >= 0)
R10 = [sp.expand(Cs.get(j + smin, 0).subs(m_, n - smin + 1)) for j in range(smax - smin + 1)]
b = [1] + [2*x for x in d[1:]]
assert all(sum(int(R10[j].subs(n, k))*b[k + j] for j in range(len(R10))) == 0
           for k in range(0, 40))
A = list(R10)
Bop = [sp.expand(c) for c in C_NOTE]
Q = [0]*(len(A) - len(Bop) + 1)
for k in range(len(A) - 1, len(Bop) - 2, -1):
    sh = k - (len(Bop) - 1)
    qk = sp.cancel(A[k]/Bop[-1].subs(n, n + sh))
    Q[sh] = qk
    for j in range(len(Bop)):
        A[j + sh] = sp.cancel(A[j + sh] - qk*Bop[j].subs(n, n + sh))
assert all(sp.simplify(x) == 0 for x in A)
print("order-10 recurrence = Q * (order-4 recurrence), remainder 0: ok")
print("order of Q:", len(Q) - 1)
print("leading coefficient of Q :", sp.factor(Q[-1]))
print("trailing coefficient of Q:", sp.factor(Q[0]))
dens = sp.lcm([sp.fraction(sp.together(x))[1] for x in Q])
facs = [f for f, _ in sp.factor_list(dens)[1]]
assert all(all(c > 0 for c in sp.Poly(f, n).all_coeffs()) for f in facs)
print("all denominators of Q have positive coefficients (no root n >= 0): ok")
e = [sum(cval(i, k)*b[k + i] for i in range(5)) for k in range(6)]
assert e == [0]*6
print("the order-4 recurrence holds for v at n = 0..5 (initial conditions for Q): ok")

# ----------------------------------------------------------------------
# 6. Asymptotics (numerical)
# ----------------------------------------------------------------------
section("6. asymptotic constant (numerical)")
NBIG = 3000
dd = list(d[:8])
for m in range(4, NBIG - 3):
    num = -(cval(0, m)*dd[m] + cval(1, m)*dd[m + 1] + cval(2, m)*dd[m + 2] + cval(3, m)*dd[m + 3])
    val, rem = divmod(num, cval(4, m))
    assert rem == 0
    dd.append(val)
assert dd[:len(d)] == d
mp.mp.dps = 50
Cconst = 32*mp.sqrt(35)/(63*mp.pi)
a1, a2 = mp.mpf(-149)/49, mp.mpf(1027961)/148176
print("C = 32 sqrt(35)/(63 pi) =", mp.nstr(Cconst, 30))
for m in (100, 1000, NBIG - 1):
    x = mp.mpf(dd[m])*mp.mpf(m)**2/mp.mpf(25)**m
    print("n = %5d:  d_n n^2/25^n = %s,   divided by (1 + a1/n + a2/n^2): %s"
          % (m, mp.nstr(x, 15), mp.nstr(x/(1 + a1/m + a2/m**2), 15)))
print("\nall checks passed")
