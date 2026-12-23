// Transfer-matrix data for divisor topologies on p^alpha * q^beta * r^gamma.
// usage: transfer beta gamma
// Enumerates the nonempty subsets of the grid [0,beta]x[0,gamma] that are closed under meet and join
// (the set Q(k) of nonempty semi-divisor topologies on k = q^beta r^gamma), with the order
//     e <= f   iff   { d' ^ max(e) : d' in f } subset of e   and   { d v min(f) : d in e } subset of f,
// and prints h_i = sum over e containing the bottom of (#strict chains e=f_0<...<f_i with top in f_i,
// plus the same for i+1), i = 0..2(beta+gamma).  Then
//     T(alpha,beta,gamma) = sum_i C(alpha-1,i) 2^(alpha-1-i) h_i      (alpha >= 1).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef unsigned __int128 u128;
static int B, G, P;                 // grid sizes, number of points
static int meetT[64][64], joinT[64][64], rk[64];
static uint64_t *st; static long nst, cap;

static uint64_t closure(uint64_t S, int x, uint64_t excl, int *ok) {
    // add point x to the closed set S; return the closure, set *ok=0 if an excluded point is needed
    uint64_t newp = 1ull << x, T = S | newp;
    *ok = 1;
    while (newp) {
        int a = __builtin_ctzll(newp); newp &= newp - 1;
        uint64_t rest = T;
        while (rest) {
            int b = __builtin_ctzll(rest); rest &= rest - 1;
            uint64_t add = ((1ull << meetT[a][b]) | (1ull << joinT[a][b])) & ~T;
            if (add) { if (add & excl) { *ok = 0; return 0; } T |= add; newp |= add; }
        }
    }
    return T;
}
static void rec(int idx, uint64_t S, uint64_t excl) {
    if (idx == P) { if (S) { if (nst == cap) { cap = cap ? 2*cap : 1024; st = realloc(st, cap*sizeof *st); } st[nst++] = S; } return; }
    if (S >> idx & 1) { rec(idx + 1, S, excl); return; }
    rec(idx + 1, S, excl | (1ull << idx));
    int ok; uint64_t T = closure(S, idx, excl, &ok);
    if (ok) rec(idx + 1, T, excl);
}
static void print128(u128 v) {
    char buf[64]; int k = 0;
    if (v == 0) { printf("0"); return; }
    while (v) { buf[k++] = '0' + (int)(v % 10); v /= 10; }
    while (k) putchar(buf[--k]);
}
typedef struct { uint64_t s; int mn, mx, r; } Rec;
static int cmp(const void *a, const void *b) { const Rec *x = a, *y = b; return y->r - x->r; }

int main(int argc, char **argv) {
    B = atoi(argv[1]); G = atoi(argv[2]); P = (B + 1) * (G + 1);
    if (P > 63) { fprintf(stderr, "grid too large\n"); return 1; }
    for (int a = 0; a < P; a++) {
        int ai = a / (G + 1), aj = a % (G + 1); rk[a] = ai + aj;
        for (int b = 0; b < P; b++) {
            int bi = b / (G + 1), bj = b % (G + 1);
            meetT[a][b] = (ai < bi ? ai : bi) * (G + 1) + (aj < bj ? aj : bj);
            joinT[a][b] = (ai > bi ? ai : bi) * (G + 1) + (aj > bj ? aj : bj);
        }
    }
    rec(0, 0, 0);
    Rec *R = malloc(nst * sizeof *R);
    for (long i = 0; i < nst; i++) {
        uint64_t s = st[i]; int mn = -1, mx = -1;
        for (uint64_t t = s; t; t &= t - 1) { int a = __builtin_ctzll(t); mn = mn < 0 ? a : meetT[mn][a]; mx = mx < 0 ? a : joinT[mx][a]; }
        R[i].s = s; R[i].mn = mn; R[i].mx = mx; R[i].r = rk[mn] + rk[mx];
    }
    qsort(R, nst, sizeof *R, cmp);            // decreasing rank(min)+rank(max): successors come first
    int L = 2 * (B + G);
    u128 *W = calloc((size_t)nst * (L + 2), sizeof *W);
    int top = P - 1, bot = 0;
    unsigned long long related = 0;
    for (long i = 0; i < nst; i++) {
        uint64_t e = R[i].s; int Me = R[i].mx;
        u128 *We = W + (size_t)i * (L + 2);
        if (e >> top & 1) We[0] = 1;
        for (long j = 0; j < i; j++) {
            if (R[j].r == R[i].r) break;       // equal rank: cannot be strictly above
            int mf = R[j].mn;
            // necessary: min(e) <= min(f), max(e) <= max(f)
            if (meetT[R[i].mn][mf] != R[i].mn || joinT[Me][R[j].mx] != R[j].mx) continue;
            uint64_t f = R[j].s; int ok = 1;
            for (uint64_t t = f; t; t &= t - 1) { int a = __builtin_ctzll(t); if (!(e >> meetT[a][Me] & 1)) { ok = 0; break; } }
            if (!ok) continue;
            for (uint64_t t = e; t; t &= t - 1) { int a = __builtin_ctzll(t); if (!(f >> joinT[a][mf] & 1)) { ok = 0; break; } }
            if (!ok) continue;
            related++;
            u128 *Wf = W + (size_t)j * (L + 2);
            for (int l = 0; l <= L; l++) We[l + 1] += Wf[l];
        }
    }
    printf("beta=%d gamma=%d states=%ld related_pairs=%llu\nh:", B, G, nst, related);
    for (int l = 0; l <= L; l++) {
        u128 h = 0;
        for (long i = 0; i < nst; i++) if (R[i].s >> bot & 1) h += W[(size_t)i * (L + 2) + l] + W[(size_t)i * (L + 2) + l + 1];
        printf(" "); print128(h);
    }
    printf("\n");
    return 0;
}
