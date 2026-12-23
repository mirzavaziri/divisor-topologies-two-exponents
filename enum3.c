// Brute-force enumeration of admissible preorders on a disjoint union of chains.
// usage: enum3 s1 s2 ... sr
// Output: T (all admissible preorders), M (mergings: no two elements of one chain equivalent),
//         N (mergings with no class meeting all chains), F (antisymmetric = partial orders),
//         and, for mergings, the distribution by number of classes of size >= 2.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 20
static int n, r, sz[8], chain_of[MAXN], pos_of[MAXN];
static int npairs, px[MAXN*MAXN], py[MAXN*MAXN];
static unsigned long long cntT, cntM, cntN, cntF;
static unsigned long long byDouble[MAXN+1];   // mergings without full class, by number of 2-chain classes (r=3)
static uint32_t allchains;

typedef struct { uint32_t up[MAXN], dn[MAXN], forb[MAXN]; } State;

static void leaf(const State *s) {
    cntT++;
    int anti = 1, merging = 1, nofull = 1, doubles = 0;
    for (int x = 0; x < n; x++) {
        uint32_t cls = s->up[x] & s->dn[x];          // equivalence class of x
        if (cls != (1u << x)) anti = 0;
        // chains met by the class, and within-chain equivalence
        uint32_t met = 0; int ok = 1;
        for (int y = 0; y < n; y++) if (cls >> y & 1) {
            if (met >> chain_of[y] & 1) ok = 0;
            met |= 1u << chain_of[y];
        }
        if (!ok) merging = 0;
        if (met == allchains) nofull = 0;
        if (__builtin_popcount(cls) == 2 && (cls & ((1u << x) - 1)) == 0) doubles++;
    }
    if (anti) cntF++;
    if (merging) { cntM++; if (nofull) { cntN++; byDouble[doubles]++; } }
}

static void rec(int idx, const State *s) {
    while (idx < npairs && (s->up[px[idx]] >> py[idx] & 1)) idx++;   // already implied
    if (idx == npairs) { leaf(s); return; }
    int x = px[idx], y = py[idx];
    // branch 1: x not below y
    State t = *s;
    t.forb[x] |= 1u << y;
    rec(idx + 1, &t);
    // branch 2: x below y, take transitive closure
    t = *s;
    uint32_t P = s->dn[x], Q = s->up[y];        // P below-or-equal x, Q above-or-equal y
    int ok = 1;
    for (int p = 0; p < n && ok; p++) if (P >> p & 1) {
        t.up[p] |= Q;
        if (t.up[p] & t.forb[p]) ok = 0;
    }
    if (!ok) return;
    for (int q = 0; q < n; q++) if (Q >> q & 1) t.dn[q] |= P;
    rec(idx + 1, &t);
}

int main(int argc, char **argv) {
    r = argc - 1; n = 0;
    for (int c = 0; c < r; c++) { sz[c] = atoi(argv[c + 1]); for (int i = 0; i < sz[c]; i++) { chain_of[n] = c; pos_of[n] = i; n++; } }
    allchains = 0; for (int c = 0; c < r; c++) if (sz[c] > 0) allchains |= 1u << c;
    State s; memset(&s, 0, sizeof s);
    for (int x = 0; x < n; x++) for (int y = 0; y < n; y++)
        if (chain_of[x] == chain_of[y] && pos_of[x] <= pos_of[y]) { s.up[x] |= 1u << y; s.dn[y] |= 1u << x; }
    npairs = 0;
    for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) if (x != y && !(s.up[x] >> y & 1)) { px[npairs] = x; py[npairs] = y; npairs++; }
    rec(0, &s);
    printf("sizes"); for (int c = 0; c < r; c++) printf(" %d", sz[c]);
    printf("  T=%llu M=%llu N=%llu F=%llu  doubles:", cntT, cntM, cntN, cntF);
    for (int k = 0; k <= n; k++) if (byDouble[k]) printf(" %d:%llu", k, byDouble[k]);
    printf("\n");
    return 0;
}
