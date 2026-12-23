// m3.c -- mergings and partial orders on three chains by chain insertion
// Ancillary file of "Divisor topologies on p^alpha q^beta and p^alpha q^beta r" (Section 10).
//
//   M(m,n,k): number of preorders on the disjoint union of chains A (m), B (n), C (k) that
//             contain the three chain orders and in which no two elements of the same chain
//             are equivalent ("mergings").
//   F(m,n,k): number of partial orders containing the three chain orders.
//
//   Usage:   ./m3 n k mmax        prints M(m,n,k) for m = 0..mmax
//            ./m3 n k mmax p      prints F(m,n,k) for m = 0..mmax
//   Build:   gcc -O3 -march=native -o m3 m3.c
//
//   The number of divisor topologies on p^al q^be r^ga is
//       T(al,be,ga) = sum_{m,n,k} C(al-1,m-1) C(be-1,n-1) C(ga-1,k-1) M(m,n,k)     (al,be,ga >= 1).
//
//   Method: enumerate the mergings R of B and C.  An element of A is either equivalent to a
//   class of R (a "joined" position, usable at most once) or a new point given by its lower
//   set and its upper set in R.  Both kinds of positions are points (j,l,jc,lc) of
//   {0..n}^2 x {0..k}^2, where the lower set contains the first j elements of B and the first
//   jc of C, and the complement of the upper set the first l resp. lc; the chain A is a
//   sequence of positions that is weakly increasing in the product order.  Counting such
//   sequences is done by four-dimensional prefix sums.  Counters are 128-bit.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static int n,c,mmax,posets_only=0;
static int us[20],vs[20],es[20];     // strict data u'_s, v'_s and flag e_s
static u128 cnt[80];
static void pr(u128 x){ char b[64]; int k=0; if(x==0){printf("0");return;} while(x){b[k++]='0'+(int)(x%10); x/=10;} while(k--) putchar(b[k]); }
#define IDX(j,l,jc,lc) ((((j)*(n+1)+(l))*(c+1)+(jc))*(c+1)+(lc))
static unsigned char *kind=NULL; static u128 *f=NULL,*g=NULL;
static void process(void){
    int sz=(n+1)*(n+1)*(c+1)*(c+1);
    if(!kind){ kind=malloc(sz); f=malloc(sz*sizeof(u128)); g=malloc(sz*sizeof(u128)); }
    int U[22],V[22];
    U[0]=0; V[0]=0; for(int s=1;s<=c;s++){U[s]=us[s]+es[s];V[s]=vs[s]-es[s];} U[c+1]=n; V[c+1]=n;
    memset(kind,0,sz);
    for(int j=0;j<=n;j++) for(int l=j;l<=n;l++) for(int jc=0;jc<=c;jc++) for(int lc=jc;lc<=c;lc++){
        int ok = U[jc]<=j && j<=V[jc+1] && j<=U[lc+1] && U[lc]<=l && V[jc]<=l && l<=V[lc+1];
        if(ok) kind[IDX(j,l,jc,lc)]=1;                    // new point
    }
    // joined positions
    if(!posets_only) for(int s=1;s<=c;s++) kind[IDX(U[s],V[s],s,s-1)]=2;
    if(!posets_only) for(int t=1;t<=n;t++){
        int flagged=0; for(int s=1;s<=c;s++) if(es[s] && vs[s]==t) flagged=1;
        if(flagged) continue;
        int a=0,b=0; for(int s=1;s<=c;s++){ if(V[s]<t) a++; if(U[s]<t) b++; }
        kind[IDX(t,t-1,a,b)]=2;
    }
    cnt[0]+=1;
    u128 tot=0;
    for(int i=0;i<sz;i++){ f[i]=kind[i]?1:0; tot+=f[i]; }
    cnt[1]+=tot;
    for(int m=2;m<=mmax;m++){
        memcpy(g,f,sz*sizeof(u128));
        for(int j=1;j<=n;j++) for(int l=0;l<=n;l++) for(int jc=0;jc<=c;jc++) for(int lc=0;lc<=c;lc++) g[IDX(j,l,jc,lc)]+=g[IDX(j-1,l,jc,lc)];
        for(int j=0;j<=n;j++) for(int l=1;l<=n;l++) for(int jc=0;jc<=c;jc++) for(int lc=0;lc<=c;lc++) g[IDX(j,l,jc,lc)]+=g[IDX(j,l-1,jc,lc)];
        for(int j=0;j<=n;j++) for(int l=0;l<=n;l++) for(int jc=1;jc<=c;jc++) for(int lc=0;lc<=c;lc++) g[IDX(j,l,jc,lc)]+=g[IDX(j,l,jc-1,lc)];
        for(int j=0;j<=n;j++) for(int l=0;l<=n;l++) for(int jc=0;jc<=c;jc++) for(int lc=1;lc<=c;lc++) g[IDX(j,l,jc,lc)]+=g[IDX(j,l,jc,lc-1)];
        tot=0;
        for(int i=0;i<sz;i++){
            if(kind[i]==1) f[i]=g[i]; else if(kind[i]==2) f[i]=g[i]-f[i]; else f[i]=0;
            tot+=f[i];
        }
        cnt[m]+=tot;
    }
}
static void rec(int s){
    if(s>c){ process(); return; }
    int pu=(s>1?us[s-1]:0), pv=(s>1?vs[s-1]:0), pe=(s>1?es[s-1]:0);
    for(int e=0;e<=(posets_only?0:1);e++)
      for(int a=pu;a<=n;a++)
        for(int b=(pv>a?pv:a); b<=n; b++){
            if(e && b!=a+1) continue;
            if((e||pe) && s>1 && a<pv) continue;       // v'_{s-1} <= u'_s when a flag is involved
            us[s]=a; vs[s]=b; es[s]=e; rec(s+1);
        }
}
int main(int argc,char**argv){
    n=atoi(argv[1]); c=atoi(argv[2]); mmax=atoi(argv[3]);
    if(argc>4 && argv[4][0]=='p') posets_only=1;
    rec(1);
    for(int m=0;m<=mmax;m++){ pr(cnt[m]); putchar(m<mmax?' ':'\n'); }
    return 0;
}
