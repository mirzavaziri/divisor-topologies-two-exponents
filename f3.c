// f3.c -- partial orders on three chains
// Ancillary file of "Divisor topologies on p^alpha q^beta and p^alpha q^beta r" (Section 10).
//
//   F(m,n,k): number of partial orders on the disjoint union of chains of sizes m, n, k that
//             contain the three chain orders.
//   Usage:   ./f3 n k mmax        prints F(m,n,k) for m = 0..mmax
//
// Earlier version, for partial orders only, of the algorithm of m3.c; "./m3 n k mmax p" gives
// the same numbers.  The tables data/F_k*.txt were computed with this program; m3.c reproduces
// F_k1.txt and F_k2.txt completely and F_k3.txt for m,n <= 10.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static int n,c,mmax;
static int up[16],vp[16];           // u'_s, v'_s for s=1..c ; conventions u'_0=0, v'_{c+1}=n etc.
static u128 cnt[64];
static void pr(u128 x){ char b[64]; int k=0; if(x==0){printf("0");return;} while(x){b[k++]='0'+(int)(x%10); x/=10;} while(k--) putchar(b[k]); }
#define IDX(j,l,jc,lc) ((((j)*(n+1)+(l))*(c+1)+(jc))*(c+1)+(lc))
static void process(void){
    int sz=(n+1)*(n+1)*(c+1)*(c+1);
    static unsigned char *valid=NULL; static u128 *f=NULL,*g=NULL;
    if(!valid){ valid=malloc(sz); f=malloc(sz*sizeof(u128)); g=malloc(sz*sizeof(u128)); }
    int U[18],V[18];
    U[0]=0; V[0]=0; for(int s=1;s<=c;s++){U[s]=up[s];V[s]=vp[s];} U[c+1]=n; V[c+1]=n;
    for(int j=0;j<=n;j++) for(int l=0;l<=n;l++) for(int jc=0;jc<=c;jc++) for(int lc=0;lc<=c;lc++){
        int ok = (j<=l) && (jc<=lc) && U[jc]<=j && j<=V[jc+1] && j<=U[lc+1] && U[lc]<=l && V[jc]<=l && l<=V[lc+1];
        valid[IDX(j,l,jc,lc)]=ok;
    }
    cnt[0]+=1;
    u128 tot=0;
    for(int i=0;i<sz;i++){ f[i]=valid[i]; tot+=f[i]; }
    cnt[1]+=tot;
    for(int m=2;m<=mmax;m++){
        // 4-dim prefix sums of f
        memcpy(g,f,sz*sizeof(u128));
        for(int j=1;j<=n;j++) for(int l=0;l<=n;l++) for(int jc=0;jc<=c;jc++) for(int lc=0;lc<=c;lc++) g[IDX(j,l,jc,lc)]+=g[IDX(j-1,l,jc,lc)];
        for(int j=0;j<=n;j++) for(int l=1;l<=n;l++) for(int jc=0;jc<=c;jc++) for(int lc=0;lc<=c;lc++) g[IDX(j,l,jc,lc)]+=g[IDX(j,l-1,jc,lc)];
        for(int j=0;j<=n;j++) for(int l=0;l<=n;l++) for(int jc=1;jc<=c;jc++) for(int lc=0;lc<=c;lc++) g[IDX(j,l,jc,lc)]+=g[IDX(j,l,jc-1,lc)];
        for(int j=0;j<=n;j++) for(int l=0;l<=n;l++) for(int jc=0;jc<=c;jc++) for(int lc=1;lc<=c;lc++) g[IDX(j,l,jc,lc)]+=g[IDX(j,l,jc,lc-1)];
        tot=0;
        for(int i=0;i<sz;i++){ f[i]= valid[i]? g[i]:0; tot+=f[i]; }
        cnt[m]+=tot;
    }
}
static void rec(int s){
    if(s>c){ process(); return; }
    for(int a=(s>1?up[s-1]:0); a<=n; a++)
        for(int b=(s>1? (vp[s-1]>a?vp[s-1]:a) : a); b<=n; b++){ up[s]=a; vp[s]=b; rec(s+1); }
}
int main(int argc,char**argv){
    n=atoi(argv[1]); c=atoi(argv[2]); mmax=atoi(argv[3]);
    rec(1);
    for(int m=0;m<=mmax;m++){ pr(cnt[m]); putchar(m<mmax?' ':'\n'); }
    return 0;
}
