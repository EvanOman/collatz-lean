/* Exact unsigned dyadic prefix replay, with overflow checks.  The driver supplies
   the saturated quotients floor(2^(H+k+f)/3^k) as little-endian words. */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
typedef unsigned __int128 U;
static U cutoff[16][128][128], power3[81];
static unsigned memo[16], charges[16], largest_charge;
static uint64_t nodes;
static int fail;
static unsigned val(U x) {
  assert(x);
  uint64_t lo = x;
  return lo ? (unsigned)__builtin_ctzll(lo) : 64U+(unsigned)__builtin_ctzll((uint64_t)(x>>64));
}
static U mul(U x,U y) {
  U z;
  if (__builtin_mul_overflow(x,y,&z)) {fprintf(stderr,"exact product too wide\n");exit(3);}
  return z;
}
static void save_charge(unsigned k) { if(k>largest_charge)largest_charge=k; }
static void scan(unsigned n,U v,U d,unsigned e,unsigned paid) {
  if(fail)return;
  ++nodes;
  if(!e)d=0;
  U t = 1ULL<<e, top = v+mul(d,t-1);
  assert(top>=v && top+1);
  if (top<((U)1<<memo[n])) { save_charge(paid+charges[n]); return; }
  if (!n) {
    fprintf(stderr,"endpoint %" PRIu64 "*2^64+%" PRIu64 "\n",(uint64_t)(v>>64),(uint64_t)v);
    fail=1;return;
  }
  U z=v+1;
  unsigned k=val(z),K=k;
  unsigned fd=1;
  U peak=0;
  if(d) {
    unsigned u=val(d);
    if(k>=u) {
      uint64_t a=d>>u, inv=1;
      for(unsigned i=0;i<6;i++)inv*=2-a*inv;
      uint64_t q=(-(uint64_t)(z>>u)*inv)&((1ULL<<e)-1);
      K=val(z+mul(d,q));
    } else {
      assert(k<=80);
      peak=mul(power3[k],z>>k)-1;
      unsigned f=val(peak);
      fd=f<u-k?f:u-k;
    }
  } else {
    assert(k<=80);
    peak=mul(power3[k],z>>k)-1;
    fd=val(peak);
  }
  if (top+1<=cutoff[n][K][fd]) { save_charge(paid+K+charges[n-1]); return; }
  if(!peak) {
    assert(k<=80);
    peak=mul(power3[k],z>>k)-1;
  }
  unsigned f=val(peak), shift=k+f+1;
  if (!d || (shift<128 && val(d)>=shift)) {
    U stride=d?mul(2*power3[k],d>>shift):0;
    scan(n-1,peak>>f,stride,e,paid+k);
  } else {
    assert(e && d<=((U)-1)/2);
    scan(n,v,2*d,e-1,paid);
    scan(n,v+d,2*d,e-1,paid);
  }
}
int main(int argc,char **argv) {
  unsigned len=argc-2;
  assert(len<16 && len);
  assert(fread(cutoff,sizeof(U), (len+1)*128*128,stdin)==(len+1)*128*128);
  power3[0]=1;
  for(unsigned i=1;i<=80;++i)power3[i]=mul(3,power3[i-1]);
  memo[0]=strtoul(argv[1],0,10);
  for(unsigned n=1;n<=len;++n) {
    unsigned B=strtoul(argv[n+1],0,10);
    nodes=0;
    largest_charge=0;
    scan(n,1,2,B-1,0);
    printf("%u circuits at %u bits, %" PRIu64 " nodes, rise cap %u, %s\n",n,B,nodes,largest_charge,fail?"counterexample":"passed");
    fflush(stdout);
    if(fail)return 1;
    memo[n]=B;
    charges[n]=largest_charge;
  }
  return 0;
}
