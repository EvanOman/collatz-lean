/* Exact circular six-term join. Input consists of the alphabet and the six
   canonical 216-bit additive terms produced by wave9_9c.py. Unsigned modular
   operations below are explicitly in the projected cyclic groups. */
#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#include <errno.h>

typedef uint64_t U;
typedef __uint128_t Wide;
typedef struct { U v[4]; } Big;
enum { N = 2089, BITS = 27, B = 1 << BITS };
#define KEY (UINT64_C(1)<<56)
#define PAGE (KEY/4096)
#define MASK54 ((UINT64_C(1)<<54)-1)
#define M UINT64_C(387420489)
static Big terms[6][N];
static U midkey[6][N], tops[6][N], offsets[N], gain;
static uint32_t residues[N];
/* Zero means absent, otherwise one plus the sorted alphabet index. */
static uint16_t alphabet[B/16];
typedef struct { U k, top; uint32_t id; } Pair;
static Pair *pairs[2];
static U *order_keys[2];
static unsigned side_size;

static void *array(size_t n,size_t size) {
    void *p = calloc(n,size);
    if (!p) { fputs("allocation failed\n",stderr); exit(2); }
    return p;
}
static int compare(const void *a,const void *b) {
    U x=((const Pair*)a)->k, y=((const Pair*)b)->k;
    return (x>y)-(x<y);
}
static Big add(Big x,Big y) {
    Wide carry=0;
    for(int i=0;i<4;i++) {
        Wide t=(Wide)x.v[i]+y.v[i]+carry;
        x.v[i]=(U)t; carry=t>>64;
    }
    assert(!carry);
    return x;
}
static U slice(Big x,int bit) {
    unsigned i=(unsigned)bit/64,k=(unsigned)bit%64;
    U out=x.v[i]>>k;
    if(k && i<3) out|=x.v[i+1]<<(64-k);
    return out;
}
static Big tile(Big x, U c) {
    Big z;
    Wide carry=c;
    for(int i=0;i<4;i++) {
        Wide t=(Wide)x.v[i]*M+carry;
        z.v[i]=(U)t; carry=t>>64;
    }
    assert(!carry && !(z.v[0]%(U)B));
    for(int i=0;i<4;i++) z.v[i]=slice(z,i*64+BITS);
    return z;
}
static void read_exact(void *p,size_t n) { if(fread(p,1,n,stdin)!=n) abort(); }
static void init(void) {
    /* The driver serializes the alphabet and four-limb rows in little-endian order. */
    U endian=1; assert(*(unsigned char*)&endian==1);
    read_exact(residues,sizeof residues); read_exact(offsets,sizeof offsets);
    read_exact(terms,sizeof terms);
    assert(getchar()==EOF);
    gain=1;
    for(int j=0;j<6;j++) gain=(U)((Wide)gain*M & MASK54);
    for(unsigned d=0;d<N;d++) {
        unsigned r=residues[d];
        assert(r<B && r%16==8 && !alphabet[r>>4]);
        alphabet[r>>4]=(uint16_t)(d+1);
    }
    for(int j=0;j<6;j++) for(int d=0;d<N;d++) {
        Big z=terms[j][d];
        if(j==0) {
            /* 8 B^6 = 2^165. The borrow from bit 165, if any, stops above
               the extracted middle key but must reach the top limb. */
            U sub=(U)1<<(165-128), old=z.v[2];
            z.v[2]=(U)(((Wide)1<<64)+old-sub);
            /* Add a full period before borrowing into the top limb. */
            z.v[3]+=((U)1<<24)-(old<sub);
        } else if(j>=3) {
            U c=1;
            for(int t=0;t<4;t++) {
                Wide limb=(Wide)(~z.v[t])+c;
                z.v[t]=(U)limb; c=(U)(limb>>64);
            }
        }
        z.v[3]&=(((U)1<<(216-192))-1);
        midkey[j][d]=slice(z,110)&(KEY-1);
        tops[j][d]=slice(z,152);
    }
    side_size=N*N;
    for(int g=0;g<2;g++) {
        Pair *a=array(side_size,sizeof *a); pairs[g]=a;
        U *keys=array(side_size*2,sizeof *keys);order_keys[g]=keys;
        int j=g*3;
        for(unsigned d=0;d<N;d++) for(unsigned e=0;e<N;e++) {
            unsigned i=d*N+e;
            a[i]=(Pair){(midkey[j][d]+midkey[j+1][e])&(KEY-1),
                          (U)((Wide)tops[j][d]+tops[j+1][e]),i};
        }
        qsort(a,side_size,sizeof *a,compare);
        for(unsigned i=0;i<side_size;i++) {
            keys[i]=a[i].k; keys[i+side_size]=a[i].k+KEY;
        }
    }
}
static unsigned lower_bound(const U *a,U key) {
    unsigned lo=0, hi=side_size*2;
    while(lo<hi) { unsigned m=lo+(hi-lo)/2; if(a[m]<key) lo=m+1; else hi=m; }
    return lo;
}
static inline Pair row(int g,unsigned i) {
    if(i>=side_size) i-=side_size;
    return pairs[g][i];
}
static void output(unsigned page,unsigned bits,U a,U b) {
    unsigned digits[6];
    for(int j=2;j>=0;j--) {
        digits[j]=(unsigned)(a%N);a/=N;
        digits[j+3]=(unsigned)(b%N);b/=N;
    }
    Big sum={{0}};
    for(int j=0;j<6;j++) sum=add(sum,terms[j][digits[j]]);
    Big x={{sum.v[0],sum.v[1],sum.v[2]&(((U)1<<34)-1),0}};
    if(x.v[2]>=((U)1<<(bits-128)) || !(x.v[2]|x.v[1]|x.v[0])) return;
    /* x < 2^148. Eight further affine updates fit comfortably in four limbs;
       tile also checks the carry and each exact division before shifting. */
    Big y=x;
    for(int j=0;j<8;j++) {
        U r=y.v[0]&(B-1);
        if((r&15)!=8 || !alphabet[r>>4]) return;
        unsigned d=alphabet[r>>4]-1u;
        assert(j>=6 || d==digits[j]);
        y=tile(y,offsets[d]);
    }
    U r=y.v[0]&(B-1);
    unsigned depth=((r&15)==8 && alphabet[r>>4])?9:8;
    #pragma omp critical(write_results)
    printf("%u %u %" PRIx64 "%016" PRIx64 "%016" PRIx64 "\n",
            page,depth,x.v[2],x.v[1],x.v[0]);
}
enum { RUNS = 64, LOW = 256, HIGH = 1<<19, HASH = HIGH/64 };
static unsigned pre[RUNS],suf[RUNS],np,ns;
static void include(unsigned *arr,unsigned *len,unsigned z) {
    for(unsigned j=0;j<*len;j++) if(arr[j]==z) return;
    assert(*len<RUNS); arr[(*len)++]=z;
}
static unsigned prefix_of[N];
/* With y=x+1 an odd step gives 3y/2 and an even step (y+1)/2.
   Invert all 27 steps from next y=9 mod 16. Each even time j preceded
   by o odds contributes -2^j/3^o at the source. The first three
   zeros and conversion back to x give -8. The first three internal
   zeros depend only on the first three one-run lengths. The remaining
   three depend only on the last three one-run lengths (total 18 ones).
   Both dictionaries have 4^3 entries. The equality is independently
   checked here against every genuine extended source residue. */
static void factor_init(void) {
    const U mod=(U)16*B, mask=mod-1;
    U inv=1;
    for(int j=0;j<5;j++) {
        U product=(U)((Wide)M*inv & mask);
        inv=(U)((Wide)inv*(mod+2-product) & mask);
    }
    assert(((M*inv)&mask)==1);
    U inv3=UINT64_C(0x2aaaaaab); /* inverse of 3 modulo 2^31 */
    for(unsigned d=0;d<N;d++) {
        U a=(9*(U)B*inv+mod-8)&mask, b=0, power=1, n=residues[d];
        int zeros=0;
        for(unsigned j=0;j<27;j++) {
            if(n%2) { n=(3*n+1)/2; power=(power*inv3)&mask; }
            else { if(j>=3) {
                    U neg=mod-((power<<j)&mask);
                    if(zeros++<3) a=(a+neg)&mask; else b=(b+neg)&mask;
                }
                n/=2;
            }
        }
        assert(zeros==6 && !(b&4095) && (a&15)==8);
        assert((((a+b)*M+offsets[d])&mask)==8*(U)B);
        prefix_of[d]=(a&(((U)16*B)-1))>>4;
        include(pre,&np,(a&(((U)16*B)-1))>>4);
        include(suf,&ns,(b&(((U)16*B)-1))>>12);
    }
    assert(np==64 && ns==64);
}
/* If D = A + F modulo 16B with A=8 mod 16 and 4096 dividing F,
   the bucket equality is floor(u/16)-floor(A/16)
                      = floor((v+8)/16) + F/16 (mod 2^27).
   The low eight bits are fixed before building the high 19-bit dictionary.
   Arithmetic checks after lookup exclude the rectangular cover's extra
   combinations and validate the full eighth source. */
typedef struct { U u,mid,id; } Point;
typedef struct { unsigned rid, next; } Link;
typedef struct { unsigned cap,len;Point *raw,*points;unsigned first[LOW+1]; } Buffer;
static void get_points(int g,Buffer *r,U base[N],unsigned ptr[N],U sub,U span,U width,U anchor) {
    unsigned counts[LOW]={0};
    r->len=0;
    for(int d=0;d<N;d++) {
        U lo=base[d]+sub,stop=lo+span+(g?0:width+6);
        unsigned i=ptr[d];
        while(i<2*side_size && order_keys[g][i]<stop) {
            Pair pair=row(g,i);
            /* This cast explicitly takes the low 64 bits BEFORE shifting by
               ten, precisely as in Wave 8C's roundedTop. */
            U top=(U)(((Wide)1<<64)+pair.top+tops[g*3+2][d]+512-anchor);
            U q=(top>>10)+(g?0:8);
            U product=(U)((Wide)gain*q & MASK54);
            U u=((MASK54+1)-product)&MASK54;
            U mid=order_keys[g][i]-lo;
            if(mid<span) ptr[d]=i+1;
            if(r->len==r->cap) {
                assert(r->cap<=UINT_MAX/2);
                r->cap=r->cap?2*r->cap:65536;
                r->raw=realloc(r->raw,(size_t)r->cap*sizeof(Point));
                r->points=realloc(r->points,(size_t)r->cap*sizeof(Point));
                if(!r->raw || !r->points) abort();
            }
            r->raw[r->len++]=(Point){u,mid,(U)pair.id*N+(unsigned)d};
            counts[((u+(g?8:0))>>4)&(LOW-1)]++;
            i++;
        }
    }
    r->first[0]=0;
    for(unsigned j=0;j<LOW;j++) { r->first[j+1]=r->first[j]+counts[j]; counts[j]=r->first[j]; }
    for(unsigned j=0;j<r->len;j++) {
        Point z=r->raw[j]; unsigned bin=((z.u+(g?8:0))>>4)&(LOW-1);
        r->points[counts[bin]++]=z;
    }
}
/* Within one subpage, the right arc is [s,s+width), the left arc
   [s-3,s+2*width+3). Stored coordinates are relative to the respective
   lower endpoints. Duplicate pair-key periods make wraparound an
   ordinary sorted interval and each right triple belongs to one page. */
static void scan_factor(unsigned page,unsigned bits) {
    U width=(U)1<<(bits-110),start=(U)page*PAGE,anchor=(4u*page)&1023,span=width;
    unsigned ptr[2][N]; U base[2][N];
    for(int g=0;g<2;g++) for(int d=0;d<N;d++) {
        base[g][d]=(start+2*KEY-(g?0:3)-midkey[g*3+2][d])&(KEY-1);
        ptr[g][d]=lower_bound(order_keys[g],base[g][d]);
    }
    Buffer buf[2]={0};
    U *bits_seen=array(HASH,sizeof(U));
    unsigned *heads=array(HASH,sizeof(unsigned));
    Link *links=NULL; unsigned cap=0;
    for(U sub=0;sub<PAGE;sub+=span) {
        for(int g=0;g<2;g++) get_points(g,&buf[g],base[g],ptr[g],sub,span,width,anchor);
        for(unsigned b=0;b<LOW;b++) {
            memset(bits_seen,0,HASH*sizeof(U));
            memset(heads,0xff,HASH*sizeof(unsigned));
            unsigned len=0, nr=buf[1].first[b+1]-buf[1].first[b];
            assert(nr<=UINT_MAX/RUNS);
            if(nr*ns>cap) {cap=nr*ns;links=realloc(links,(size_t)cap*sizeof(Link));if(!links)abort();}
            for(unsigned i=buf[1].first[b];i<buf[1].first[b+1];i++) {
                unsigned v=(unsigned)(((buf[1].points[i].u+8)>>12)&(HIGH-1));
                for(unsigned t=0;t<RUNS;t++) {
                    unsigned z=(v+suf[t])&(HIGH-1);
                    bits_seen[z>>6]|=(U)1<<(z&63);
                    /* For a fixed right, several suffixes may share a hash
                       bucket. The full z below identifies one exact suffix. */
                    links[len]=(Link){i,heads[z>>6]};
                    heads[z>>6]=len++;
                }
            }
            for(unsigned t=0;t<RUNS;t++) {
                unsigned bin=(b+pre[t])&(LOW-1);
                for(unsigned i=buf[0].first[bin];i<buf[0].first[bin+1];i++) {
                    Point l=buf[0].points[i];
                    unsigned z=(unsigned)(((l.u>>4)+((U)1<<27)-pre[t])>>8)&(HIGH-1);
                    if(!(bits_seen[z>>6]>> (z&63)&1)) continue;
                    for(unsigned j=heads[z>>6];j!=UINT32_MAX;j=links[j].next) {
                        Point r=buf[1].points[links[j].rid];
                        unsigned sidx=j%RUNS;
                        unsigned v=(unsigned)(((r.u+8)>>12)&(HIGH-1));
                        if(((v+suf[sidx])&(HIGH-1))!=z) continue;
                        if(l.mid<r.mid || l.mid>r.mid+width+6) continue;
                        U end=(l.u+(MASK54+1)-r.u)&MASK54;
                        unsigned res=(unsigned)(end&(B-1));
                        if((res&15)!=8 || !alphabet[res>>4]) continue;
                        U c=offsets[alphabet[res>>4]-1];
                        unsigned next=(unsigned)((((Wide)M*end+c)>>27)&(B-1));
                        if((next&15)==8 && alphabet[next>>4]) {
                            /* Verify the actual alphabet decomposition as well as
                               membership in the 64-by-64 rectangular cover. */
                            unsigned d=alphabet[res>>4]-1;
                            if(pre[t]==prefix_of[d]) output(page,bits,l.id,r.id);
                        }
                    }
                }
            }
        }
    }
    for(int g=0;g<2;g++) {free(buf[g].raw);free(buf[g].points);}
    free(links); free(bits_seen);free(heads);
    #pragma omp critical(write_results)
    { printf("end %u\n",page); fflush(stdout); }
}
static int small_number(const char *s) {
    errno=0; char *end;
    long n=strtol(s,&end,10);
    return !errno && end!=s && !*end && n>=0 && n<=4096?(int)n:-1;
}
int main(int argc,char **argv) {
    if(argc!=5) return 2;
    int lo=small_number(argv[1]),hi=small_number(argv[2]),jobs=small_number(argv[3]),bits=small_number(argv[4]);
    if(lo<0 || hi>4096 || lo>=hi || jobs<1 || jobs>6 || (bits!=147 && bits!=148)) return 2;
    init(); factor_init();
    #pragma omp parallel for num_threads(jobs) schedule(dynamic,1)
    for(int p=lo;p<hi;p++) {
        scan_factor((unsigned)p,(unsigned)bits);
        if((p+1)%128==0) fprintf(stderr,"finished page %d at %d bits\n",p,bits);
    }
    for(int g=0;g<2;g++) {free(pairs[g]); free(order_keys[g]);}
    return 0;
}
