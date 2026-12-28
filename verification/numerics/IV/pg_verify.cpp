// Reproducible interval covering for the two proximal-gradient branches.
// g++ -std=c++20 -O3 -fopenmp pg_verify.cpp -o verify && ./verify
// OpenMP is optional. No file inputs. A failed enclosure is never accepted.
#include "pg_low.hpp"
#include "pg_high.hpp"
#include <atomic>
#ifdef _OPENMP
#include <omp.h>
#endif

static constexpr int limit_low=40, limit_high=26;
#ifdef PG_FINE
static constexpr int mesh=32, quadrature=64;
#else
static constexpr int mesh=16, quadrature=32;
#endif

struct Count {
 int64_t boxes=0, leaves=0, pruned=0, bad=0;
 int depth=0;
 I regular=0, tail=0;
 void merge(const Count &v){
   boxes+=v.boxes; leaves+=v.leaves; pruned+=v.pruned; bad+=v.bad;
   regular=mx(regular,v.regular);tail=mx(tail,v.tail);
   depth=max(depth,v.depth);
 }
 void done(int d){++leaves;depth=max(depth,d);}
};
static atomic<int> failures=0;

static void cover_low(Box a,int depth,Count&c){
 if(failures>20)return; // main() will return failure
 ++c.boxes;
 auto &p=a.p,&q=a.q,&l=a.l;
 if(p.h<l.l){++c.pruned;return;}
 p.l=max(p.l,l.l);l.h=min(p.h,l.h);
 if(0<=l && 3*(1-q)<q*(1-l)){++c.pruned;return;}
 int N=mesh;
 if(depth>=21)N*=2;
 if(depth>=29)N*=2;
 if(depth>=34)N*=2;
 int err=check(a,N);
 if(err==0){c.done(depth);return;}
 if(depth>=limit_low){
   if(failures++<10){
    #ifdef _OPENMP
    #pragma omp critical
    #endif
    cerr<<setprecision(11)<<"Unresolved #"<<err<<" p"<<p<<" l"<<l<<" q"<<q<<" x="<<err_x<<endl;
   }
   ++c.bad;return;
 }
 // This heuristic only chooses the split axis. Intervals are closed and touch.
 W scale=6*UNIT-5*q.h;
 W ps=5*(p.h-p.l)*scale,ls=6*(l.h-l.l)*scale,qs=W(50)*(q.h-q.l)*UNIT;
 I *v=&p;
 if(ls>ps&&ls>=qs)v=&l;
 if(qs>ps&&qs>ls)v=&q;
 auto h=v->h;auto m=v->mid().h;
 v->h=m;cover_low(a,depth+1,c);
 v->l=m;v->h=h;cover_low(a,depth+1,c);
}

static void cover_high(I q,I v,bool small,int d,Count&c){
 if(failures>20)return;
 ++c.boxes;
 // For q<=1/2 split in Delta. Above 1/2 use xi=Delta*q/(1-q).
 I D=small?v:v*(1-q)/q;
 if(frac(1,4)<D){++c.pruned;return;}
 D=mn(D,frac(1,4));
 I xi=small?D*q/(1-q):v;
 High box={q,D,xi};
 int n=quadrature;
 for(int level:{10,14,18,22,25})if(d>=level)n*=2;
 bool good=false;
 try{good=cx(box,n);}
 catch(SplitBox){good=false;}
 if(good){c.done(d);return;}
 if(d>=limit_high){
   if(failures++<10){
    #ifdef _OPENMP
    #pragma omp critical
    #endif
    cerr<<setprecision(11)<<"Unresolved q"<<q<<" D"<<D<<" xi"<<xi<<endl;
   }
   ++c.bad;return;
 }
 if((q.h-q.l)*(small?1:8)>=(v.h-v.l)*(small?3:1)){
   I r=q.mid();cover_high(span(q.low(),r),v,small,d+1,c);cover_high(span(r,q.high()),v,small,d+1,c);
 }else{
   I r=v.mid();cover_high(q,span(v.low(),r),small,d+1,c);cover_high(q,span(r,v.high()),small,d+1,c);
 }
}

static void report(const char* label,Count c){
 cout<<label<<" boxes="<<c.boxes<<" leaves="<<c.leaves<<" pruned="<<c.pruned
     <<" splits="<<(c.boxes-c.leaves-c.pruned-c.bad)
     <<" depth="<<c.depth<<" unresolved="<<c.bad<<endl;
}
int main(){
 vector<Box> work;
 for(int l=-16;l<12;l++)for(int q=0;q<15;q++)for(int p=0;p<16;p++){
   auto it=[](int k){return ::span(frac(k,16),frac(k+1,16));};
   work.push_back({it(p),it(l),it(q)});
 }
 vector<Count> small(work.size()),large(22);
 #ifdef _OPENMP
 #pragma omp parallel for schedule(dynamic,1)
 #endif
 for(size_t i=0;i<work.size();i++)cover_low(work[i],13,small[i]);
 #ifdef _OPENMP
 #pragma omp parallel for schedule(dynamic,1)
 #endif
 for(int i=0;i<22;i++){
   maxreg=0;maxtail=0;
   if(i<8)cover_high(span(0,frac(1,2)),::span(frac(i,32),frac(i+1,32)),true,4,large[i]);
   else cover_high(span(frac(1,2),1),::span(frac(i-8,8),frac(i-7,8)),false,4,large[i]);
   large[i].regular=maxreg;large[i].tail=maxtail;
 }
 Count lo,hi;
 for(auto &b:small)lo.merge(b);
 for(auto &b:large)hi.merge(b);
 cout<<"unit=1/"<<UNIT<<" mesh="<<mesh<<" quadrature="<<quadrature<<endl;
 report("low",lo); report("high",hi);
 cout<<"high regular numerator <= "<<hi.regular.h<<" tail numerator <= "<<hi.tail.h
     <<" denominator "<<UNIT<<endl;
 if(failures||lo.bad||hi.bad||lo.leaves==0||hi.leaves==0||hi.regular.h>UNIT||hi.tail.h>UNIT)return 1;
 // Count all visited nodes in a forest of full binary trees.
 if(lo.boxes+int64_t(work.size())!=2*(lo.leaves+lo.pruned) ||
    hi.boxes+int64_t(large.size())!=2*(hi.leaves+hi.pruned))return 2;
 cout<<"PASS both PG branches"<<endl;
}
