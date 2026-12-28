// Fixed-point intervals. Bounds are multiples of 2^-40. No signed shifts
// on negative inputs except a signed right shift in C++20 (floor division).
#pragma once
#include <cassert>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <iomanip>
#include <vector>
using namespace std;
using Z = int64_t;
using W = __int128_t;
static constexpr Z UNIT = Z(1)<<40, LIMIT = Z(1)<<61;
struct SplitBox {int code;};
static inline Z lim(W a){if(a < -LIMIT || a>LIMIT) throw SplitBox{99}; return (Z)a;}
static inline Z down(W a){return lim(a>>40);}
static inline Z up(W a){return -down(-a);}
static inline Z rat(Z a,Z b){
  if(b<=0)throw SplitBox{98};
  return lim((W(a)*UNIT-(a<0 ? b-1 : 0))/b);
}
static inline Z root(Z x){
  if(x<0)throw SplitBox{97};
  W a=W(x)*UNIT;
  // Floating point only seeds the integer search. Both inequalities are checked.
  Z t=Z(sqrt(double(a)));
  while(W(t)*t>a) --t;
  while(W(t+1)*(t+1)<=a) ++t;
  return t;
}
struct I {
  Z l,h;
  I():l(0),h(0){}
  I(int n):l(lim(W(n)*UNIT)),h(l){}
  I(Z a,Z b):l(lim(a)),h(lim(b)){if(a>b)throw SplitBox{96};}
  double lo()const{return double(l)/UNIT;}
  double hi()const{return double(h)/UNIT;}
  I low()const{return I(l,l);}
  I high()const{return I(h,h);}
  I mid()const{return I((l+h)/2,(l+h)/2);}
  Z mag()const{return max(-l,h);}
  friend bool operator<=(I a,I b){return a.h<=b.l;}
  friend bool operator<(I a,I b){return a.h<b.l;}
};
static inline I dot(Z a){return I(a,a);}
static inline I frac(int a,int b){return I(rat(a,b),-rat(-a,b));}
static inline I span(I x,I y){return I(min(x.l,y.l),max(x.h,y.h));}
static inline I meet(I x,I y){return I(max(x.l,y.l),min(x.h,y.h));}
static inline I pos(I x){return I(max(Z(0),x.l),max(Z(0),x.h));}
static inline I cap(I x){return I(min(Z(UNIT),x.l),min(Z(UNIT),x.h));}
static inline I mn(I x,I y){return I(min(x.l,y.l),min(x.h,y.h));}
static inline I mx(I x,I y){return I(max(x.l,y.l),max(x.h,y.h));}
static inline I operator-(I a){return I(-a.h,-a.l);}
static inline I operator+(I a,I b){return I(lim(a.l+b.l),lim(a.h+b.h));}
static inline I operator-(I a,I b){return I(lim(a.l-b.h),lim(a.h-b.l));}
static inline I operator*(I a,I b){
 if(a.l>=0 && b.l>=0)return I(down(W(a.l)*b.l),up(W(a.h)*b.h));
 W p=W(a.l)*b.l,q=W(a.l)*b.h,r=W(a.h)*b.l,s=W(a.h)*b.h;
 return I(down(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));
}
static inline I operator/(I a,I b){
 if(b.l<=0)throw SplitBox{98};
 return I(rat(a.l,a.l<0?b.l:b.h),-rat(-a.h,a.h<0?b.h:b.l));
}
static inline I sq(I x){Z v=max(Z(0),max(-x.h,x.l)),r=x.mag();return I(down(W(v)*v),up(W(r)*r));}
static inline I rt(I x){return I(root(x.l),root(x.h)+1);}
static inline ostream & operator<<(ostream&o,I v){return o<<"["<<v.lo()<<","<<v.hi()<<"]";}
static inline I hull0(I v){return span(0,v);}
