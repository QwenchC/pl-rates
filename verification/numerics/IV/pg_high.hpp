#pragma once
#include "pg_intervals.hpp"

// High-curvature endpoint certificate (ell in [3/4,1)).
struct High {
 I q,D,xi;
};
static I unitRatio(I a,I b){
 if(b.l<=0)return I(0,UNIT);
 return cap(pos(a/b));
}
static I stopLower(I a,I b,I c){ // any h>0 implies a*h^2+b*h-c >= 0, c>=0
 if(c.l<=0) return I(0);
 I l=0,r=8;
 for(int i=0;i<24;i++){
   I v=span(l,r).mid();
   if((a*v+b)*v<c)l=v;else r=v;
 }
 return l;
}
static I stopUpper(I a,I b,I c){
 I l=0,r=256;
 if(! (c<(a*r+b)*r))return I(-1);
 for(int i=0;i<26;i++){
   I v=span(l,r).mid();
   if(c<(a*v+b)*v)r=v;else l=v;
 }
 return r;
}
// Integral of sqrt((1-q t^2)/(1-ell q t^2)) averaged on [-1,y],
// with u=(t+1)/(1+y) and x=(1+y)/(1+qy). Trapezoid and midpoint bounds.
static I local(I q,I xi,I x,I y,I b,I rz,int n){
 auto f=[&](int i){
  I u=frac(i,2*n),t=(1+y)*u-1;
  I fac=unitRatio(b*sq(t),b+q*u*x*(1-t));
  return 1/rt(1+xi*fac);
 };
 I L=rz+f(2*n),H=0;
 for(int i=1;i<2*n;i++){
   if(i&1)H=H+f(i);
   else L=L+2*f(i);
 }
 return I(mx(rz,L/(2*n)).l,min(UNIT,(H/n).h));
}
// On [0,1] the square-root ratio is concave and its reciprocal convex.
// This returns a lower (resp. upper) bound only. At t=1 use xi directly.
static I globalAve(I q,I xi,int n,bool inv){
 I u=1+(inv?rt(1+xi):1/rt(1+xi));
 for(int i=1;i<n;i++){
  I t=frac(i,n);
  I f=rt(1+xi*sq(t)*(1-q)/(1-q*sq(t)));
  u=u+2*(inv?f:1/f);
 }
 return u/(2*n);
}
static thread_local I maxreg=0,maxtail=0;
static bool cx(High box,int N,int M=2){
 auto [q,D,xi]=box;
 I l=1-D,eps=1-q,rz=1/rt(1+xi);
 // Transfer matrices at p=ell and p=1 bracket the actual transfer.
 // bG,bA are lower bounds after multiplication by 1-q.
 I U=globalAve(q,xi,32,true);
 I R=globalAve(q,xi,32,false);
 I bG=2*R*rz,bA=eps+l*q*bG;
 if(1+q<xi*bG)return true;
 I tu=16/(9+7*q);
 I a=2*(D+xi)*U*rz;
 I h=stopLower(a,2*D+2*q*a-1-l,1+q-2*q*D-sq(q)*a);
 I up=stopUpper(D*l*(eps+bA),2*D*bA-(1+l)*eps,(1+q)*eps-D*q*bG);
 // h -> infinity always gives an upper bound. Improve it if we can
 // enclose the positive stopping root from above.
 I L=eps*tu/(sq(rz)*l*(eps+bA)+tu*bA);
 if(0<=up){
   I den=sq(rz)*(bA+l*(eps+bA)*up)+tu*(bA*up+q*bG);
   L=mn(L,eps*tu*up/den);
 }
 I w=2*D*(eps+q*U*rz);
 I m=cap(q*(w+rt(4+sq(w)))/2);
 I xend=2/(1+q);

 // Integrate on x=(1+y)/(1+qy). Last slab is clipped at 2/(1+q).
 I main=L,tail=0;
 for(int i=0;i<2*N;i++){
   I x0=frac(i,N);
   if(xend<=x0)break;
   I x1=mn(xend,frac(i+1,N));
   I x(x0.l,x1.h),dx=pos(x1-x0);
   I b=pos(1-q*x);
   I y=x.h<=UNIT ? -unitRatio(1-x,b):unitRatio(x-1,b);
   I lam=pos(1-q*x*y);
   I j=pos((x-1)*y);
   I nu=lam+xi*j;
   I gam=1-q*x*y/9;
   I C=gam*l*y+frac(8,9)*x*(1+xi*unitRatio(j,lam));
   I av=local(q,xi,x,y,b,rz,M);
   I F=rt(lam*nu);
   // Lower denominator from the p=ell solution. The coefficient of h
   // is nonnegative by comparison in the initial state.
   I Z0=rz*(gam*F+C*q*x*av);
   I Z=Z0+h*pos(l*Z0+C*b);
   I s=0;
   if(F.h>0)s=(D*q*x*av/(2*F.high())).low();
   s=mn(s,frac(15,16));
   if(Z0.l<=0||Z.l<=0)return false;
   main=main+dx*(1-s)/((1-y*s)*Z);
   tail=tail+dx*m*(1-s)/((1-m*y*s)*Z0);

   if(UNIT<main.h||UNIT<tail.h)return false;
 }
 maxreg=mx(main,maxreg);maxtail=mx(tail,maxtail);
 return true;
}
