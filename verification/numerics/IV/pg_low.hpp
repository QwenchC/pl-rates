#pragma once
#include "pg_intervals.hpp"

// Low-curvature certificate (ell in [-1,3/4]).
struct Box{I p,l,q;};
struct Transfer{I a,g,b,h;};
struct Mesh{
 I x,dx,w,n,k,d,s,v;
};
// Fundamental matrix for sqrt(w) S and sqrt(n) V. Actual off-diagonals
// are q*g and p*b. Positive time increments only.
static Transfer advance(Box a,I x,I dx,Transfer M){
 auto [p,l,q]=a;
 I u=x.mid(),b=l*q;
 I w=1-q*sq(x),n=1-b*sq(x);
 I wm=1-q*sq(u),nm=1-b*sq(u);
 I ra=rt(w/n),rm=rt(wm/nm);
 I A=ra/n, B=(1/ra)/w;
 I A0=rm/nm, B0=(1/rm)/wm;
 I v=q/w,h=b/n;
 I d=sq(dx)/24;
 I P=v*(1+q*sq(x))/w, Q=h*(1+b*sq(x))/n;
 // Midpoint rule with a second-derivative remainder for single integrals.
 I av=meet(A,A0+d*A*(sq(x*(3*h-v))+3*Q-P));
 I bv=meet(B,B0+d*B*(sq(x*(3*v-h))+3*P-Q));
 I r=p*q*sq(dx)*A*B;
 if(r.h>=UNIT)throw SplitBox{95};
 // Time-ordered series. Length two and three simplex terms plus geometric bounds.
 I f=1+r/2+hull0(sq(r)/(24-r));
 I e=r/6+hull0(sq(r)/(120-3*r));
 I g=dx*(av+A*e),t=dx*(bv+B*e);
 return {f*M.a+p*q*g*M.b,f*M.g+g*M.h,t*M.a+f*M.b,p*q*t*M.g+f*M.h};
}

static I root_pos(I a,I b,I c){ // a h^2 + b h = c, a,c>=0
 auto z=rt(sq(b)+4*a*c);
 if(b.l>=0)return 2*c/(b+z);
 if(b.h<=0)return (z-b)/(2*a);

 return I((2*c/(b.high()+rt(sq(b.high())+4*a*c))).l, ((z-b)/(2*a)).h);
}
struct Cone{
 bool tail;
 I alpha,d,m,o,rho,ve,c,k0;
};
static Cone cone(Box a,I A,I G,I B,I del,bool tail){
 auto [p,l,q]=a;
 I D=1-l;
 I alpha,d,m,o,rho,ve,c,k0;
 I r=(1-q)/(1-l*q);
 I te=2/(1+q);
 if(!tail){
  m=1;o=q;
  I h=root_pos(D*p*B,2*D*A-1-l,del);
  d=D/((1+l)*h+1+q);
  alpha=h*d;
  k0=A+p*B*h;
  rho=meet(1-alpha*k0,d*(A*h+q*G));
  ve=k0*d;
  c=1-(1-rho)*alpha*te/(ve*r+(rho+alpha)*te);
  if(c.l<=0||rho.l<=0||d.l<=0)throw SplitBox{90};
 }else{
  I w=D*G*(1-q);
  o=2/(w+rt(sq(w)+4));m=cap(q/o);
  d=D/(1+o);
  alpha=0;
  rho=cap(meet(o*d*G,(1-o)/(1-q)));
  ve=A*d;
  c=1;
  k0=0;
 }
 return {tail,alpha,d,m,o,rho,ve,c,k0};
}
static Mesh slab(Box a,Cone b,I x, Transfer T,Transfer R){
 auto [p,l,q]=a;
 I w=1-q*sq(x),n=1-l*q*sq(x),w0=1-q,n0=1-l*q;
 I y=rt(w0/w),t=rt(n0/n),r=rt(n0/w0);
 I s=mn(y*(span(T.a,R.a)*b.alpha+b.o*span(T.g,R.g)*r*b.d),b.rho*y);
 I v=t*(span(T.h,R.h)*b.d+b.m*p*span(T.b,R.b)*b.alpha/r);
 return {x,dot(x.h-x.l),w,n,w/n,(1-l)/n,s,v};
}
static thread_local double err_x=0;
// Near a degenerate right endpoint use the two constant barriers 1 and bound.
// R bounds (1-t)/(c-s) from above. Both residuals below are cleared of
// small denominators without dividing by an interval containing zero.
static bool skipEnd(Box a,Cone b,Mesh e,I bound){
 auto [p,l,q]=a;auto [x,dx,w,n,k,d,s,v]=e;
 if(x.l<=0||q.l==0||bound.l<UNIT)return false;
 I o=b.o,m=b.m;
 I cr=pos(b.c-s),tr=pos(1-m*x*s);
 I R=1+w/(q*x)+(b.tail?(1-q)/o:(1-b.rho)/b.rho);
 I L=k*v+m*s, H=k*v+m*s*bound;
 I cL=o*(1-x)*R, jL=1-q*x;
 I cH=o*(bound-x), jH=pos(1-q*x*bound);
 bool t1=L*(cL-jL)+tr*(q-p*k-3*q*x*d)<=0;
 bool t2=0<=H*(cH-jH)+cr*(q*sq(bound)-p*k-3*q*x*d*bound);
 bool t3=(1-l)*k*tr<=L*jL;
 return t1&&t2&&t3;
}
static void verify(Box a,Cone b,Mesh e,I &T){
 auto [p,l,q]=a;auto [x,dx,w,n,k,d,s,v]=e;
 err_x=x.hi();
 I o=b.o,m=b.m;
 I top=mn(12,1/mx(q,frac(1,16))).low();
 if(1<=T&&T<=top&&skipEnd(a,b,e,top)){
   T=span(1,top);

   return;
 }
 if(b.c.l<=s.h)throw SplitBox{10};
 I u=m*s,iv=o/(b.c-s),j=1/(1-u*x);
 I r=k*v,sl=pos(iv+q*x*j);
 // Extend a barrier from the right. y is its value at the right knot,
 // H a proposed enclosure and df an interval for the exact secant slope.
 // The last test enforces containment in H. For an affine lower barrier,
 // slope * (w + distance * secant) >= F(y) is sufficient, with
 // distance ranging from 0 to dx. Reverse the inequality for the upper one.
 auto step=[&](I y,bool upper){
  I B=iv*(y-x)-j*(1-q*x*y);
  I F=(r+u*y)*B+q*sq(y)-p*k-3*q*x*d*y;
  I G=upper ? F.low() : F.high();
  I t=dot(min(LIMIT/4,y.mag()+UNIT));
  I h=mx(8*dx*t,dot(1024));
  I H=span(y, (0<G)?pos(y-h):y+h);
  I df=u*B+(r+u*H)*sl+q*(y+H)-3*q*x*d;
  I dd=upper?-1:1;
  I den=w+((0<dd*G)?(-pos(-df)):pos(df))*dx;
  if(den.l<=0)throw SplitBox{11};
  I tt=y-dx*(G/den);
  I z=upper?tt.high():tt.low();
  if(z.l < H.l || z.h>H.h)throw SplitBox{12};
  return z;
 };
 I Z(step(T.low(),false).l,step(T.high(),true).h);
 I tau=span(T,Z);
 // Both factors in the PSD test are nondecreasing in tau on this range.
 I low=tau.low();

 if(low.l<0 || low.l<x.h)throw SplitBox{13};
 if((q*x*tau).h>UNIT)throw SplitBox{14};
 if(!((1-l)*k<=(r+u*low)*(iv*(low-x)+j*(1-q*x*low))))throw SplitBox{15};
 T=Z;
}

static int check(Box a,int N){
 try{
  auto [p,l,q]=a;
  // x=1-(i/N)^2 or its reflection. All midpoints must be exact dyadics.
  if(N<2 || N>65536 || (N & (N-1))!=0)throw SplitBox{94};
  auto at=[&](int i){
   int j=min(i,2*N-i);
   I x(UNIT-(UNIT/N/N)*j*j,UNIT-(UNIT/N/N)*j*j);
   return (i<N?-x:x);
  };
  vector<Transfer> M(2*N+1);
  M[0]={1,0,0,1};
  for(int i=0;i<2*N;i++){
   I x=span(at(i),at(i+1));
   M[i+1]=advance(a,x,dot(x.h-x.l),M[i]);
  }
  I A=meet(M.back().a,M.back().h);
  I G=M.back().g*rt((1-l*q)/(1-q)), B=M.back().b*rt((1-q)/(1-l*q));
  A=meet(A,rt(1+p*q*B*G));
  I del=1+q-(1-l)*q*G;
  if(del.h<0)return 0;

  for(int k=0;k<2;k++){
   Cone b=cone(a,A,G,B,pos(del),k);
   I T=2/(1+q);

   for(int i=2*N-1;i>=0;i--){
    Mesh e=slab(a,b,span(at(i),at(i+1)),M[i],M[i+1]);
    verify(a,b,e,T);
   }

  }
  return 0;
 } catch(SplitBox v){return v.code;}
}
