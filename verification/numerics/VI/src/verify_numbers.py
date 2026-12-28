"""Integer-only brackets for numerical evaluations of the analytic theorem.
Usage: python -B src/verify_numbers.py [path/to/brackets.json]
No package is needed. Endpoints are integers in units of 2^(-288).
"""
from math import isqrt
import json, sys
from pathlib import Path

S=1<<288
D=20

def require(v,msg="verification failed"):
    if not v: raise ValueError(msg)

def box(x):
    if isinstance(x,I): return x
    require(type(x) is int)
    return I(x*S,x*S)

def frac(i,q):
    require(type(i) is int and type(q) is int and q>0)
    return I(i*S//q,-((-i*S)//q))

class I:
    __slots__=('lo','hi')
    def __init__(self,lo,hi):
        require(lo<=hi)
        self.lo,self.hi=lo,hi
    def __neg__(self): return I(-self.hi,-self.lo)
    def __add__(self,y):
        y=box(y)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __sub__(self,y): return self+(-box(y))
    def __rsub__(self,y): return box(y)+(-self)
    def __mul__(self,y):
        y=box(y)
        z=(self.lo*y.lo,self.lo*y.hi,self.hi*y.lo,self.hi*y.hi)
        return I(min(z)//S,-((-max(z))//S))
    __rmul__=__mul__
    def __truediv__(self,y):
        y=box(y)
        require(y.lo>0,"nonpositive denominator")
        return self*I(S*S//y.hi,-((-S*S)//y.lo))
    def __rtruediv__(self,y): return box(y)/self
    def __lt__(self,y): return self.hi<box(y).lo
    def __gt__(self,y): return box(y).hi<self.lo
    def sqrt(self):
        require(self.lo>=0,"sqrt")
        return I(isqrt(self.lo*S),isqrt(self.hi*S)+1)
    def fmt(self):
        scale=10**D
        l=self.lo*scale//S
        u=-((-self.hi*scale)//S)
        require(0<=l<=u and u-l<=2,"wide decimal enclosure")
        def out(n):
            return f"{n//scale}.{n%scale:0{D}d}"
        return [out(l),out(u)]
    def atan(self):
        # arctan x = 2 arctan(x/(1+sqrt(1+x^2))) for x>=0.
        require(self.lo>=0,"atan")
        x=self
        for _ in range(6):
            x=x/(1+(1+x*x).sqrt())
        require(32*x.hi<S,"reduction")
        # Consecutive partial sums bound the alternating series pointwise.
        term=x
        total=box(0)
        for j in range(30):
            total=total+term/(2*j+1)
            term=-term*x*x
        return 64*I(total.lo,(total+term/61).hi)

def hull(x,y):
    require(x<y,"bracket endpoint order")
    return I(x.lo,y.hi)

def F(b,z,v):
    K=b.sqrt()
    return K*(K*(v-z)/(b+v*z)).atan()-(2*v/(1+z*(2*v+z))).atan()

def value(b,z,v): return (b+z*z)/(b+v*v)
def hcrit(b,z,v):
    return (((2*v+z)*(2*v+z)+1)*value(b,z,v)/(1+z*z)).sqrt()-1

def check(data):
    require(data["z_digits"]==32 and data["v_digits"]==48)
    def Z(n): return frac(n,10**32)
    def V(n): return frac(n,10**48)
    result=[]
    for row in data["rows"]:
        num,den=row['p']
        p=frac(num,den)
        require(0<p and p<1)
        b=(1+p)/(2*p)
        def root(z,pair):
            vl,vu=map(V,pair)
            require(z<vl and F(b,z,vl)<0 and 0<F(b,z,vu),"v(z) bracket")
            return hull(vl,vu)
        v0=root(box(0),row['v0'])
        h0=hcrit(b,box(0),v0)
        h1=frac(1,2)+(frac(1,4)+2*(1-p)/(1+p)).sqrt()
        # z(2v+z)=1.  v(z) increases, (1-z^2)/(2z) decreases.
        zl,zu=map(Z,row["zopt"])
        def Vo(z): return (1-z*z)/(2*z)
        require(0<zl and zu<Vo(zu) and 0<F(b,zl,Vo(zl)) and F(b,zu,Vo(zu))<0,
                "optimal z bracket")
        z=hull(zl,zu); v=Vo(z)
        R=value(b,z,v)
        h=hcrit(b,z,v)
        require(1<h0 and h0<h and h<h1 and h1<2-p and 0<R and R<(1-p)*(1-p))
        record=dict(p=f'{num}/{den}',h0=h0.fmt(),h=h.fmt(),R=R.fmt(),h1=h1.fmt())
        if num==1 and den==2:
            x,y=row['four_thirds']
            z1,z2=Z(x['z']),Z(y['z'])
            v1,v2=root(z1,x['v']),root(z2,y['v'])
            require(hcrit(b,z1,v1)<frac(4,3) and frac(4,3)<hcrit(b,z2,v2),"4/3 brackets")
            Rtest=value(b,hull(z1,z2),hull(v1,v2))
            require(R<Rtest and frac(721,6165)<Rtest and Rtest<frac(2,9))
            record.update(R_at_4_over_3=Rtest.fmt())
        result.append(record)
    require([x['p'] for x in result]==["1/1000","1/100","1/10","1/4","1/3","1/2","2/3","3/4","9/10","99/100","999/1000"])
    return result

if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'runs/R004/brackets.json'
    print(json.dumps(check(json.loads(path.read_text(encoding="utf8"))),indent=2))
