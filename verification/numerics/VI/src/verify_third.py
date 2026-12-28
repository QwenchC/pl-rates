"""Two-query randomized endpoint. R062. Directed integer arithmetic.

Brouwer boxes for the upper algorithm and explicit inequalities covering
the full continuum of replies in the lower bound. No optimizer is used.
"""
from fractions import Fraction
import argparse
import json

from verify_numbers import require, box, frac, I, S

a=1/box(2).sqrt()
W=1+2*a
L=4*W*W*(a/W).sqrt()
pi=frac(1,4)


def cube(x):
    require(x.lo>0)
    def floor(n):
        z=1<<((n.bit_length()+2)//3)
        while True:
            y=(2*z+n//(z*z))//3
            if y>=z:
                require(z**3<=n<(z+1)**3)
                return z
            z=y
    return I(floor(x.lo*S*S),floor(x.hi*S*S)+1)


def midpoint(x):
    n=(x.lo+x.hi)//2
    return I(n,n)


def upper(dd,eta,lam,prob=pi):
    t=2*W*eta/lam
    def iterate(u,v):
        sm=u+v+a
        k=2*W*(2-lam*eta*eta)*sm-2*W*W
        b=1+2*a*v
        theta=prob*b/(2*a)-t/2
        mu=2*v*theta+k*dd-t*(u+a)
        d=u*(2*theta+t)/mu
        h=(2*u*v+k*dd*d+t*(u*(1-d)-a*d))/(1-t*a)
        r=2*u*a-t*a*(h-d)
        signs=[u,v-theta,theta,mu,1-k*dd+t*u-mu,1-t*a,k*dd-t*(sm-theta)+mu,
               mu-theta*theta-prob*(1-prob)*b*b/2,k,1-lam*eta*eta]
        return ((a*a-k*dd/2-t*u*d).sqrt(),(1-k*dd+t*u).sqrt(),
                [1+h,1+d,1+h+r,b],signs,k)
    u,v=a,box(1)
    for _ in range(100):
        z,y,*_=iterate(u,v)
        u,v=midpoint(z),midpoint(y)
    tol=frac(1,10**70)
    u,v=u+I(-tol.hi,tol.hi),v+I(-tol.hi,tol.hi)
    z,y,terms,signs,k=iterate(u,v)
    require(u.lo<z.lo<=z.hi<u.hi and v.lo<y.lo<=y.hi<v.hi,
            'image not interior')
    require(all(x>0 for x in signs),'negative margin')
    # Charge rounding to 54 decimal places in actual, unscaled variables.
    def rounded(x):
        n=(x.lo+x.hi)*10**54//(2*S)
        q=frac(n,10**54)
        require(x>0 and x<4 and q>0 and q<4)
        require(-frac(1,10**54)<x-q<frac(1,10**54))
        return f'{n//10**54}.{n%10**54:054d}'
    # sqrt(f_1)<=5, sqrt(f_2)<=25. Change of output at most
    # (1+5+4)*sqrt(2)*10^-54. Change of f_2 at most 500*10^-54.
    rows=list(map(rounded,terms))
    return 1-dd*k+frac(500,10**54),rows,min(x.lo*10**9//S for x in signs)


def lower(dd,eta,d,index):
    # c = index*10^-20. The height assigned here is arbitrary and exact.
    c=frac(index,10**20)
    lmb=1/(1+2*c*eta*eta)
    B2=2*W*lmb
    A2=B2/a
    B=B2.sqrt()
    r=d*eta/B
    gap=r*r/2
    E=1-dd*(A2/2+B2+gap)
    require(E>0 and 0<r<B and B-r>0)
    # D is affine on [0,r] and constant on [r,B].
    left=(B-r)*r/A2-r*r/B2
    right=d*eta/A2
    require(0<left<right)
    bmin,bmax=(2*left).sqrt(),(2*right).sqrt()
    H2=2*(d*eta)*(d*eta)/A2+(r*r)*(r*r)/B2
    delta=dd.sqrt()
    ok=(delta*bmax<1 and
        2*E*(1-delta*bmax)>delta*bmax*d*eta/left and
        c*eta*eta+dd*(right+H2/(2*E*left))<delta*bmin)
    return ok,1-dd*(2*W*W*lmb+gap)


def digits(x,d,dir):
    y=x.lo*10**d//S if dir<0 else -((-x.hi*10**d)//S)
    require(y>=0)
    return f'{y//10**d}.{y%10**d:0{d}d}'


def single(s,lambda_value='3',probability='1/4'):
    p=Fraction(s)
    require(0<p<1)
    dd=frac(p.numerator,p.denominator-p.numerator)
    eta=cube(dd)
    lam=frac(*Fraction(lambda_value).as_integer_ratio())
    prob=frac(*Fraction(probability).as_integer_ratio())
    require(0<prob<1)
    high,table,margin=upper(dd,eta,lam,prob)
    d=cube(W*L)*cube(W*L)
    left,right=0,10**21
    while left+1<right:
        m=(left+right)//2
        if lower(dd,eta,d,m)[0]:
            left=m
        else:
            right=m
    ok,low=lower(dd,eta,d,left)
    require(ok and low<high<1)
    vp=frac(p.numerator,p.denominator)
    ref=1-2*W*W*vp
    scale=vp*cube(vp)*cube(vp)
    return dict(p=s,probability_second=probability,lambda_value=lambda_value,
                steps_and_output=table,lower_c_scaled_by_1e20=left,
                bound=[digits(low,45,-1),digits(high,45,1)],
                coefficient=[digits((low-ref)/scale,8,-1),
                             digits((high-ref)/scale,8,1)],sign_margin_nano=margin)


def suite():
    A=4*W*W*W*(2*a*a/pi-(a+a*a)/2)
    B=4*W*W*W*(2*a*W-(a+a*a)/2)
    vals=dict(lower=(3*L*cube(W*L)/4).fmt(),
              two_bits=(6*W*W+A/9).fmt(),
              limiting_upper=(3*W*W*cube(B/(W*W))).fmt())
    return dict(constants=vals,cases=[single('1/'+str(10**i))
        for i in (5,6,7,8,9,10,12,15,18,21,24)])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--p')
    parser.add_argument('--lam',default='3')
    parser.add_argument('--prob',default='1/4')
    opts=parser.parse_args()
    print(json.dumps(single(opts.p,opts.lam,opts.prob) if opts.p else suite(),indent=2))
