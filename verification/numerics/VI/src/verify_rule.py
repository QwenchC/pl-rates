"""R063/R064 directed bounds for both sides of the exact third term.

This is a pointwise certificate, not a test on a sample of line points.
Only the Python standard library is used. See notes/random-check.md.
"""
import argparse
from fractions import Fraction
import json
from verify_numbers import I, S, box, frac, require
from verify_third import a, W, L, cube, digits

ONE=box(1)
HALF=frac(1,2)
M=2*W
kappa=1/M
g=W/4
scale=cube(4*W/a)
dstar=W*W*scale
coefficient=3*a*W*W*scale*scale/2


def positive_part(x):
    return I(max(0,x.lo),max(0,x.hi))


def absolute(x):
    return positive_part(I(-max(abs(x.lo),abs(x.hi)),max(abs(x.lo),abs(x.hi))))


def sq(x):
    return x*x


def check_fourth(dd,eta,d,k):
    # c is rational. The two small displacements r,s lie in [0,d*eta].
    c=frac(k,10**30)
    rho=1/(1+2*c*eta*eta)
    m=M*rho
    aa=m/a
    R=d*eta
    alpha=a/4
    beta=frac(1,4)
    den=1-R*(1+alpha*R)/m
    require(0<den<1)
    # A common box for the two scaled components of every output support.
    ug=beta*(1+2*R*R/aa)/den
    Vb=box(2)
    uu=ug*ug/m+Vb*Vb/aa
    require(ug<W/4 and -Vb<beta-W/4-R*R*uu/2)
    # z C_j >= m.
    require((1+a)*beta/m>a*R*uu/2)
    # Nonnegative output slacks. The worst is bounded on the full line.
    f=1-ug*R*R*(1+alpha*R)/m-W*kappa*R
    mlow=m-ug*R*R
    nw=alpha/m
    ww=alpha*alpha/m+beta*beta/aa
    require(f>0 and mlow>R and mlow>2*m*alpha*R)
    ell=kappa*d*d/(2*(1+a))
    # Guaranteed allocation to A and C.
    H=rho*R-ell*eta*eta-(1-f)*R-2*m*R*R*(nw+R*ww)
    require(0<H<f*R)
    neg=H*(R/m+beta*R*R/aa)/den
    D=(a*H-neg)/m
    require(D>0)
    b=(2*D).sqrt()
    cap=(a*H*H+neg*neg)/m
    E=1-dd*(aa/2+m+ell*eta*eta)
    delta=dd.sqrt()
    require(E>0)
    ok=(delta*b<1 and 2*E*(1-delta*b)>delta*b*H/D and
        c*eta*eta+dd*(D+cap/(2*E*D))<delta*b)
    return ok,1-dd*(2*W*W*rho+ell*eta*eta)


def lower(dd,eta,d=dstar):
    l,r=0,4*10**30
    while l+1<r:
        mid=(l+r)//2
        if check_fourth(dd,eta,d,mid)[0]:
            l=mid
        else:
            r=mid
    ok,value=check_fourth(dd,eta,d,l)
    require(ok and l>0,'no positive speed margin')
    return value,l


def upper(dd,t,mids=None):
    if mids is None:
        mids=-((-S)//t.lo)
    require(mids>0)
    zs=W/2
    pi=1-a+a*t/2
    pi0=1-a-a*t/2
    prob0=1-pi
    prob1=pi0+a*a*t
    prob2=a*(1-a)*t
    alpha=a*(1-t*a*zs)
    end=a*(1-t*zs)
    shift=t*W/(2*a)
    u=( (sq(t*alpha)+4*(a*a-W*t*t/8)).sqrt()-t*alpha )/2
    v=(1+t*u-W*t*t/8).sqrt()
    h=(2*u*v+t*(u*(1-alpha)-a*alpha)-W*t*t/4)/(1-t*a)
    r=2*a*u-t*a*(h-alpha)
    b=1+2*a*v
    theta=HALF-t/4
    total=theta+a*t
    omega=u+v+a-total
    k=2*W*(2-a*t*t/2)*(u+v+a)-2*W*W
    mu=1+t*u
    sign=[k,1-t*a,1-a*t*t/2,u,v-total,theta,pi0,prob0,prob1,prob2,
          mu-t*omega-(1-a)]
    require(all(x>0 for x in sign),'infeasible weights')
    xi=shift*(1-pi)
    xi0=-shift*pi
    c0=1+h+r-xi0
    c=1+h+r-xi
    b0=b+xi0
    bf=b+xi
    amax=a*(1+t*zs)
    require(0<end<amax<1 and h>1 and 2<b0<bf<3 and
            1+h<c0 and 1+amax<c)
    # Bounds in units of the starting gradient norm.
    BC=h
    CC0=(b0-1)*h+c0-1-h
    CC1=bf-1+c-1-end
    CC=(1-pi)*CC0+pi*CC1
    NB=(1+h)/(2*a)
    length=a*W*t
    # E_q >= -(1 + alpha_q + 1/2)*A^2.
    D0=k*dd*(1+amax+HALF)
    D1=box(0)
    # D_q: all supports within the interval have a small gap.
    D0+=t*(omega+total)*length*length/4
    D1+=t*omega*length
    # Squares of the combinations of P_q.
    err=a*t*(1-a)*length
    D0+=err*err
    D1+=2*total*err
    # Between-branch variance and conditional variance.
    z=pi*(1-pi)
    avg=err/pi
    D0+=z*bf*avg*(t*W*NB+bf*avg/2)+bf*bf*prob2*length*length/2
    D1+=z*bf*bf*avg
    D0+=positive_part(z*W*W/2-g)*t*t*NB*NB
    # P and P-hat coefficients, after exact cancellation of the leading terms.
    def norm3(x,y,z):
        return absolute(x)+BC*absolute(y)+CC*absolute(z)
    bp=norm3(-2*theta*u+mu*end+z*bf*t*W/(2*a)-t*a*a*W,
             -2*theta*v+mu-z*bf*t*W/(2*a),
             bf*pi0-2*theta*a)
    bh=norm3(-t*(2*a+1)*u+t*W*a,
             -2*a*t*v+t*(u+a),
             a*t*bf-2*a*a*t-a*t)
    D1+=bp+bh
    D0+=bh*(1-a)*length
    D2=positive_part((1-a)/2-mu+total*total+z*bf*bf/2)
    # Uniform midpoint error for the only remaining integral.
    mesh=(1-a)*t*t*a*a*W*W/(4*mids)
    rate=(1-a)/2-D2
    require(rate>0)
    fee=D0+D1*length+D2*length*length+(D1+2*D2*length)*(D1+2*D2*length)/(4*rate)
    ideal=1-dd*(k-4*W*W*fee)
    finite=ideal+dd*4*W*W*mesh
    require(0<ideal and finite<1)
    return ideal,finite,dict(
        subdivisions=mids,
        probabilities=[v.fmt() for v in (prob0,prob1,prob2)],
        step_range=[v.fmt() for v in (1+h,1+end,1+amax)],
        output_coefficients=[v.fmt() for v in (c0,b0,c,bf)],
        fee_scaled=digits(fee/(t*t*t),8,1))


def certify(s,mids=None):
    rat=Fraction(s)
    require(0<rat<1)
    dd=frac(rat.numerator,rat.denominator-rat.numerator)
    eta=cube(dd)
    t=scale*eta
    lo,c=lower(dd,eta)
    hi,discrete,proof=upper(dd,t,mids)
    require(lo<hi)
    p=frac(rat.numerator,rat.denominator)
    ref=1-2*W*W*p
    unit=p*sq(cube(p))
    digits_out=min(71, max(24,2*len(str(rat.denominator))+6))
    return dict(p=s,rule=proof,c_scaled_by_1e30=c,
        bounds=[digits(lo,digits_out,-1),digits(hi,digits_out,1),
                digits(discrete,digits_out,1)],
        coefficients=[digits((lo-ref)/unit,10,-1),
                      digits((hi-ref)/unit,10,1),digits((discrete-ref)/unit,10,1)])


def suite():
    return dict(optimal_d=dstar.fmt(),constant=coefficient.fmt(),
                cases=[certify('1/'+str(10**i)) for i in (5,6,7,8,9,10,12,15,18,21,24,27,30)])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--p')
    p.add_argument('--mids',type=int)
    args=p.parse_args()
    print(json.dumps(certify(args.p,args.mids) if args.p else suite(),indent=2))
