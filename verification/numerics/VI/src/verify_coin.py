"""A strict two-branch upper bound for selected exact decimal tables.

Only integer-directed arithmetic. See notes/coin-price.md. The deterministic
lower used here refers to the stored fixed table, not to all deterministic
policies for the numerical parameter. The general comparison as p tends
to zero is proved separately in notes/small-random.md.
"""
from fractions import Fraction
import json
from pathlib import Path
from verify_numbers import I, box, frac, S, require
from verify_small import walk, upper, lower, square, dot, number, mag, ZERO, ONE


def norm(x):
    return frac(mag(x),S)


def high(x):
    return I(x.hi,x.hi)


def low(x):
    return I(x.lo,x.lo)


def floor_number(a, digits=40):
    q=a.lo*10**digits//S
    return frac(q,10**digits)


def decimal(q,digits):
    return ('-' if q<0 else '')+f'{abs(q)//10**digits}.{abs(q)%10**digits:0{digits}d}'


def near(x,digits):
    return decimal((x.lo+x.hi)*10**digits//(2*S),digits)


def round_up(x,digits):
    return decimal(-((-x.hi*10**digits)//S),digits)


def round_down(x,digits):
    return decimal(x.lo*10**digits//S,digits)


def offset(d,k,top,dd,theta,scale):
    n=len(d)
    H=square(n)
    weights=[scale*x for x in theta]
    p=[ZERO]*n
    C=square(n)
    for j in range(k):
        C[k][j]=d[k][j]
        C[k+1][j]=-d[k][j]
    for i in range(k+1,n):
        den=1-sum(weights[i+1:],ZERO)
        require(den>0)
        for j in range(i):
            a=C[i][j]/den
            H[i][j]=-a
            for l in range(i+1,n):
                C[l][j]=C[l][j]-a*weights[l]
    for i in reversed(range(1,k+1)):
        den=1-dd*scale/top+sum(weights[:i])
        require(den>0)
        if i==k:
            rho=den
        for j in range(i):
            a=C[i][j]/den
            H[i][j]=-a
            for l in range(i):
                r,s=max(l,j),min(l,j)
                C[r][s]=C[r][s]+a*weights[l]
    for i in range(k):
        p[i]=C[i][i]
        require(p[i]>0,'a nonpositive coefficient in the diagonal charge')
    return H,rho,p[:k]


def proof(case):
    N=case['N']
    k,n=N//2,N+1
    p=number(case['p'])
    dd=p/(1-p)
    delta=dd.sqrt()
    M,d,Y=square(n),square(n),square(n)
    for i in range(n):
        Y[i][i]=ONE
        for j in range(i+1):
            M[i][j]=M[j][i]=number(case['M'][i][j])
        for j in range(i):
            d[i][j]=number(case['d'][i-1][j])
            Y[i][j]=Y[i-1][j]+d[i][j]
            require(d[i][j]>0)
    sizes=[Fraction(x) for x in case['b'][k]]
    require(sizes[k]==sizes[k+1]==0 and len([b for b in sizes if b==0])==2)
    L=number(min(b for b in sizes if b>0))
    require(mag(M[k+1][k])==0)
    q=1/M[k][k]
    r=1/M[k+1][k+1]
    mult=number(case['scale'])
    scale=mult/box(2).sqrt()
    top,Q,theta,D,omega0=walk(M,sizes,delta,True,True)
    base,res,zeta=upper(M,d,Y,delta,sizes,mult,components=True)
    zeta_min=low(min(zeta[1:],key=lambda x:x.lo))
    H,rho,a=offset(d,k,top,dd,theta,scale)
    rV=sum(d[k][j]*d[k][j]/a[j] for j in range(k))
    U=D/scale
    # Difference between branches, measured in units of 2*tau*||v||.
    Dmax=[ZERO]*k+[ONE]
    J=square(n)
    for i in range(n):
        for j in range(i):
            J[i][j]=norm(d[i][j])+frac(1,100)
        if i>k:
            Dmax.append(Dmax[-1]+dot(J[i],Dmax))
    F=dot(Dmax,theta)*D/(delta*omega0)
    K=72/(delta*L*L*L)
    aq=2*K*U/(delta*omega0*q)
    bq=K*L*(delta+4*L*F+4*L*L*delta*q)
    A=(2+q/r)/zeta_min+aq/r
    B=1+bq/r+2*Dmax[k+1]
    common=floor_number(1/(2*A))
    tau=floor_number(common/(2*rV*(rho+common*B/2)))
    require(common>0 and tau>0 and common*A<1 and tau*(1+common/rho)<1)
    gain=(common*tau-(rho+common*B/2)*tau*tau*rV)*a[0]*2/(1+dd)
    require(gain>0)
    digits=54
    methods=[]
    err=square(n)
    for sign in (-1,1):
        rowset=[]
        for i in range(1,n):
            row=[]
            for j in range(i):
                x=d[i][j]+tau*(common*H[i][j]+(sign*d[i][j] if i==k else ZERO))
                s=near(x,digits)
                require(norm(x)<J[i][j] and norm(number(s))<J[i][j])
                err[i][j]=high(max((err[i][j],norm(x-number(s))),key=lambda y:y.hi))
                row.append(s)
            rowset.append(row)
        methods.append(rowset)
    # Rounding the actual branch tables, and paying for the residual of
    # the approximate stationary equation before the algorithm is changed.
    Bnd=[ONE]
    Dev=[ZERO]
    for i in range(1,n):
        Dev.append(Dev[-1]+dot(J[i],Dev)+dot(err[i],Bnd))
        Bnd.append(Bnd[-1]+dot(J[i],Bnd))
    fee=sum(2*norm(res[i][j])*Bnd[i]*Bnd[j] for i in range(n) for j in range(i+1))
    rounding=2*Bnd[-1]*Dev[-1]
    u=base+fee-dd*gain+rounding
    lower_bound,_=lower(M,d,Y,delta,case['b'])
    require(u<lower_bound,('insufficient gain',N,case['p'],(lower_bound-u).lo/S))
    return dict(N=N,p=case['p'],fair_tables=methods,guarantee=round_up(u,42),
                fixed_lower=round_down(lower_bound,42),
                gap=round_down(lower_bound-u,42),
                parameters=[near(v,38) for v in (common,tau)],
                constants_upper=[round_up(v,8) for v in (K,A,B,F,rV)],
                fee_upper=round_up(fee+rounding,55))


if __name__=='__main__':
    cases=json.loads((Path(__file__).resolve().parents[1]/'runs/R059/inputs.json').read_text(encoding='utf8'))
    print(json.dumps([proof(c) for c in cases],indent=2))
