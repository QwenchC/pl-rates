"""Directed bounds for the actual decimal methods in R059 (no solver used).

Upper: an exactly integrated positive measure, with all imperfect matching
coefficients paid by a priori gradient bounds. Lower: a separate, slightly
expanded Gram matrix and shorter arcs for every row. Integer arithmetic.
"""
from fractions import Fraction
import json
from pathlib import Path
import sys
from verify_numbers import box, frac, require, S

ZERO,ONE=box(0),box(1)


def number(s):
    x=Fraction(s)
    return frac(x.numerator,x.denominator)


def mag(x):
    return max(abs(x.lo),abs(x.hi))


def dot(x,y):
    return sum((a*b for a,b in zip(x,y)), ZERO)


def square(n):
    return [[ZERO]*n for i in range(n)]


def principal(M,sizes):
    # One sweep of Schur complements in order of increasing event lengths.
    n=len(M)
    rows=sorted(range(n),key=lambda i:sizes[i])
    inv=square(n)
    found={}
    subset=[]
    for r,j in enumerate(rows):
        v={i:sum((inv[i][l]*M[l][j] for l in subset),ZERO) for i in subset}
        schur=M[j][j]-sum((v[i]*M[i][j] for i in subset),ZERO)
        require(schur>0,'not positive definite')
        f=1/schur
        inv[j][j]=f
        for i in subset:
            inv[i][j]=inv[j][i]=-v[i]*f
            for l in subset:
                inv[i][l]=inv[i][l]+v[i]*v[l]*f
        subset.append(j)
        if r+1==n or sizes[j]!=sizes[rows[r+1]]:
            q=[sum((inv[i][l] for l in subset),ZERO) if i in subset else ZERO
               for i in range(n)]
            require(all(q[i]>0 for i in subset),'a measure would decrease')
            for i in rows[r+1:]:
                require(dot(M[i],q)<1,'wrong free-wall derivative')
            found[sizes[j]]=q
    return found


def walk(M,sizes,delta,dual,extended=False):
    n=len(M)
    qs=principal(M,sizes)
    turns=sorted(qs,reverse=True)
    require(turns[-1]==0<turns[0])
    w=qs[turns[0]]
    sigma=1/sum(w).sqrt()
    t0=sigma
    top=sigma+delta*number(turns[0])
    v=[t0*x for x in w]
    L=1/t0
    disp=[ZERO]*n
    D=ZERO
    Q=square(n)
    for y in turns[1:]:
        t1=top-delta*number(y)
        require(t1>t0,'unresolved switch')
        q=qs[y]
        m=sum(q)
        require(m>0 and m*t1*t1<1)
        w0,w1=(1-m*t0*t0).sqrt(),(1-m*t1*t1).sqrt()
        # v = U(q t+A sqrt(1-mt^2)), omega = K/sqrt(1-mt^2).
        A=[(x-t0*a)/w0 for x,a in zip(v,q)]
        K=L*w0
        # Difference arctangent via rationalized sine subtraction.
        phase=(m.sqrt()*(t1-t0)*(t1+t0)/((t1*w0+t0*w1)*(w0*w1+m*t0*t1))).atan()
        p=phase/m.sqrt()
        J0=(p+t1*w1-t0*w0)/2
        J1=(t1*t1-t0*t0)/2
        J2=(p-J0)/m
        for i in range(n):
            disp[i]=disp[i]+J1*q[i]+J0*A[i]
        if dual:
            D=D+K*((w0-w1)+sum(A)*(t1-t0))
            for i in range(n):
                for j in range(i+1):
                    Q[i][j]=Q[i][j]+K*(J2*q[i]*q[j]+J1*(q[i]*A[j]+q[j]*A[i])+J0*A[i]*A[j])
        t0,L=t1,K/w1
        v=[t1*a+w1*x for a,x in zip(q,A)]
    if dual:
        require(D>0 and L>0)
        theta=[L*x*delta*delta/D for x in v]
        require(all(x>0 for x in theta))
        for i in range(n):
            for j in range(i+1):
                Q[i][j]=Q[i][j]/(2*D)
        if extended:
            return top,Q,theta,D/delta,1/sigma
        return top,Q,theta,len(turns)-1
    C=[((top*top-sigma*sigma)/2-dot(row,disp))/(delta*delta) for row in M]
    return top,C,len(turns)-1


def upper(M,d,Y,delta,sizes,mult,components=False):
    n=len(M)
    k=(n-1)//2
    dd=delta*delta
    top,Q,theta,turns=walk(M,sizes,delta,True)
    # Affine lower bound on (1-f_N)/dd. Variables are actual Gram entries
    # and consecutive nonnegative support gaps divided by dd.
    scale=mult/box(2).sqrt()
    require(scale>0)
    R=square(n)
    for i in range(n):
        for j in range(i+1):
            R[i][j]=-scale*Q[i][j]*(1 if i==j else 2)
    # -theta_j H_{kj}: position part.
    for j in range(n):
        for i in range(n):
            r,s=max(i,j),min(i,j)
            R[r][s]=R[r][s]-scale*theta[j]*(Y[k][i]-Y[j][i])
    # Energy coefficients first, then distribute by the recurrence for E_i.
    a=[-scale*t for t in theta]
    a[k]=a[k]+scale*(sum(theta)-dd/top)
    # a weights (1-E_i)/dd. J and l add the weight of (1-E_N)/dd.
    a[-1]=a[-1]+1
    R[-1][-1]=R[-1][-1]-frac(1,2)
    tail=ZERO
    zeta=[ZERO]*n
    for i in reversed(range(n)):
        tail=tail+a[i]
        if i:
            zeta[i]=tail
            require(tail>0,'negative consecutive gap price')
            R[i][i]=R[i][i]+tail
            for j in range(i):
                R[i][j]=R[i][j]+tail*d[i][j]
        else:
            R[0][0]=R[0][0]+tail/2
    if components:
        return 1-dd*scale/top,R,zeta
    # f_0=1, sqrt(f_i) <= sqrt(f_{i-1})+sum_j |d_ij|sqrt(f_j).
    K=[ONE]
    for i in range(1,n):
        K.append(K[-1]+sum(frac(mag(d[i][j]),S)*K[j] for j in range(i)))
    fee=sum(2*frac(mag(R[i][j]),S)*K[i]*K[j] for i in range(n) for j in range(i+1))
    require(fee<frac(1,10**30),'residual not small enough')
    return 1-dd*scale/top+fee,turns


def lower(M,d,Y,delta,b):
    n=len(M)
    # Increase all the squared gradient lengths slightly, keep the actual d.
    expand=1+frac(1,10**44)
    M=[[x*expand for x in row] for row in M]
    require(all(mag(x)==0 for x in M[-1][:-1]),'last vector must be orthogonal')
    A=[M[0][0]/2]
    for i in range(1,n):
        A.append(A[-1]+dot(d[i],M[i])+M[i][i])
    dd=delta*delta
    E=[1-dd*ai for ai in A]
    require(all(x>0 for x in E) and M[-1][-1]>2*E[-1])
    turns=0
    for k in range(n-1):
        sizes=[Fraction(x)*(1-Fraction(1,10**45)) for x in b[k]]
        require(all(x==0 if i in (k,k+1) else x>0 for i,x in enumerate(sizes)))
        top,C,m=walk(M,sizes,delta,False)
        turns+=m
        require((2*E[k]).sqrt()<top,('upper end of path',k))
        for j in range(n):
            # These two zero gaps hold identically by the support recurrence.
            if j in (k,k+1):
                continue
            H=A[j]-A[k]+dot(M[j],[a-b for a,b in zip(Y[k],Y[j])])
            require(H>0 and H>C[j],('insufficient capacity',k,j))
    return E[-1]+dd*M[-1][-1]/2,turns


def certify(case, digits=40):
    N=case['N']
    n=N+1
    p=number(case['p'])
    require(N>=2 and p>0 and p<1)
    delta=(p/(1-p)).sqrt()
    M,d,Y=square(n),square(n),square(n)
    for i in range(n):
        Y[i][i]=ONE
        for j in range(i+1):
            M[i][j]=M[j][i]=number(case['M'][i][j])
        if i:
            for j in range(i):
                d[i][j]=number(case['d'][i-1][j])
                Y[i][j]=Y[i-1][j]+d[i][j]
    sizes=[Fraction(x) for x in case['b'][N//2]]
    u,um=upper(M,d,Y,delta,sizes,number(case['scale']))
    l,lm=lower(M,d,Y,delta,case['b'])
    require(u.hi>=l.lo>0)
    k=10**digits
    low=l.lo*k//S
    high=-((-u.hi*k)//S)
    require(0<=high-low<=2,('requested precision',N,case['p'],high-low))
    return dict(N=N,p=case['p'],lower_arcs=lm,upper_arcs=um,
                fixed_table=[f'{x//k}.{x%k:0{digits}d}' for x in (low,high)])


if __name__=='__main__':
    filename=Path(sys.argv[1]) if len(sys.argv)>1 else (
        Path(__file__).resolve().parents[1]/'runs/R059/inputs.json')
    out=[certify(c) for c in json.loads(filename.read_text(encoding='utf8'))]
    print(json.dumps(out,indent=2))
