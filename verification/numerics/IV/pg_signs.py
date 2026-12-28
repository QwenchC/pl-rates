"""Integer sign certificates for ell >= 3/4. Only the Python standard library.

Use polynomial variables (q,d,y). In the second q box substitute
ell = 1 - 7*d*(1-q)/(4*q) in the Laurent ring before clearing denominators.
For [a,b] substitute X=(a+b*t)/(1+t) and multiply by (1+t)^degree.
A coefficientwise nonnegative result suffices on the closed interval.
"""
from fractions import Fraction as F
from math import comb, isqrt
import json


def require(ok, error):
    if not ok:
        raise ValueError(error)


class Poly:
    def __init__(self, coeff):
        if isinstance(coeff, dict):
            self.c = {k: v for k, v in coeff.items() if v}
        else:
            self.c = {(0, 0, 0): coeff} if coeff else {}

    def __add__(self, obj):
        out = self.c.copy()
        for k, v in poly(obj).c.items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.c.items()})

    def __sub__(self, obj):
        return self + (-obj)

    def __rsub__(self, obj):
        return obj + (-self)

    def __mul__(self, obj):
        out = {}
        for (i, j, k), v in self.c.items():
            for (u, w, t), a in poly(obj).c.items():
                key = (i+u, j+w, k+t)
                out[key] = out.get(key, 0) + v*a
        return Poly(out)

    __rmul__ = __mul__


def poly(obj):
    return obj if isinstance(obj, Poly) else Poly(obj)


q = Poly({(1, 0, 0): 1})
d = Poly({(0, 1, 0): 1})
y = Poly({(0, 0, 1): 1})
qi = Poly({(-1, 0, 0): 1})


def transform(values, axis, degree, a, b):
    # Columns for t^i -> (a+b*t)^i*(1+t)^(degree-i).
    scale = a.denominator * b.denominator
    a, b = int(a*scale), int(b*scale)
    columns = []
    for i in range(degree+1):
        col = [0]*(degree+1)
        for k in range(i+1):
            v = scale**(degree-i)*comb(i, k)*a**(i-k)*b**k
            for j in range(degree-i+1):
                col[k+j] += v*comb(degree-i, j)
        columns.append(col)
    out = {}
    for key, v in values.items():
        for i, c in enumerate(columns[key[axis]]):
            z = key[:axis] + (i,) + key[axis+1:]
            out[z] = out.get(z, 0) + v*c
    return out


def verify(label, p, box):
    require(p.c, label)
    for k, v in p.c.items():
        require(min(k) >= 0 and v.denominator == 1, (label, k, v))
    values = {k: int(v) for k, v in p.c.items()}
    deg = tuple(map(max, zip(*values)))
    for axis, (a, b) in enumerate(box):
        values = transform(values, axis, deg[axis], a, b)
    require(min(values.values()) >= 0, (label, min(values.values())))
    return dict(name=label, degree=deg, positive=sum(v > 0 for v in values.values()),
                checked=len(values))


def matrix_polys(ell, m, radial):
    w = 1-q*y*y
    v = 1-ell*q*y*y
    k = 9+q*y*(8-y)
    dk = q*(8-2*y)
    g = q*(8-y)+9*m
    # Cleared Omega, J_1, H_1. Here z*B_1 = g*w/k.
    C = (8*w*(k-(1+y)*dk)*v + ell*w*k*k + 24*q*y*(1-ell)*(1+y)*k
         - 64*q*(1+y)*(1+y)*v)
    J = 8*(1+y)*g*w*v + (1-m*y)*C + (1-ell)*m*y*w*k*k
    H = J + ell*y*w*w*g*k
    num = k - 8*(1-m*y)
    require(not ((q+m)*k-g*w-q*(1+y)*num).c, 'endpoint loss identity')
    den = k
    if radial:
        num = (1-ell*q)*k + ell*q*(1+y)*num
        den = k*(1+ell*q*y)
    return [C, J, H, 3*H*den - 5*v*num*w*k*k]


def verify_boxes():
    data = []
    for high in (False, True):
        qr = (F(7, 8), 1) if high else (0, F(7, 8))
        dr = (0, 1) if high else (0, F(1, 4))
        ell = 1 - F(7, 4)*d*(1-q)*qi if high else 1-d
        scale = 16*q*q if high else 1
        K8 = 15*q-7 if high else 7*q
        for pos in (False, True):
            yr = (0, 1) if pos else (-1, 0)
            box = (qr, dr, yr)
            cell = ('B' if high else 'A') + ('+' if pos else '-')
            for radial, m in [(True, 1), (False, q)]:
                seq = matrix_polys(ell, m, radial)
                for i, name in enumerate(('Omega', 'J', 'H', 'endpoint')):
                    if not i and not radial:
                        continue
                    k = cell + ('/1/' if radial else '/q/') + name
                    data.append(verify(k, scale*seq[i], box))
            b5 = 3 if pos else 5
            D = ((9-q*(8-y))*(1+q)*(8-K8*y*y)*5
                 - (9-q*y*(8-y))*(5*(1+q)-b5*q*(1-y))*(8-K8))
            data.append(verify(cell+'/return', D, box))
    require(len(data) == 32, 'box count')
    return data


def xi_cutoff():
    # At xi=7/4, 2*xi*gamma*Gamma > 1+q on [7/8,1).
    # Lower bound using left endpoint in q, eight trapezoids in the integral.
    N = 8
    xi = F(7, 4)
    base = 2**32
    margins = []
    for j in range(N):
        a = F(7*N+j, 8*N)
        b = a + F(1, 8*N)
        vals = []
        for i in range(N+1):
            t = F(i, N)
            r = 1/(1+xi*(1-a)*t*t/(1-a*t*t))
            lo = isqrt((base**2*r.numerator)//r.denominator)
            require(F(lo, base)**2 <= r, (j, i))
            vals.append(F(lo, base))
        avg = (2*sum(vals)-vals[0]-vals[-1])/(2*N)
        diff = 2*xi*vals[-1]*avg - (1+b)
        require(diff > F(3, 100), ('xi cutoff', j))
        margins.append(str(diff))
    return margins


if __name__ == '__main__':
    print(json.dumps(dict(margins=xi_cutoff(), cells=verify_boxes(), result="PASS"),
                     indent=2))
