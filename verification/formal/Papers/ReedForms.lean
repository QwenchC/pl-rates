import Papers.TileProps
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
def core (q l x m u : ℝ) :=
  u*(m+q*x)+q*(1-x)*(1-l)
def left (q l x a b m u : ℝ) :=
  let w := 1-q*x^2
  let L := q*(b+x*a)+m*(a+q*x*b)
  w*a*((1-l-u)*L-(1-l)*(m+q)*a)*(m+q)
def cross (q l x a b m u : ℝ) :=
  let w := 1-q*x^2
  let L := q*(b+x*a)+m*(a+q*x*b)
  (b*(1-l*q*x^2)-l*x*w*a)*L*(m+q)+w*a^2*((1-l)*(1-m*x)*(m+q)-m*w*(1-l-u))
def right (q l x a b m : ℝ) :=
  m*(1-l*q*x^2)*(x*a-b)*(1-q*x^2)*a
def polar (q l x a b m u j k r t : ℝ) :=
  let g := core q l x m u
  2*left q l x a b m u*k*t+cross q l x a b m u*g*(j*t+r*k)+2*right q l x a b m*g^2*j*r
def bl (q l x : ℝ) :=
  2*(1-q)*(1-l*q)+q*(1+l-2*l*q)*(1-x^2)
def LL (q l x a b m u : ℝ) :=
  polar q l x a b m u (2*(1-q)) (bl q l x) (2*(1-q)) (bl q l x)
def LR (q l x a b m u : ℝ) :=
  polar q l x a b m u (2*(1-q)) (bl q l x) 1 (1-l*q*x^2)
def RR (q l x a b m u : ℝ) :=
  polar q l x a b m u 1 (1-l*q*x^2) 1 (1-l*q*x^2)
def energy (q l p x a ax b bx : ℝ) :=
  (1-q*x^2)*(1-l*q*x^2)*(b*ax-bx*a)+p*(1-q*x^2)*a^2-3*q*x*(1-l)*b*a-q*b^2*(1-l*q*x^2)
def guard (q l x h : ℝ) :=
  2*(1-l*q*x^2)*(1+h*q-q*(1+h*q*x))-(1-x)*(1-l*q)*(1+h*q+q*x*(1+h*q*x))
def flat (q x h : ℝ) :=
  1-q*x+h*q*(1-q*x^2)
def df (q x h : ℝ) :=
  -q-2*h*q^2*x
def rn (q l u : ℝ) :=
  u*(1-q)+2*q*(1-l)
def term (q l u : ℝ) :=
  (1-q)*(1+q)*((1-l*q)*(1-l-u)+l*rn q l u)
def bottom (q l u : ℝ) :=
  term q l u+2*(1-l*q)*((1+q)*u+rn q l u)
def top (q l u : ℝ) :=
  term q l u+2*rn q l u*(1-l*q+u)
def inlet (q l x a b u : ℝ) :=
  (a+q*x*b)*((1+q)*(1-l*q*x^2)*top q l u-core q l x 1 u*bottom q l u)
def outlet (q l x a b u : ℝ) :=
  q*(b+x*a)*((1+q)*(1-l*q*x^2)+x*core q l x 1 u)*bottom q l u
def tip (q l x a b u : ℝ) :=
  inlet q l x a b u-outlet q l x a b u
def flow (q l p x a ax b bx u : ℝ) :=
  (inlet q l x a b u+outlet q l x a b u)*energy q l p x a ax b bx+
    tip q l x a b u*(1-q*x^2)*(1-l)*a^2
def limit (q p : ℝ) :=
  1/2*(1-q)*(1-p)
def start (q a b : ℝ) :=
  2*a-(2+q)*b
def roof (q x f : ℝ) :=
  2048*(1+f*q*(1+x)^2)
def slope (q x f : ℝ) :=
  2048*2*f*q*(1+x)
def cub (v w y z x : ℝ) :=
  v+w*x+y*x^2+z*x^3
def grad (w y z x : ℝ) :=
  w+2*y*x+3*z*x^2
def cNS0 (r y : ℝ) :=
  (2048)+(-714+2192*y)*r+(1130-1204*y)*r^2
def cNS1 (r y : ℝ) :=
  (2048)+(-2960+4928*y)*r+(5012-5288*y)*r^2
def cNS2 (r y : ℝ) :=
  (-460-44*y)*r+(-899-1004*y)*r^2
def cNH0 (r y : ℝ) :=
  (20580+2312*y)+(1744-7436*y)*r+(-5880+13985*y)*r^2
def cNH1 (r y : ℝ) :=
  (-4081+7215*y)+(-71868+73338*y)*r+(68055-84207*y)*r^2
def cNH2 (r y : ℝ) :=
  (-9837-1110*y)+(112746-139596*y)*r+(-116541+138189*y)*r^2
def cNH3 (r y : ℝ) :=
  (8842-8310*y)+(-60194+75724*y)*r+(59384-68094*y)*r^2
def cPS0 (r y : ℝ) :=
  (2048)+(1492+820*y)*r+(-81-184*y)*r^2
def cPS1 (r y : ℝ) :=
  (2048)+(1976+4860*y)*r+(-276-920*y)*r^2
def cPS2 (r y : ℝ) :=
  (-532+4860*y)*r+(-1908-3715*y)*r^2
def cPH0 (r y : ℝ) :=
  (22891+105*y)+(-4788-6570*y)*r+(7202+61*y)*r^2
def cPH1 (r y : ℝ) :=
  (1364+411*y)+(5148-11064*y)*r+(-18060+33888*y)*r^2
def cPH2 (r y : ℝ) :=
  (-6804+10767*y)+(-38562+92082*y)*r+(29217-105201*y)*r^2
def cPH3 (r y : ℝ) :=
  (-1840-981*y)+(22660-76380*y)*r+(-13468+64386*y)*r^2
namespace Calc
def core (q l x m u : Plot) :=
  u*(m+q*x)+q*(1-x)*(1-l)
def left (q l x a b m u : Plot) :=
  let w := 1-q*x^2
  let L := q*(b+x*a)+m*(a+q*x*b)
  w*a*((1-l-u)*L-(1-l)*(m+q)*a)*(m+q)
def cross (q l x a b m u : Plot) :=
  let w := 1-q*x^2
  let L := q*(b+x*a)+m*(a+q*x*b)
  (b*(1-l*q*x^2)-l*x*w*a)*L*(m+q)+w*a^2*((1-l)*(1-m*x)*(m+q)-m*w*(1-l-u))
def right (q l x a b m : Plot) :=
  m*(1-l*q*x^2)*(x*a-b)*(1-q*x^2)*a
def polar (q l x a b m u j k r t : Plot) :=
  let g := core q l x m u
  2*left q l x a b m u*k*t+cross q l x a b m u*g*(j*t+r*k)+2*right q l x a b m*g^2*j*r
def bl (q l x : Plot) :=
  2*(1-q)*(1-l*q)+q*(1+l-2*l*q)*(1-x^2)
def LL (q l x a b m u : Plot) :=
  polar q l x a b m u (2*(1-q)) (bl q l x) (2*(1-q)) (bl q l x)
def LR (q l x a b m u : Plot) :=
  polar q l x a b m u (2*(1-q)) (bl q l x) 1 (1-l*q*x^2)
def RR (q l x a b m u : Plot) :=
  polar q l x a b m u 1 (1-l*q*x^2) 1 (1-l*q*x^2)
def energy (q l p x a ax b bx : Plot) :=
  (1-q*x^2)*(1-l*q*x^2)*(b*ax-bx*a)+p*(1-q*x^2)*a^2-3*q*x*(1-l)*b*a-q*b^2*(1-l*q*x^2)
def guard (q l x h : Plot) :=
  2*(1-l*q*x^2)*(1+h*q-q*(1+h*q*x))-(1-x)*(1-l*q)*(1+h*q+q*x*(1+h*q*x))
def flat (q x h : Plot) :=
  1-q*x+h*q*(1-q*x^2)
def df (q x h : Plot) :=
  -q-2*h*q^2*x
def rn (q l u : Plot) :=
  u*(1-q)+2*q*(1-l)
def term (q l u : Plot) :=
  (1-q)*(1+q)*((1-l*q)*(1-l-u)+l*rn q l u)
def bottom (q l u : Plot) :=
  term q l u+2*(1-l*q)*((1+q)*u+rn q l u)
def top (q l u : Plot) :=
  term q l u+2*rn q l u*(1-l*q+u)
def inlet (q l x a b u : Plot) :=
  (a+q*x*b)*((1+q)*(1-l*q*x^2)*top q l u-core q l x 1 u*bottom q l u)
def outlet (q l x a b u : Plot) :=
  q*(b+x*a)*((1+q)*(1-l*q*x^2)+x*core q l x 1 u)*bottom q l u
def tip (q l x a b u : Plot) :=
  inlet q l x a b u-outlet q l x a b u
def flow (q l p x a ax b bx u : Plot) :=
  (inlet q l x a b u+outlet q l x a b u)*energy q l p x a ax b bx+
    tip q l x a b u*(1-q*x^2)*(1-l)*a^2
def limit (q p : Plot) :=
  (frac 1 2)*(1-q)*(1-p)
def start (q a b : Plot) :=
  2*a-(2+q)*b
def roof (q x f : Plot) :=
  2048*(1+f*q*(1+x)^2)
def slope (q x f : Plot) :=
  2048*2*f*q*(1+x)
def cub (v w y z x : Plot) :=
  v+w*x+y*x^2+z*x^3
def grad (w y z x : Plot) :=
  w+2*y*x+3*z*x^2
def cNS0 (r y : Plot) :=
  (2048)+(-714+2192*y)*r+(1130-1204*y)*r^2
def cNS1 (r y : Plot) :=
  (2048)+(-2960+4928*y)*r+(5012-5288*y)*r^2
def cNS2 (r y : Plot) :=
  (-460-44*y)*r+(-899-1004*y)*r^2
def cNH0 (r y : Plot) :=
  (20580+2312*y)+(1744-7436*y)*r+(-5880+13985*y)*r^2
def cNH1 (r y : Plot) :=
  (-4081+7215*y)+(-71868+73338*y)*r+(68055-84207*y)*r^2
def cNH2 (r y : Plot) :=
  (-9837-1110*y)+(112746-139596*y)*r+(-116541+138189*y)*r^2
def cNH3 (r y : Plot) :=
  (8842-8310*y)+(-60194+75724*y)*r+(59384-68094*y)*r^2
def cPS0 (r y : Plot) :=
  (2048)+(1492+820*y)*r+(-81-184*y)*r^2
def cPS1 (r y : Plot) :=
  (2048)+(1976+4860*y)*r+(-276-920*y)*r^2
def cPS2 (r y : Plot) :=
  (-532+4860*y)*r+(-1908-3715*y)*r^2
def cPH0 (r y : Plot) :=
  (22891+105*y)+(-4788-6570*y)*r+(7202+61*y)*r^2
def cPH1 (r y : Plot) :=
  (1364+411*y)+(5148-11064*y)*r+(-18060+33888*y)*r^2
def cPH2 (r y : Plot) :=
  (-6804+10767*y)+(-38562+92082*y)*r+(29217-105201*y)*r^2
def cPH3 (r y : Plot) :=
  (-1840-981*y)+(22660-76380*y)*r+(-13468+64386*y)*r^2
end Calc

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
