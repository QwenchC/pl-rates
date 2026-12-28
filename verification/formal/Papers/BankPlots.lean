import Papers.SignPlots
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
/-! Seven Bernstein envelopes for Paper IV §12. Both radical polynomials
are scaled by 256, leaving all ratios unchanged. -/
def eR (w n : ℝ) :=
  1280*n+2000*w
def pR (w n : ℝ) :=
  256*n^2+2400*n*w+625*w^2
def ww (q y : ℝ) :=
  1-q*y*y
def nn (q ℓ y : ℝ) :=
  1-ℓ*q*y*y
def gg (q y : ℝ) :=
  9+q*y*(8-y)
def cc (q ℓ y : ℝ) :=
  ℓ*y*gg q y*ww q y+8*(1+y)*nn q ℓ y
def sBot (q ℓ y : ℝ) :=
  ww q y*(1-ℓ*q)+(1-q)*nn q ℓ y
def sTop (q ℓ y : ℝ) :=
  (1-ℓ)*q*(1+y)*(1-q)
def dRaw (q ℓ y m : ℝ) :=
  (1+q)*(sBot q ℓ y-m*y*sTop q ℓ y)
def nRaw (q ℓ y m : ℝ) :=
  18*m*(sBot q ℓ y-sTop q ℓ y)*(1+q*y)^2*ww q y
def pz (q ℓ : ℝ) :=
  pR (1-q) (1-ℓ*q)
def fz (q ℓ : ℝ) :=
  (1-q)*eR (1-q) (1-ℓ*q)
def pt (q ℓ y : ℝ) :=
  pR (ww q y) (nn q ℓ y)
def ft (q ℓ y : ℝ) :=
  ww q y*eR (ww q y) (nn q ℓ y)
def pm (q ℓ y : ℝ) :=
  pR (4-q*(y-1)^2) (4-ℓ*q*(y-1)^2)
def fm (q ℓ y : ℝ) :=
  (4-ℓ*q*(y-1)^2)*eR (4-q*(y-1)^2) (4-ℓ*q*(y-1)^2)
def vg (q ℓ y : ℝ) :=
  gg q y*ww q y*nn q ℓ y*ft q ℓ y
def wc (q ℓ y : ℝ) :=
  cc q ℓ y*q*(1+y)
def denL (q ℓ y : ℝ) :=
  2*pt q ℓ y*pz q ℓ^2
def denH (q ℓ y : ℝ) :=
  pt q ℓ y*pz q ℓ*fm q ℓ y
def lowL (q ℓ y h : ℝ) :=
  (1+ℓ*h)*fz q ℓ*(vg q ℓ y*(2*pz q ℓ)+wc q ℓ y*(fz q ℓ*pt q ℓ y+ft q ℓ y*pz q ℓ))+
    cc q ℓ y*(1-q)*h*denL q ℓ y
def lowH (q ℓ y h : ℝ) :=
  (1+ℓ*h)*fz q ℓ*(vg q ℓ y*fm q ℓ y+wc q ℓ y*pt q ℓ y*pm q ℓ y)+
    cc q ℓ y*(1-q)*h*denH q ℓ y
def signL (q ℓ y h m a b : ℝ) :=
  dRaw q ℓ y m*lowL q ℓ y h*a-nRaw q ℓ y m*denL q ℓ y*b
def signH (q ℓ y h m a b : ℝ) :=
  dRaw q ℓ y m*lowH q ℓ y h*a-nRaw q ℓ y m*denH q ℓ y*b
def polS (u v : ℝ) :=
  120754*v^2+164982*u^1*v^1+88747*u^2
def polA (x u v : ℝ) :=
  (1-x)*(200490*v^9+251667*u^1*v^8+3138444*u^2*v^7+1307964*u^3*v^6+6601266*u^4*v^5+2276316*u^5*v^4+2633316*u^6*v^3+732636*u^7*v^2+190305*u^8*v^1+18466*u^9)+
    x*(207348*v^9+620919*u^1*v^8+3925152*u^2*v^7+6109152*u^3*v^6+9889362*u^4*v^5+8419194*u^5*v^4+5417664*u^6*v^3+2152008*u^7*v^2+521100*u^8*v^1+57393*u^9)
def polB (x u v : ℝ) :=
  (1-x)*(123571*v^3+220614*u^1*v^2+185709*u^2*v^1+56914*u^3)+
    x*(114632*v^3+329493*u^1*v^2+241185*u^2*v^1+93203*u^3)
def polC (u v : ℝ) :=
  124093*v^4+328340*u^1*v^3+435354*u^2*v^2+205912*u^3*v^1+82799*u^4
def polD (x u v : ℝ) :=
  (1-x)*(114357*v^5+561935*u^1*v^4+993750*u^2*v^3+950660*u^3*v^2+405835*u^4*v^1+93827*u^5)+
    x*(106834*v^5+525660*u^1*v^4+895420*u^2*v^3+987440*u^3*v^2+381445*u^4*v^1+119639*u^5)
def polG (u v : ℝ) :=
  106834*v^5+526105*u^1*v^4+890870*u^2*v^3+1001490*u^3*v^2+370320*u^4*v^1+123790*u^5
def polH (u v : ℝ) :=
  107165*v^2+90314*u^1*v^1+82527*u^2

namespace Calc
def eR (w n : Plot) :=
  1280*n+2000*w
def pR (w n : Plot) :=
  256*n^2+2400*n*w+625*w^2
def ww (q y : Plot) :=
  1-q*y*y
def nn (q ℓ y : Plot) :=
  1-ℓ*q*y*y
def gg (q y : Plot) :=
  9+q*y*(8-y)
def cc (q ℓ y : Plot) :=
  ℓ*y*gg q y*ww q y+8*(1+y)*nn q ℓ y
def sBot (q ℓ y : Plot) :=
  ww q y*(1-ℓ*q)+(1-q)*nn q ℓ y
def sTop (q ℓ y : Plot) :=
  (1-ℓ)*q*(1+y)*(1-q)
def dRaw (q ℓ y m : Plot) :=
  (1+q)*(sBot q ℓ y-m*y*sTop q ℓ y)
def nRaw (q ℓ y m : Plot) :=
  18*m*(sBot q ℓ y-sTop q ℓ y)*(1+q*y)^2*ww q y
def pz (q ℓ : Plot) :=
  pR (1-q) (1-ℓ*q)
def fz (q ℓ : Plot) :=
  (1-q)*eR (1-q) (1-ℓ*q)
def pt (q ℓ y : Plot) :=
  pR (ww q y) (nn q ℓ y)
def ft (q ℓ y : Plot) :=
  ww q y*eR (ww q y) (nn q ℓ y)
def pm (q ℓ y : Plot) :=
  pR (4-q*(y-1)^2) (4-ℓ*q*(y-1)^2)
def fm (q ℓ y : Plot) :=
  (4-ℓ*q*(y-1)^2)*eR (4-q*(y-1)^2) (4-ℓ*q*(y-1)^2)
def vg (q ℓ y : Plot) :=
  gg q y*ww q y*nn q ℓ y*ft q ℓ y
def wc (q ℓ y : Plot) :=
  cc q ℓ y*q*(1+y)
def denL (q ℓ y : Plot) :=
  2*pt q ℓ y*pz q ℓ^2
def denH (q ℓ y : Plot) :=
  pt q ℓ y*pz q ℓ*fm q ℓ y
def lowL (q ℓ y h : Plot) :=
  (1+ℓ*h)*fz q ℓ*(vg q ℓ y*(2*pz q ℓ)+wc q ℓ y*(fz q ℓ*pt q ℓ y+ft q ℓ y*pz q ℓ))+
    cc q ℓ y*(1-q)*h*denL q ℓ y
def lowH (q ℓ y h : Plot) :=
  (1+ℓ*h)*fz q ℓ*(vg q ℓ y*fm q ℓ y+wc q ℓ y*pt q ℓ y*pm q ℓ y)+
    cc q ℓ y*(1-q)*h*denH q ℓ y
def signL (q ℓ y h m a b : Plot) :=
  dRaw q ℓ y m*lowL q ℓ y h*a-nRaw q ℓ y m*denL q ℓ y*b
def signH (q ℓ y h m a b : Plot) :=
  dRaw q ℓ y m*lowH q ℓ y h*a-nRaw q ℓ y m*denH q ℓ y*b
def polS (u v : Plot) :=
  120754*v^2+164982*u^1*v^1+88747*u^2
def polA (x u v : Plot) :=
  (1-x)*(200490*v^9+251667*u^1*v^8+3138444*u^2*v^7+1307964*u^3*v^6+6601266*u^4*v^5+2276316*u^5*v^4+2633316*u^6*v^3+732636*u^7*v^2+190305*u^8*v^1+18466*u^9)+
    x*(207348*v^9+620919*u^1*v^8+3925152*u^2*v^7+6109152*u^3*v^6+9889362*u^4*v^5+8419194*u^5*v^4+5417664*u^6*v^3+2152008*u^7*v^2+521100*u^8*v^1+57393*u^9)
def polB (x u v : Plot) :=
  (1-x)*(123571*v^3+220614*u^1*v^2+185709*u^2*v^1+56914*u^3)+
    x*(114632*v^3+329493*u^1*v^2+241185*u^2*v^1+93203*u^3)
def polC (u v : Plot) :=
  124093*v^4+328340*u^1*v^3+435354*u^2*v^2+205912*u^3*v^1+82799*u^4
def polD (x u v : Plot) :=
  (1-x)*(114357*v^5+561935*u^1*v^4+993750*u^2*v^3+950660*u^3*v^2+405835*u^4*v^1+93827*u^5)+
    x*(106834*v^5+525660*u^1*v^4+895420*u^2*v^3+987440*u^3*v^2+381445*u^4*v^1+119639*u^5)
def polG (u v : Plot) :=
  106834*v^5+526105*u^1*v^4+890870*u^2*v^3+1001490*u^3*v^2+370320*u^4*v^1+123790*u^5
def polH (u v : Plot) :=
  107165*v^2+90314*u^1*v^1+82527*u^2

def radix : Radix := ⟨288,26,9⟩
end Calc
end PL01.Family.PG.Transfer.Seed.Bank.Cert
