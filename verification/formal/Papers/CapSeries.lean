import Papers.BoxTest
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
def hiS (w : ℝ) := 1 - 1/6*w + 1/120*w^2 - 1/5040*w^3 + 1/362880*w^4
def loS (w : ℝ) := 1 - 1/6*w + 1/120*w^2 - 1/5040*w^3 + 1/362880*w^4 - 1/39916800*w^5
def hiC (w : ℝ) := 1 - 1/2*w + 1/24*w^2 - 1/720*w^3 + 1/40320*w^4
def hiP (w : ℝ) := 1/3 - 1/30*w + 1/840*w^2 - 1/45360*w^3 + 1/3991680*w^4
def hiV (w : ℝ) := 1/2 - 1/24*w + 1/720*w^2 - 1/40320*w^3 + 1/3628800*w^4
def hiW (w : ℝ) := 2/3 - 2/15*w + 4/315*w^2 - 2/2835*w^3 + 4/155925*w^4
def loW (w : ℝ) := 2/3 - 2/15*w + 4/315*w^2 - 2/2835*w^3 + 4/155925*w^4 - 4/6081075*w^5
def loD (w t : ℝ) :=
  let T := 1-2*t
  1/3*(1+T) - 1/60*w*(1+T+T^2+T^3)
    + 1/2520*w^2*(1+T+T^2+T^3+T^4+T^5)
    - 1/181440*w^3*(1+T+T^2+T^3+T^4+T^5+T^6+T^7)
    + 1/19958400*w^4*(1+T+T^2+T^3+T^4+T^5+T^6+T^7+T^8+T^9)
    - 1/3113510400*w^5*(1+T+T^2+T^3+T^4+T^5+T^6+T^7+T^8+T^9+T^10+T^11)
def loJ (w t : ℝ) := (1+t)*loS (w*(1+t)^2)-t*hiS (w*t^2)*hiS (w*(1-2*t)^2)
def uPoly (w t : ℝ) := w*(1-2*t)^2*(17/192*t+49/1920*(1-2*t))
def hiZ (w t : ℝ) :=
  t*hiS (w*t^2)*hiV (w*(1-2*t)^2)+(1-2*t)*hiC (w*t^2)*hiP (w*(1-2*t)^2)
def hiF (w t : ℝ) := hiC (w*t^2)*hiW w-t*loS (w*t^2)*loS w*loS w
def hiR (w t : ℝ) :=
  2*hiS w*hiW w*uPoly w t+hiF w t*hiC (w*t^2)*(1-t)*hiS (w*(1-t)^2)*hiZ w t
def early (w t : ℝ) := loD w t*loJ w t*loW w-2*hiS w*hiS (w*t^2)*hiR w t
def late (w t : ℝ) := t*loD w t*loW w-(1-2*t)*hiR w t

open BoxProof
namespace Proof
open Plot
def hiS (w : Plot) := 1 - (frac 1 6)*w + (frac 1 120)*w^2 - (frac 1 5040)*w^3 + (frac 1 362880)*w^4
def loS (w : Plot) := 1 - (frac 1 6)*w + (frac 1 120)*w^2 - (frac 1 5040)*w^3 + (frac 1 362880)*w^4 - (frac 1 39916800)*w^5
def hiC (w : Plot) := 1 - (frac 1 2)*w + (frac 1 24)*w^2 - (frac 1 720)*w^3 + (frac 1 40320)*w^4
def hiP (w : Plot) := (frac 1 3) - (frac 1 30)*w + (frac 1 840)*w^2 - (frac 1 45360)*w^3 + (frac 1 3991680)*w^4
def hiV (w : Plot) := (frac 1 2) - (frac 1 24)*w + (frac 1 720)*w^2 - (frac 1 40320)*w^3 + (frac 1 3628800)*w^4
def hiW (w : Plot) := (frac 2 3) - (frac 2 15)*w + (frac 4 315)*w^2 - (frac 2 2835)*w^3 + (frac 4 155925)*w^4
def loW (w : Plot) := (frac 2 3) - (frac 2 15)*w + (frac 4 315)*w^2 - (frac 2 2835)*w^3 + (frac 4 155925)*w^4 - (frac 4 6081075)*w^5
def loD (w t : Plot) :=
  let T := 1-2*t
  (frac 1 3)*(1+T) - (frac 1 60)*w*(1+T+T^2+T^3)
    + (frac 1 2520)*w^2*(1+T+T^2+T^3+T^4+T^5)
    - (frac 1 181440)*w^3*(1+T+T^2+T^3+T^4+T^5+T^6+T^7)
    + (frac 1 19958400)*w^4*(1+T+T^2+T^3+T^4+T^5+T^6+T^7+T^8+T^9)
    - (frac 1 3113510400)*w^5*(1+T+T^2+T^3+T^4+T^5+T^6+T^7+T^8+T^9+T^10+T^11)
def loJ (w t : Plot) := (1+t)*loS (w*(1+t)^2)-t*hiS (w*t^2)*hiS (w*(1-2*t)^2)
def uPoly (w t : Plot) := w*(1-2*t)^2*((frac 17 192)*t+(frac 49 1920)*(1-2*t))
def hiZ (w t : Plot) :=
  t*hiS (w*t^2)*hiV (w*(1-2*t)^2)+(1-2*t)*hiC (w*t^2)*hiP (w*(1-2*t)^2)
def hiF (w t : Plot) := hiC (w*t^2)*hiW w-t*loS (w*t^2)*loS w*loS w
def hiR (w t : Plot) :=
  2*hiS w*hiW w*uPoly w t+hiF w t*hiC (w*t^2)*(1-t)*hiS (w*(1-t)^2)*hiZ w t
def early (w t : Plot) := loD w t*loJ w t*loW w-2*hiS w*hiS (w*t^2)*hiR w t
def late (w t : Plot) := t*loD w t*loW w-(1-2*t)*hiR w t

def testA := early (frac 5 2*X) (frac 1 4*Y)
def testB := late (frac 5 2*X) (frac 1 4*(1+Y))
def big : Radix := ⟨704,40,54⟩
def little : Radix := ⟨704,32,47⟩
end Proof

end PL01.Family.Relative.Threshold
