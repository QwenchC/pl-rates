import Papers.RiverDuration
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
open PL01.Family.TwoQuery.Dual
open Interp Planar
variable {a b c d e f h k l m p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {P T : Law a} {g : Data Space} {i : Fin 3}
variable {X Y : Fit}

namespace Fit
theorem Stationary.scaled (HX : X.Stationary) (HY : Y.Stationary) :
    Y.a*(Y.Q-X.Q)*(Y.R^2+Y.a)+2*Y.a^2*(Y.d-X.d)*X.u*(Y.x-X.x)-
      (X.a-Y.a)*(Y.R^2*volumeRate X.P+Y.r^2*volumeRate X.T)≤0 := by
  have h := HX.compare HY
  have ha := Y.pos
  rw [initial,offsetBill,Planar.cost,Planar.cost] at h
  field_simp at h
  linarith only [h]
end Fit

def slopeTest (X : Fit) (a q d x R r : ℝ) :=
  a*(q-X.Q)*(R+a)+2*a^2*(d-X.d)*X.u*(x-X.x)-
    (X.a-a)*(R*volumeRate X.P+r*volumeRate X.T)

theorem Fit.Stationary.support (HX : X.Stationary) (HY : Y.Stationary) :
    slopeTest X Y.a Y.Q Y.d Y.x (Y.R^2) (Y.r^2)≤0 :=
  HX.scaled HY

end PL01.Family.TwoQuery.Pattern
