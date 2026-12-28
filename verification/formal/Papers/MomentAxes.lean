import Papers.ArcRemainder
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral

def numerator (κ : Param) (x y : ℝ) := ∫ u in x..y,B κ x u*sin u
def denominator (κ : Param) (x y : ℝ) := ∫ u in x..y,B κ x u*cos u

lemma Bcont (κ : Param) (x : ℝ) : Continuous (B κ x) := continuous_iff_continuousAt.mpr
  fun u => (Bder κ x u).continuousAt
lemma num_der (κ : Param) (x u : ℝ) : HasDerivAt (numerator κ x) (B κ x u*sin u) u := by
  have h := (Bcont κ x).mul continuous_sin
  exact integral_hasDerivAt_right (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt
lemma den_der (κ : Param) (x u : ℝ) : HasDerivAt (denominator κ x) (B κ x u*cos u) u := by
  have h := (Bcont κ x).mul continuous_cos
  exact integral_hasDerivAt_right (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt
lemma num_zero (κ : Param) (x : ℝ) : numerator κ x x=0 := by simp [numerator]
lemma den_zero (κ : Param) (x : ℝ) : denominator κ x x=0 := by simp [denominator]

lemma num_end (κ : Param) (x y : ℝ) :
    lam κ*numerator κ x y=U κ x y*sin y-B κ x y*cos y := by
  have hh := integral_eq_sub_of_hasDerivAt (a:=x) (b:=y) (fun t _ => Wing.wronskian κ x t)
    ((continuous_const.mul (Bcont κ x) |>.mul continuous_sin).intervalIntegrable _ _)
  simp only [mul_assoc,integral_const_mul,B0,U0] at hh
  unfold numerator
  linarith only [hh]
lemma den_end (κ : Param) (x y : ℝ) :
    lam κ*denominator κ x y=B κ x y*sin y+U κ x y*cos y-1 := by
  have hd (t : ℝ) : HasDerivAt (fun u => B κ x u*sin u+U κ x u*cos u)
      (lam κ*B κ x t*cos t) t := by
    convert ((Bder κ x t).mul (hasDerivAt_sin t)).add ((Uder κ x t).mul
      (hasDerivAt_cos t)) using 1 <;> try rfl
    ring
  have hh := integral_eq_sub_of_hasDerivAt (a:=x) (b:=y) (fun t _ => hd t)
    ((continuous_const.mul (Bcont κ x) |>.mul continuous_cos).intervalIntegrable _ _)
  simp only [mul_assoc,integral_const_mul,B0,U0] at hh
  unfold denominator
  linarith only [hh,sin_sq_add_cos_sq x]

end PL01.Family.Relative.Threshold
