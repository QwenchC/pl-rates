import Papers.WillowJump
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

lemma span_rate (hv : 0<v) (k : ℝ) :
    HasDerivAt (fun t => Pattern.reach v t^2) (-2*k*Pattern.reach v k^4) k := by
  have hi := (hasDerivAt_const k (1:ℝ)).div (((hasDerivAt_id' k).pow 2).const_add (1/v^2))
    (show 1/v^2+k^2≠0 by positivity)
  simp only [reach_sq hv,show Pattern.reach v k^4=(Pattern.reach v k^2)^2 by ring]
  convert! hi using 1
  simp only [Pi.pow_apply,div_pow]
  ring

lemma angle_rate (_hv : 0<v) (h k : ℝ) :
    HasDerivAt (fun t => Pattern.angle v h t) (-(Pattern.reach v k^2)) k := by
  have hd := (hasDerivAt_id' k).const_mul v
  convert! (hd.arctan.const_sub (Real.arctan (v*h))).const_mul v using 1
  rw [Pattern.reach,div_pow,Real.sq_sqrt (by positivity)]
  ring
lemma bottom₀ (hv : 0<v) (h k : ℝ) :
    HasDerivAt (fun t => m₀ v h t) (-(k^2*Pattern.reach v k^4)) k := by
  have ht := (span_rate hv k).mul (hasDerivAt_id' k)
  convert! (((angle_rate hv h k).add ht).sub_const (Pattern.reach v h^2*h)).div_const 2 using 1
  ring
lemma bottom₁ (hv : 0<v) (h k : ℝ) :
    HasDerivAt (fun t => m₁ v h t) (-k*Pattern.reach v k^4) k := by
  convert! ((span_rate hv k).sub_const (Pattern.reach v h^2)).div_const 2 using 1
  ring
lemma bottom₂ (hv : 0<v) (h k : ℝ) :
    HasDerivAt (fun t => m₂ v h t) (-(Pattern.reach v k^4)) k := by
  convert! ((angle_rate hv h k).sub (bottom₀ hv h k)).const_mul (v^2) using 1
  rw [show Pattern.reach v k^4=(Pattern.reach v k^2)^2 by ring,reach_sq hv]
  field_simp
  ring

end PL01.Family.TwoQuery.Slate.Boundary
