import Papers.ModeEnergy
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Orbit
variable (U : Orbit p ℓ z S F)
include U

lemma expand (t : ℝ) : arcE p ℓ S F t =
    (t^2+ratioE p ℓ)*F t^2-2*p*t*(1+ratioE p ℓ)*S t*F t+
      p*(1+ℓ*t^2*ratioE p ℓ)*S t^2 := by
  unfold arcE Q P n
  linear_combination (2*t*S t*F t-ℓ*t^2*S t^2)*U.ratio_eq

lemma stroke_eq (t : ℝ) :
    (t*F t-p*S t)*stroke p ℓ S F t+F t*w t*(ratioE p ℓ*P ℓ S F t)=
    arcE p ℓ S F t := by
  rw [U.expand]
  unfold stroke Q P w
  linear_combination (t*S t*F t)*U.ratio_eq

lemma s_max (ht : t∈Icc (-z) z) : S t≤S z := by
  have e := (U.high ht (right_mem_Icc.mpr (by linarith [U.hz])) ht.2).1
  have h1 : W z≤W t := by
    have h := sq_le_sq.mpr ((abs_le.mpr ht).trans (le_abs_self z))
    exact sqrt_le_sqrt (sub_le_sub_left h _)
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right h1 (U.nn t ht).1).trans e) (wp U.right)

omit U in
lemma gamma_R (hl : ℓ<1) (ht : |t|<1) : gamma ℓ t*R ℓ t=w t := by
  have hh := vp hl ht
  unfold gamma R w
  field_simp
  exact ws ht
end Orbit
end PL01.Family.PG.Transfer
