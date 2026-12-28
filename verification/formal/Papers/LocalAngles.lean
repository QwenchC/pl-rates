import Papers.RateAlgebra
/-! Paper II §12. A branch-specific reduction to the simultaneous
algebraicity of two real trigonometric coordinates at a single angle. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}


def ClearAngles (κ : Param) : Prop :=
  ∀ t∈Ioo (0:ℝ) (π/2), AngleNumber t →
    (κ.m=0 → Transcendental ℚ t) ∧ (κ.m≠0 → ¬AngleNumber (κ.K*t))

structure Separated (κ : Param) : Prop extends Arithmetic κ where
  bad : ¬Accept κ.K
  sep : ClearAngles κ

namespace Separated
variable (H : Separated κ)
include H

lemma irrational (hm : κ.m≠0) : Irrational κ.K := by
  by_contra he
  apply H.bad
  refine ⟨he,?_⟩
  intro h
  have hh := κ.Krel
  rw [h,Param.A] at hh
  exact hm (by linarith)

lemma exclude (hz : 0≤z) (ha : IsAlgebraic ℚ z) : Transcendental ℚ (root κ z) := by
  intro hv
  let v := root κ z
  have he : z<v := root_gt _ hz
  by_cases hm : κ.m=0
  · have ht : arctan v-arctan z∈Ioo 0 (π/2) :=
      ⟨sub_pos.mpr (arctan_strictMono he),
       (sub_le_self _ (arctan_nonneg.mpr hz)).trans_lt (arctan_lt_pi_div_two _)⟩
    apply (H.sep _ ht ((as_angle hv).sub (as_angle ha))).1 hm
    have hw := root_eq κ hz
    rw [F,ite_eq_left hm,J,J] at hw
    have eq : arctan v-arctan z =
        v/(1+v^2)-z/(1+z^2)+(2*κ.a)*((v+z)/(1+v^2)) := by
      have hp := κ.ha
      have h1 := (div_eq_iff (by positivity : 2*κ.a≠0)).mp (sub_eq_zero.mp hw)
      unfold v
      linarith
    rw [eq]
    have hu := isAlgebraic_one.add (hv.pow 2)
    exact ((alg_div hv hu).sub (alg_div ha (isAlgebraic_one.add (ha.pow 2)))).add
      ((alg_two.mul H.a).mul (alg_div (hv.add ha) hu))
  have hk := κ.Kpos
  have h1 := div_lt_div_of_pos_right he hk
  have hn := arctan_nonneg.mpr (div_nonneg hz hk.le)
  have h2 : arctan (v/κ.K)-arctan (z/κ.K)∈Ioo 0 (π/2) :=
    ⟨sub_pos.mpr (arctan_strictMono h1),
      (sub_le_self _ hn).trans_lt (arctan_lt_pi_div_two _)⟩
  apply (H.sep _ h2 ((as_angle (alg_div hv H.knum)).sub (as_angle (alg_div ha H.knum)))).2 hm
  have h3 := root_angle κ hz
  rw [angle] at h3
  rw [eq_sub_of_add_eq' h3]
  exact (as_angle (alg_div (hv.add (H.m.mul ha)) H.nnum)).sub (as_angle ha)

end Separated

end PL01.Family.RealSigns.Rates

