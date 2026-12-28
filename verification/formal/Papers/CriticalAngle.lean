import Papers.LogInputs
/-! Number theory is needed only to exclude two simultaneous algebraic arctangent data. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

structure Deep (κ : Param) : Prop extends Arithmetic κ where
  bad : ¬Accept κ.K
  hl : HermiteLindemann
  gs : GelfondSchneider

namespace Deep
variable (H : Deep κ)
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
  · apply ((as_angle hv).sub (as_angle ha)).no_flat H.hl
      (sub_pos.mpr (arctan_strictMono he))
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
  apply ((as_angle (alg_div hv H.knum)).sub (as_angle (alg_div ha H.knum))).no_turn
    H.gs h2 H.knum (H.irrational hm)
  have h3 := root_angle κ hz
  rw [angle] at h3
  rw [eq_sub_of_add_eq' h3]
  exact (as_angle (alg_div (hv.add (H.m.mul ha)) H.nnum)).sub (as_angle ha)

end Deep

end PL01.Family.RealSigns.Rates
