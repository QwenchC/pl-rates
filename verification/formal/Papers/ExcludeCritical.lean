import Papers.CriticalAngle
import Papers.AffineEliminate
/-! Both critical inversions at an algebraic step would force an algebraic root. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

namespace Deep
variable (H : Deep κ)
include H

lemma critical_value (hz : 0≤z) (hd : IsAlgebraic ℚ (critical κ z)) :
    Transcendental ℚ (rho κ z^2) := by
  intro hr
  have hu := rho_pos κ z
  have ht := rho_lt κ hz
  have hc := H.bnum.mul (isAlgebraic_one.sub hr)
  have hne : κ.b*(1-rho κ z^2)≠0 :=
    mul_ne_zero κ.bpos.ne' (by nlinarith)
  suffices IsAlgebraic ℚ z ∧ IsAlgebraic ℚ (root κ z) from H.exclude hz this.1 this.2
  by_cases hm : κ.m=0
  · have hb := (hd.add isAlgebraic_one).sub (alg_div ((alg_div isAlgebraic_one hr).sub
      isAlgebraic_one) (alg_two.mul H.a))
    exact paired hr hc hne (ratio_pair κ z) hd hb (flat_pair hm z)
  have hk : IsAlgebraic ℚ (critK κ z^2) := by
    rw [← critical_eq]
    exact (isAlgebraic_one.add (H.m.mul hd)).pow 2
  have hg := (alg_two.mul hr).mul H.m
  have ha := alg_div ((hk.mul hr).sub (hr.mul (isAlgebraic_one.add ((H.m.pow 2).mul hr)))) hg
  have hb := alg_div ((hk.mul (isAlgebraic_one.sub hc)).sub
    (hr.mul ((H.nnum.pow 2).sub ((H.m.pow 2).mul hc)))) hg
  exact paired hr hc hne (ratio_pair κ z) ha hb (mixed_pair hm z)

end Deep

end PL01.Family.RealSigns.Rates
