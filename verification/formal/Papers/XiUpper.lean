import Papers.MomentLoss
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param}
open Threshold

namespace Orbit
variable (O : Orbit κ κ' b d r h e)

local notation "C₀" => Threshold.C O.C.sumAng

lemma weight_id :
    lam κ*cos O.ref^2*(1/(1+O.C.z/O.C.v))=κ.m/O.costB := by
  rw [O.ref_cos,lam,costB,← Msq]
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

lemma Xi_split : O.Xi=κ.m/κ.n*O.c^2+κ.m/O.costB*(O.c-O.C.z)^2 := by
  rw [Xi,Choice.score];ring

lemma loss_margin (hm : 0<κ.m) :
    κ.m/O.costB*(1-O.C.z/C₀)*(O.c-O.C.z)/2<C₀-O.c := by
  have h1 := O.threshold_margin hm
  rw [O.weight_id] at h1
  exact h1
lemma c_limit (hm : 0<κ.m) : O.c<C₀ := by
  have hp := Region.cpos O.range
  have hs := sub_pos.mpr ((div_lt_one hp).mpr O.critical_margin)
  exact sub_pos.mp ((div_pos (mul_pos (mul_pos (div_pos hm O.cost_pos) hs) O.widthPos)
    two_pos).trans (O.loss_margin hm))

lemma compare_squares (hm : 0<κ.m) :
    O.c^2+κ.m/O.costB*(O.c-O.C.z)^2<C₀^2 := by
  have h := O.c_limit hm
  have hp := Region.cpos O.range
  have h1 : 2*(O.c-O.C.z) ≤ (C₀+O.c)*(1-O.C.z/C₀) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h.le (add_pos hp O.hz).le]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos (div_pos hm O.cost_pos) O.widthPos).le
  have h3 := mul_lt_mul_of_pos_left (O.loss_margin hm) (add_pos hp O.cpos)
  linarith only [h2,h3]

theorem Xi_upper (hm : 0<κ.m) : O.Xi<C₀^2 := by
  have h : κ.m/κ.n≤1 := (div_le_one κ.npos).mpr (κ.hm.trans κ.half)
  rw [O.Xi_split]
  exact (add_le_add_left (mul_le_of_le_one_left (sq_nonneg _) h) _).trans_lt (O.compare_squares hm)

end Orbit

end Relative.ScalePath
end PL01.Family
