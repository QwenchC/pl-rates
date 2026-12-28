import Papers.LateralMoment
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

lemma critical_margin : O.C.z<C₀ := by
  have hu := Region.margin O.range ⟨O.ref_pos.le,O.ref_half.le⟩
  rw [O.ref_tan] at hu
  have hx : 0 < cos O.ref := by rw [O.ref_cos];exact div_pos one_pos (Mpos _)
  exact lt_of_mul_lt_mul_right (sub_pos.mp hu) hx.le

lemma coarse (hm : 0<κ.m) :
    lam κ' * multiplier O.C.sumAng O.ref * Sl O.C.sumAng O.ref / 2 <
      C₀*O.normalizer - O.axial := by
  have H := O.wing hm
  have h1 := sufficient H.H H.hx H.ht Wing.lt.le (O.J_bound hm)
  have h2 := H.main
  unfold rhs at h1
  change _ ≤ C₀*O.normalizer - O.axial at h2
  linarith only [h1,h2]

lemma weighted (hm : 0<κ.m) :
    lam κ * multiplier O.C.sumAng O.ref * cos O.ref * (O.c-O.C.z)/2 < C₀-O.c := by
  have H := O.wing hm
  have hp : 0<cos O.ref-sin O.ref/C₀ := by
    rw [sub_pos,div_lt_iff₀ H.H.cpos,mul_comm]
    exact sub_pos.mp (H.H.margin ⟨H.hx.le,H.ht.le⟩)
  have hr : 0 < multiplier O.C.sumAng O.ref :=
    mul_pos (mul_pos hp H.cx) (div_pos (H.su (right_mem_Icc.mpr H.span.le)) H.H.s)
  have h1 := H.Sl_ge
  change O.axial*cos O.ref-O.normalizer*sin O.ref≤_ at h1
  have hv : O.axial=O.c*O.normalizer := ((eq_div_iff (O.D_pos hm).ne').mp (O.ratio_D hm)).symm
  rw [O.ref_tan,hv] at h1
  have hh := O.coarse hm
  rw [hv,O.lam_eq] at hh
  apply lt_of_mul_lt_mul_right _ (O.D_pos hm).le
  have ht := H.pos
  rw [O.lam_eq] at ht
  linarith only [hh,mul_le_mul_of_nonneg_left h1 (mul_pos ht hr).le]

lemma threshold_margin (hm : 0<κ.m) :
    lam κ * cos O.ref^2 * (1/(1+O.C.z/O.C.v)) * (1-O.C.z/C₀)*(O.c-O.C.z)/2
      < C₀-O.c := by
  have H := O.wing hm
  have hz := O.critical_margin
  have hn := sub_pos.mpr ((div_lt_one H.H.cpos).mpr hz)
  have hl := H.pos
  rw [O.lam_eq] at hl
  apply lt_of_le_of_lt _ (O.weighted hm)
  rw [multiplier,O.ref_tan]
  have h1 := mul_le_mul_of_nonneg_left (O.normal_cmp hm)
    (mul_pos (mul_pos (mul_pos hl (sq_pos_of_pos H.cx)) hn) O.widthPos).le
  change _ ≤ lam κ*((cos O.ref-O.C.z*cos O.ref/C₀)*cos O.ref*(sin O.outAng/O.σ))*
    cos O.ref*(O.c-O.C.z)/2
  linear_combination h1/2

end Orbit

end Relative.ScalePath
end PL01.Family
