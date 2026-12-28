import Family.WSpan
/-! The projection inequalities certify a contact without any step cutoffs. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
variable {P : ℝ}

namespace Shift
variable (ha : Shift α) (H : Interior p ℓ)
include ha H

lemma tangent_div (z v : ℝ) :
    tangent (param (ha.inside H)) z v=tangent (param H) z v/(1-α) := by
  have hb := ha.gap
  simp only [tangent,ha.scaled_angle H,ha.scaled_ratio H,ha.scaled_m H,ha.scaled_a H,
    mul_eq_zero,hb.ne',false_or]
  split <;> simp only [div_eq_mul_inv,mul_inv] <;> ring

lemma advance_div (z v : ℝ) :
    advance (param (ha.inside H)) z v=advance (param H) z v/(1-α) := by
  have hb := ha.gap
  simp only [advance,ha.scaled_angle H,ha.scaled_ratio H,ha.scaled_m H,ha.scaled_a H,
    mul_eq_zero,hb.ne',false_or]
  split <;> simp only [div_eq_mul_inv,mul_inv] <;> ring

lemma scale_card (A : Card (param H) z v P h) :
    Card (param (ha.inside H)) z v (P/(1-α)) (adjusted α h) := by
  refine ⟨A.base,A.later,(ha.scaled_angle H _ _).trans_lt A.half,div_pos A.pos ha.gap,
    ?_,?_,ha.hgt A.moves⟩
  · rw [ha.tangent_div H,A.proj]
  rw [ha.advance_div H,ha.scaled_angle H,adjusted,A.span]
  have := ha.gap
  field_simp
  ring

end Shift

/-- A certificate with no constraints on the induced step other than 1 < h.
    Only the two pointwise projections have to be evaluated. -/
theorem witness (H : Interior p ℓ) (A : Card (param H) z v P h) (hw : 0≤w)
    (hp : P+w ≤ ratio (param H) z v)
    (hf : z=0 ∨ P+w=ratio (param H) z v)
    (hr : r=(1-p)*ratio (param H) z v+p*(P+w)) :
    Contact p ℓ h (w/h) r (cos (angle (param H) z v+arctan z)) (energyAt (param H) z) := by
  apply read_card H A hw hp hf hr
  have h0 : P+w ≤ r := by
    linarith only [hr,mul_nonneg (sub_nonneg.mpr H.hp'.le) (sub_nonneg.mpr hp)]
  have ht : w<r := by linarith only [A.pos,h0]
  have hu := hw.trans_lt ht
  let α := w/r
  have ha : Shift α := ⟨div_nonneg hw hu.le,(div_lt_one hu).mpr ht⟩
  have hw' : α*r=w := div_mul_cancel₀ _ hu.ne'
  have hy : P/(1-α) ≤ r := by
    rw [div_le_iff₀ ha.gap]
    linarith only [h0,hw']
  have hz : r ≤ ratio (param H) z v := by
    linarith only [hr,mul_le_mul_of_nonneg_left hp H.hp.le]
  have hp' := (hy.trans hz).trans_eq (ha.scaled_ratio H z v).symm
  have hf' : z=0 ∨ P/(1-α)=ratio (param (ha.inside H)) z v := by
    refine hf.imp_right ?_
    intro hc
    have he := le_antisymm hz (hc.symm.le.trans h0)
    rw [ha.scaled_ratio H,← he,div_eq_iff ha.gap.ne']
    linarith only [he,hw',hc]
  have hh := (ha.scale_card H A).step_lt hp' hf'
  have hx := mul_le_mul_of_nonneg_left hh.le ha.gap.le
  rw [ha.right_sub,mul_one] at hx
  apply (mul_le_mul_of_nonneg_right hx hu.le).trans
  rw [sub_mul,hw',one_mul]

end Relative
end PL01.Family
