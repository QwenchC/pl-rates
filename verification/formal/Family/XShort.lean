import Family.XEdge
/-! The linear amplitude on the whole small-step interval. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

lemma short (H : Valid p ℓ) (hh : 0 ≤ h) (hl : h ≤ 1) : rate p ℓ h=(1-h*p)^2 := by
  rcases hh.eq_or_lt with hx|hx
  · rw [← hx,rate,ite_eq_left le_rfl,zero_mul]
  by_cases h1 : Interior p ℓ
  · rw [rate_interior h1 hx,factor,ite_eq_left hl,mul_comm h p]
    exact congrArg (fun v => (1-v*h)^2) (param_p h1)
  rw [rate,ite_eq_right hx.not_ge,dite_eq_right h1,scRate,max_eq_left,mul_comm]
  linarith only [hl,mul_le_of_le_one_left hh H.hp']

lemma short_price (H : Valid p ℓ) (hp : p<1) (hh : 0<h) (hl : h≤1)
    (he : 0<e) (ht : e<1) :
    ∃ α, Lag α ∧ weighted p ℓ h α=(h*e)^2 ∧ price p ℓ h α=(1-h*(1-e)*p)^2 := by
  let r := 1-h*(1-e)*p
  have h1 : 0<1-h*p := sub_pos.mpr ((mul_le_of_le_one_left H.hp.le hl).trans_lt hp)
  have h2 : e<r := by
    unfold r
    linarith only [mul_pos (sub_pos.mpr ht) h1]
  have h3 := he.trans h2
  let a := h*e/r
  have h4 : a<h :=
    (div_lt_iff₀ h3).mpr (mul_lt_mul_of_pos_left h2 hh)
  have C : Lag a := ⟨div_pos (mul_pos hh he) h3,h4.trans_le hl⟩
  have h5 : adjusted a h ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h4.le) C.gap.le,(div_le_one C.gap).mpr (by linarith only [hl])⟩
  have h6 : a*r=h*e := div_mul_cancel₀ _ h3.ne'
  have hf : price p ℓ h a=r^2 := by
    rw [price,short (C.range H) h5.1 h5.2]
    congr 1
    apply mul_left_cancel₀ (C.den H.hp').ne'
    rw [mul_sub,mul_one,mul_left_comm _ (adjusted _ _),C.ident H.hp',
      ← mul_assoc _ _ p,C.shift]
    unfold r at h6 ⊢
    linear_combination p*h6
  refine ⟨a,C,?_,hf⟩
  rw [weighted,hf,← mul_pow,h6]

lemma small (H : Valid p ℓ) (hh : 0<h) (hl : h≤1) (he : 0<e) (ht : e<1) :
    Bound E p ℓ h e ((1-h*(1-e)*p)^2) ∧ Hits p ℓ h e ((1-h*(1-e)*p)^2) := by
  rcases H.hp'.eq_or_lt with hp|hp
  · have h1 : 1-h*(1-e)*p=amp h e := by
      rw [hp,amp,abs_of_pos hh,abs_of_nonneg (sub_nonneg.mpr hl)]
      ring
    rw [h1]
    exact ⟨radial_bound (.inr hp),radial_hit H he.le h⟩
  obtain ⟨a,C,hw,hf⟩ := short_price H hp hh hl he ht
  rw [← hf]
  exact ⟨price_upper C H hw,price_hits C H he.le hw⟩
end Relative
end PL01.Family
