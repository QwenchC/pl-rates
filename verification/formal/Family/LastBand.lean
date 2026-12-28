import Family.JointCone
/-! Sharp high-curvature band, including the noncontractive regime. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Split
variable {A : Split E} {p ℓ β r : ℝ} {x y z : E}

lemma upper (A : Split E) (β : ℝ) (x y z : E) : A.F z ≤ A.F x + β*⟪x-y,z-x⟫ + ‖z-x‖^2/2 +
      A.reg β x y z-A.reg β x y x := by
  have hz' := (le_abs_self _).trans (A.f.quadratic x (z-x))
  rw [add_sub_cancel] at hz'
  unfold F reg
  rw [show z-y=z-x+(x-y) by abel,inner_add_right,inner_sub_left (𝕜:=ℝ) (β • (x-y)),real_inner_smul_left]
  linarith only [hz']

theorem Update.noPL (h : A.Update β x y) (hc : ConvexOn ℝ A.D A.r)
    (hnn : ∀ u ∈ A.D, 0 ≤ A.F u)
    (hβ : 0 < β) (hb : β ≤ 1/2) :
    A.F y ≤ ((1-β)/β)^2*A.F x := by
  let e := y+(1-β) • (x-y)
  have he : e ∈ A.D := by
    rw [show e=(1-β) • x+β • y by unfold e;module]
    exact hc.1 h.1 h.2.1 (by linarith) hβ.le (sub_add_cancel _ _)
  have hh : A.reg β x y e ≤ (1-β)*A.reg β x y x := by
    have l := hc.2 h.1 h.2.1 (show 0 ≤ 1-β by linarith) hβ.le (sub_add_cancel _ _)
    rw [show (1-β) • x+β • y = e by unfold e;module,smul_eq_mul,smul_eq_mul] at l
    unfold reg
    rw [show e-y=(1-β) • (x-y) by unfold e;abel,real_inner_smul_right]
    linarith only [l]
  have g : 0 ≤ A.reg β x y x := by
    unfold reg
    linarith only [h.sub hc x h.1]
  have hn := (hnn _ he).trans (upper A β x y e)
  rw [show e-x = -(β • (x-y)) by unfold e;module,inner_neg_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_pos hβ] at hn
  have hm : β^2*‖x-y‖^2/2 ≤ A.F x := by
    linarith only [hh,hn,mul_nonneg hβ.le g]
  have yy := upper A β x y y
  rw [← neg_sub x y,inner_neg_right,real_inner_self_eq_norm_sq,norm_neg,
    show A.reg β x y y = 0 by simp [reg]] at yy
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 1-2*β by linarith),
    mul_le_mul_of_nonneg_left yy (sq_nonneg β),mul_nonneg (sq_nonneg β) g]

theorem Update.last_band (h : A.Update β x y) (H : A.Data p ℓ)
    (hβ : 0 < β) (hℓ : ℓ ≤ 1) (hb : β < 1)
    (hh : β ≤ 1/2 ∨ (2*β-1)*(β-ℓ-ℓ*(1-β)) ≤ 2*p*(1-β)^2) :
    A.F y ≤ ((1-β)/β)^2*A.F x := by
  rcases le_or_gt β (1/2) with h0|h0
  · exact h.noPL H.cvx H.nn hβ h0
  have hp := H.hp
  have ht := hh.resolve_left (not_le.mpr h0)
  let a := 1-β
  have ha : 0 < a := sub_pos.mpr hb
  have ha' : a < 1 := by unfold a;linarith
  have h1 : 0 < 2*β-1 := by linarith
  let r := p*a/(2*β-1)
  have hr : 0 < r := by unfold r; positivity
  have hk : β-ℓ-ℓ*a ≤ 2*a*r := by
    unfold r
    rw [← mul_div_assoc,le_div_iff₀ h1]
    unfold a
    linarith only [ht]
  have hs : 0 < ℓ+r := by
    rcases le_or_gt 0 ℓ with k|k
    · positivity
    by_contra! hy
    linarith only [k,hβ,hk,mul_nonpos_of_nonneg_of_nonpos ha.le hy,mul_nonpos_of_nonpos_of_nonneg k.le (sub_nonneg.mpr ha'.le)]
  obtain ⟨he,hh'⟩ := h.reg_segment H ha.le ha'.le
  obtain ⟨w,hw,hu⟩ := H.envelope hr hs he
  have hu' : β*A.aux (y+a • (x-y)) r w ≤ a*A.F (y+a • (x-y)) := by
    have he' : a*(r+p)=β*r := by
      have eq : r*(2*β-1)=p*a := div_mul_cancel₀ _ h1.ne'
      unfold a at eq ⊢
      linarith only [eq]
    apply le_of_mul_le_mul_left _ hr
    unfold aux
    linarith only [mul_le_mul_of_nonneg_left hu ha.le,
      congrArg (fun t : ℝ => t*(A.F w+r*sqdist (y+a • (x-y)) w)) he']
  obtain ⟨B,_,hc⟩ := H.coordinates hℓ h
  have hm := B.last (x-y) (w-y) hℓ ha ha' (by unfold a;ring) hk
  have ha1 : β=1-a := by unfold a;ring
  have hn : β^2*A.F y ≤ a^2*A.F x := by
    unfold aux at hu'
    rw [hc w,hc (y+a • (x-y)),add_sub_cancel_left] at hu'
    rw [hc x]
    rw [show sqdist (y+a • (x-y)) w=sqdist (a • (x-y)) (w-y) by
      unfold sqdist;rw [sub_add_eq_sub_sub]] at hu'
    linarith only [hu',hm,mul_nonneg hβ.le (h.reg_nonneg H hw),
      mul_le_mul_of_nonneg_left hh' ha.le,
      congrArg (fun t : ℝ => t*A.F y) (show β-a=β^2-a^2 by rw [ha1];ring)]
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold a at hn
  linarith only [hn]

end Split
#print axioms Split.Update.noPL
#print axioms Split.Update.last_band
end PL01.Family.PG
