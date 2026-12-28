import Family.FirstBand
import Family.LastBand
/-! Envelope estimate through the degenerate upper PL endpoint. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Sector
variable {β ℓ r : ℝ}

/-- Scalar coefficients of the lower-curvature mode. -/
lemma balancing (hb : 1/2 < β) (ha : β < 1)
    (he : r*(2*β-1) = 1-β) (hc : β-ℓ ≤ r) (hℓ : ℓ ≤ 1) :
    ∃ s t : ℝ, (0 ≤ s ∧ s ≤ 1) ∧
      (r+1)*s=r+1-β ∧ (r+ℓ)*t=r-(β-ℓ) ∧
      r*(r-(r+1)*s^2)=(1-β)^2 ∧ (β-ℓ)^2 ≤ r*(r-(r+ℓ)*t^2) := by
  have h1 : 0 < r+ℓ := by linarith
  let t := (r-(β-ℓ))/(r+ℓ)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hc) h1.le
  have ht' : (r+ℓ)*t=r-(β-ℓ) := mul_div_cancel₀ _ h1.ne'
  refine ⟨2*(1-β),t,⟨by linarith,by linarith⟩,by linarith,ht',?_,?_⟩
  · linear_combination (1-2*β*r+3*r-β) * he
  · have hk : r*(r-(r+ℓ)*t^2)-(β-ℓ)^2=t*(1-ℓ)*(r+1-β+ℓ) := by
      linear_combination (-β+ℓ-r-r*t)*ht' + t*he
    exact sub_nonneg.mp (hk.ge.trans' (mul_nonneg
      (mul_nonneg ht (sub_nonneg.mpr hℓ)) (by linarith)))

set_option maxHeartbeats 800000 in
omit [CompleteSpace E] in
lemma balanced_vectors {P Q w : E} {s t v : ℝ}
    (hr : 0 < r) (hr' : 0 < r+ℓ) (hℓ : ℓ ≤ 1) (hβ : β < 1)
    (hc : 0 ≤ ⟪P,Q⟫)
    (hs : (r+1)*s=r+1-β) (ht : (r+ℓ)*t=r-(β-ℓ))
    (hs' : r*(r-(r+1)*s^2)=(1-β)^2) (ht' : (β-ℓ)^2 ≤ r*(r-(r+ℓ)*t^2))
    (hq : 2*s*⟪P,w-(P+Q)⟫+s*(2-s)*‖P‖^2 ≤ 2*v) :
    let m := (β-ℓ) • (P+Q)-(1-ℓ) • P
    ‖m‖^2 ≤ 2*r*(⟪m,w⟫+ℓ/2*‖w‖^2+(1-ℓ)*v+r*Split.sqdist (P+Q) w) := by
  have hz := mul_nonneg (mul_nonneg hr.le hr'.le) (sq_nonneg ‖w-(s • P + t • Q)‖)
  have hx := mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ.le) (sub_nonneg.mpr hℓ)) hc
  have hq' := mul_le_mul_of_nonneg_left hq (mul_nonneg hr.le (sub_nonneg.mpr hℓ))
  have h1 : (r+ℓ)*s = r+1-β-(1-ℓ)*s := by linarith only [hs]
  have h2 : r*(r-(r+ℓ)*s*t-(1-ℓ)*s)=(1-β)^2 := by
    linear_combination r*s*hs - r*s*ht + hs'
  dsimp only [Split.sqdist]
  simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,mul_pow, sq_abs,real_inner_comm P w,real_inner_comm Q w,
    real_inner_comm P Q] at hz hq' ⊢
  linarith only [hz,hx,hq',congrArg (fun a => r*a*⟪P,w⟫) h1,
    congrArg (fun a => r*a*⟪Q,w⟫) ht,congrArg (fun a => a*‖P‖^2) hs',
    congrArg (fun a => a*⟪P,Q⟫) h2,mul_le_mul_of_nonneg_right ht' (sq_nonneg ‖Q‖)]

omit [CompleteSpace E] in
lemma balanced (B : Sector E) (hb : 1/2 < β) (ha : β < 1)
    (he : r*(2*β-1) = 1-β) (hc : β-ℓ ≤ r) (hℓ : ℓ ≤ 1) (x w : E) :
    ‖B.slope ℓ β x‖^2 ≤ 2*r*(B.part ℓ β x w+r*Split.sqdist x w) := by
  obtain ⟨s,t,⟨hs,hu⟩,h1,h2,h3,h4⟩ := balancing hb ha he hc hℓ
  have hr : 0 < r := pos_of_mul_pos_left (he.symm ▸ sub_pos.mpr ha : 0 < r*(2*β-1))
    (by linarith)
  have hv : 0 ≤ ⟪B.g x,x-B.g x⟫ := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm]
    exact sub_nonneg.mpr (B.projection x)
  have hw := balanced_vectors (w := w) (v:=B.f w) hr (by linarith) hℓ ha hv h1 h2 h3 h4
    (by rw [add_sub_cancel]; exact B.tilted x w hs hu)
  rw [add_sub_cancel] at hw
  exact hw
end Sector

namespace Split
variable {A : Split E} {p ℓ β r : ℝ} {x y : E}

theorem Update.balanced_bound (h : A.Update β x y) (H : A.Data p ℓ)
    (hb : 1/2 < β) (ha : β < 1) (hℓ : ℓ ≤ 1)
    (he : r*(2*β-1) = 1-β) (hc : β-ℓ ≤ r) :
    A.F y ≤ (r/(r+p))^2*A.F x := by
  have hr : 0 < r := pos_of_mul_pos_left (he.symm ▸ sub_pos.mpr ha : 0 < r*(2*β-1))
    (by linarith)
  obtain ⟨w,hw,hu⟩ := H.envelope hr (by linarith) h.1
  obtain ⟨B,hy,hc'⟩ := H.coordinates hℓ h
  have hs := hy.trans (B.balanced hb ha he hc hℓ _ (w-y))
  have hd : sqdist (x-y) (w-y)=sqdist x w := by simp [sqdist]
  rw [hd] at hs
  have hu' : (r+p)*A.F y ≤ r*(A.F w + r*sqdist x w) := by
    rw [hc' w]
    linarith only [hs,mul_nonneg hr.le (h.reg_nonneg H hw)]
  have hp := H.hp
  have hk : 0 < r+p := by positivity
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu' hk.le,mul_le_mul_of_nonneg_left hu hr.le]

theorem Update.unit_middle (h : A.Update β x y) (H : A.Data 1 ℓ)
    (hb : 1/2 < β) (ha : β < 1) (hℓ : ℓ ≤ 1)
    (hc : (β-ℓ)*(2*β-1) ≤ 1-β) :
    A.F y ≤ ((1-β)/β)^2*A.F x := by
  have h2 : 0 < 2*β-1 := by linarith
  let r := (1-β)/(2*β-1)
  have hr : r*(2*β-1) = 1-β := div_mul_cancel₀ _ h2.ne'
  have hu := h.balanced_bound H hb ha hℓ hr ((le_div_iff₀ h2).mpr hc)
  have he : r/(r+1)=(1-β)/β := by
    rw [div_eq_div_iff (by unfold r; have := sub_pos.mpr ha; positivity) (by linarith)]
    linarith only [hr]
  rwa [he] at hu

end Split
#print axioms Split.Update.balanced_bound
#print axioms Split.Update.unit_middle
end PL01.Family.PG
