import Family.XShort
/-! The exact one-step ratio for every real step and every nonnegative error. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

open scoped Classical in
def lag (p ℓ h e : ℝ) := if H : Valid p ℓ ∧ 1<h ∧ 0<e then
  (invert H.1 H.2.1 H.2.2).exists.choose else 0

theorem lag_spec (H : Valid p ℓ) (hh : 1<h) (he : 0<e) :
    Lag (lag p ℓ h e) ∧ weighted p ℓ h (lag p ℓ h e)=(h*e)^2 := by
  rw [lag,dite_eq_left (show Valid p ℓ ∧ 1<h ∧ 0<e from ⟨H,hh,he⟩)]
  exact (invert H hh he).exists.choose_spec

def factorSq (p ℓ h e : ℝ) :=
  if e=0 then rate p ℓ h else if 1 ≤ amp h e then (amp h e)^2
    else if h ≤ 1 then (1-h*(1-e)*p)^2 else price p ℓ h (lag p ℓ h e)

lemma stable_iff (he : 0 ≤ e) :
    amp h e < 1 ↔ 0<h ∧ h*(1+e)<2 ∧ e<1 := by
  unfold amp
  constructor
  · intro hx
    have h0 : 0<h := by
      linarith only [hx,le_abs_self (1-h),mul_nonneg (abs_nonneg h) he]
    rw [abs_of_pos h0] at hx
    refine ⟨h0,by linarith only [hx,neg_le_abs (1-h)],?_⟩
    exact lt_of_mul_lt_mul_left (by linarith only [hx,le_abs_self (1-h)] : h*e<h*1) h0.le
  · rintro ⟨h₁,h₂,h₃⟩
    rw [abs_of_pos h₁]
    rcases abs_choice (1-h) with hs|hs
    · linarith only [hs,mul_lt_mul_of_pos_left h₃ h₁]
    · linarith only [hs,h₂]

theorem sharp (H : Valid p ℓ) (he : 0 ≤ e) (h : ℝ) :
    Bound E p ℓ h e (factorSq p ℓ h e) ∧ Hits p ℓ h e (factorSq p ℓ h e) := by
  unfold factorSq
  rcases he.eq_or_lt with h0|h0
  · rw [← h0,ite_eq_left rfl]
    exact zero_step H h
  rw [ite_eq_right h0.ne']
  rcases le_or_gt 1 (amp h e) with h1|h1
  · rw [ite_eq_left h1]
    exact ⟨radial_bound (.inl h1),radial_hit H he h⟩
  rw [ite_eq_right h1.not_ge]
  rcases le_or_gt h 1 with h2|h2
  · rw [ite_eq_left h2]
    have hs := (stable_iff he).mp h1
    exact small H hs.1 h2 h0 hs.2.2
  rw [ite_eq_right h2.not_ge]
  obtain ⟨C,hw⟩ := lag_spec H h2 h0
  exact ⟨price_upper C H hw,price_hits C H he hw⟩

lemma unique (U : Bound Plane p ℓ h e r) (T : Hits p ℓ h e t) : t≤r := by
  obtain ⟨G,v,hp,hf,hn,_,hv,hg⟩ := T
  have h := U G hp hf hn _ _ (hg 0).1
  rw [(hg 0).2] at h
  exact le_of_mul_le_mul_right h hv

lemma price_eq (H : Valid p ℓ) (he : 0 ≤ e) (C : Lag α)
    (hb : weighted p ℓ h α=(h*e)^2) : factorSq p ℓ h e = price p ℓ h α :=
  le_antisymm (unique (price_upper C H hb) (sharp (E:=Plane) H he h).2)
    (unique (sharp H he h).1 (price_hits C H he hb))

end Relative
end PL01.Family
