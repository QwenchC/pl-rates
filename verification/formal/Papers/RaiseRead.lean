import Papers.FiniteRead
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Return
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Saturated
variable {q : ℝ} {o : E} {N : ℕ}

lemma order_prices (H : Valid p ℓ) (hp : p≤κ.p) (hl : κ.lower=ℓ) (hh : 0<h) :
    factor κ h ^ 2 ≤ rate p ℓ h := by
  obtain ⟨G,x,pl,hg,hn,_,hx,hw⟩ := (normalized_rate.{0} κ hh).sharp
  have hp' : PL G p := fun y => le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp zero_le_two) (hn y)) (pl y)
  have hl' : Strong G ℓ := by rw [← hl];exact hg
  have h0 := (exact_rate H h).upper G hp' hl' hn x 1
  rw [hw,pow_one,pow_one] at h0
  exact le_of_mul_le_mul_right h0 hx

theorem near_price (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (hh : h∈Ioo 1 (Direct.stop (param H) e)) (hc : c<factorSq p ℓ h e ^ N) :
    ∃ q>p, ∃ r, c<(r^2)^N ∧ DenseHit q ℓ h e r N := by
  let α := delay p ℓ e h
  have ha : Shift α := delay_shift H he he' hh.1.le
  let K := param (ha.inside H)
  let d := adjusted α h-1
  have hd : 0<d := sub_pos.mpr (ha.hgt hh.1)
  have hs : 1+d=adjusted α h := add_sub_cancel ..
  have hd' : d<boundary K := by
    have ht := (Direct.gap_eq H he he' hh.1).mp
      ((Direct.stop_iff _ he he' hh.1.le).mp hh.2)
    rw [familyAt_eq H ha] at ht
    exact ht
  have hp : factorSq p ℓ h e=rate (tilt α p) (tilt α ℓ) (1+d) := by
    rw [hs]
    exact ha.solves H.valid he (delay_works H he he' hh.1)
  have ht : factorSq p ℓ h e=factor K (1+d)^2 :=
    hp.trans (rate_interior (ha.inside H) (by linarith only [hd]))
  rw [ht] at hc
  obtain ⟨k,hp',hl,hk,hq⟩ := Raise.improve K hd hd' N hc
  obtain ⟨C⟩ := middle_pattern k hd hk
  have hx := (param_p (ha.inside H)).symm.trans_lt hp'
  have hy := hl.trans (param_lower (ha.inside H))
  obtain ⟨q,Hq,hq',hr⟩ := increase H ha hx
  have hu : factor k (1+d) ≤ amplitude p ℓ h e := by
    apply (sq_le_sq₀ C.rpos.le (amplitude_nn ..)).mp
    rw [sq_amplitude H.valid he,hp]
    exact order_prices (ha.range H.valid) hx.le hy (by linarith only [hd])
  have hw := (mul_le_mul_of_nonneg_left hu ha.nn).trans_eq (Direct.paid H he he' hh.1.le)
  exact ⟨q,hq',_,hq,finite_model C Hq ha hr hy (zero_lt_one.trans hh.1) hs hw N⟩

end Relative.Return
end PL01.Family
