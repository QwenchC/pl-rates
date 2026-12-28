import Family.WStretch
/-! Read off a certified rate and global support without locating a transcendental root. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
variable {κ : Param} {P : ℝ}

lemma exact_compare (U : Exact.{0} p ℓ h u) (V : Exact.{0} p ℓ h v) : u ≤ v := by
  obtain ⟨G,x,pl,hg,hn,_,hx,hh⟩ := U.sharp
  have hv := V.upper G pl hg hn x 1
  rw [hh,pow_one,pow_one] at hv
  exact le_of_mul_le_mul_right hv hx

lemma pattern_cost (H : Interior p ℓ) (ha : Shift α)
    (A : Pattern (param (ha.inside H)) (adjusted α h-1) r) :
    price p ℓ h α=r^2 := by
  have hx := Pattern.exact_rate.{0} A
  rw [param_p,param_lower,add_sub_cancel] at hx
  have hy := exact_rate.{0} (ha.range H.valid) (adjusted α h)
  exact le_antisymm (exact_compare hy hx) (exact_compare hx hy)

lemma from_pattern (H : Interior p ℓ) (hh : 0≤h) (ht : 0≤t) (ha : Shift α)
    (A : Pattern (param (ha.inside H)) (adjusted α h-1) r) (hw : α*r=h*t) :
    Contact p ℓ h t r (cos A.sumAng) (energyAt (param H) A.z) := by
  obtain ⟨F,x,y,J⟩ := shifted_face H ha A
  rw [hw] at J
  have hp := pattern_cost H ha A
  have hb : weighted p ℓ h α=(h*t)^2 := by rw [weighted,hp,← mul_pow,hw]
  exact ⟨hh,ht,(ha.solves H.valid ht hb).trans hp,J.floor H.valid
    ⟨neg_one_le_cos _,cos_le_one _⟩⟩

/-- When z is nonzero the error displacement w must use the full margin.
    At z = 0 any smaller value gives a valid straight tail. -/
theorem read_card (H : Interior p ℓ) (A : Card (param H) z v P h) (hw : 0≤w)
    (hp : P+w ≤ ratio (param H) z v)
    (hf : z=0 ∨ P+w=ratio (param H) z v)
    (hr : r=(1-p)*ratio (param H) z v+p*(P+w)) (hs : (h-1)*r ≤ r-w) :
    Contact p ℓ h (w/h) r (cos (angle (param H) z v+arctan z)) (energyAt (param H) z) := by
  have hh := zero_lt_one.trans A.moves
  have h0 : P+w ≤ r := by
    linarith only [hr,mul_nonneg (sub_nonneg.mpr H.hp'.le) (sub_nonneg.mpr hp)]
  have ht : w<r := by linarith only [A.pos,h0]
  have hu := hw.trans_lt ht
  let α := w/r
  have ha : Shift α := ⟨div_nonneg hw hu.le,(div_lt_one hu).mpr ht⟩
  have hw' : α*r=w := div_mul_cancel₀ _ hu.ne'
  have hw'' : (1-α)*r=r-w := by rw [sub_mul,one_mul,hw']
  have hd : adjusted α h-1≤1 := by
    apply le_of_mul_le_mul_left _ ha.gap
    rw [ha.right_sub,mul_one]
    apply le_of_mul_le_mul_right _ hu
    rwa [hw'']
  have hp' : P ≤ (1-α)*r := by rw [hw''];linarith only [h0]
  have he' : ratio (param H) z v=r+(param H).a*((1-α)*r-P) := by
    rw [hw'']
    change _=r+p/(1-p)*_
    have : 0<1-p := sub_pos.mpr H.hp'
    field_simp
    linarith only [hr]
  have hf' : z*((1-α)*r-P)=0 := by
    rcases hf with h0|h0
    · rw [h0,zero_mul]
    rw [hw'',hr,← h0];ring
  let K := A.stretch H ha hd hp' he' hf'
  have hx := from_pattern H hh.le (div_nonneg hw hh.le) ha K (by rw [hw',mul_div_cancel₀ _ hh.ne'])
  change Contact p ℓ h (w/h) r
    (cos (angle (param (ha.inside H)) z v+arctan z)) (energyAt (param H) z) at hx
  rwa [ha.scaled_angle H] at hx

end Relative
end PL01.Family
