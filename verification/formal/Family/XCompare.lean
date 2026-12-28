import Family.XEffective
/-! The two scalar quadratic benchmark amplitudes. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

namespace Shift
variable (C : Shift α) (H : Valid p ℓ) (hh : 1<h) (he : 0 ≤ e)
  (hb : weighted p ℓ h α=(h*e)^2)
include C H hh he hb

def aux (p h α : ℝ) := max (1-tilt α p*adjusted α h) (adjusted α h-1)

omit H he hb in
lemma aux_pos : 0 < aux p h α := by
  exact (sub_pos.mpr (C.hgt hh)).trans_le (le_max_right _ _)

omit H in
lemma amplitude (hr : 0 ≤ r) (hv : price p ℓ h α=r^2) : α*r=h*e := by
  rw [weighted,hv,← mul_pow] at hb
  exact (sq_eq_sq₀ (mul_nonneg C.nn hr) (mul_nonneg (zero_lt_one.trans hh).le he)).mp hb

lemma exact_bench (hg : price p ℓ h α=scRate (tilt α p) (adjusted α h)) :
    factorSq p ℓ h e=(bench p h e)^2 := by
  let r := aux p h α
  have h0 : 0<r := C.aux_pos hh
  have hx := C.amplitude hh he hb h0.le hg
  have h1 : left p h e≤r := by
    have hy : 1-tilt α p*adjusted α h≤r := le_max_left _ _
    have hz := mul_le_mul_of_nonneg_left hy (C.den H.hp').le
    rw [C.left_sub H.hp'] at hz
    unfold left
    linarith only [hz,congrArg (· *p) hx]
  have h2 : right h e≤r := by
    have hy : adjusted α h-1≤r := le_max_right _ _
    have hz := mul_le_mul_of_nonneg_left hy C.gap.le
    rw [C.right_sub] at hz
    unfold right
    linarith only [hz,hx]
  have heq : bench p h e=r := by
    apply le_antisymm (max_le h1 h2)
    rcases max_choice (1-tilt α p*adjusted α h) (adjusted α h-1) with h3|h3
    · apply le_trans _ (le_max_left _ _)
      change r=_ at h3
      have hz := C.left_sub (h:=h) H.hp'
      rw [← h3] at hz
      unfold left
      linarith only [hz,congrArg (· *p) hx]
    · apply le_trans _ (le_max_right _ _)
      change r=_ at h3
      have hz := C.right_sub (h:=h)
      rw [← h3] at hz
      unfold right
      linarith only [hz,hx]
  rw [C.solves H he hb,hg,heq]
  rfl

lemma strict_bench (hg : scRate (tilt α p) (adjusted α h)<price p ℓ h α) :
    (bench p h e)^2<factorSq p ℓ h e := by
  let r := √(price p ℓ h α)
  have hr : 0≤r := sqrt_nonneg _
  have hv : price p ℓ h α=r^2 := (sq_sqrt ((sq_nonneg _).trans hg.le)).symm
  have ht := C.amplitude hh he hb hr hv
  rw [hv] at hg
  have h0 : aux p h α<r := (sq_lt_sq₀ (C.aux_pos hh).le hr).mp hg
  rw [C.solves H he hb,hv]
  apply (sq_lt_sq₀ ((right_pos hh he).le.trans (le_max_right _ _)) hr).mpr
  refine max_lt ?_ ?_
  · have hx := mul_lt_mul_of_pos_left ((le_max_left _ _).trans_lt h0) (C.den H.hp')
    rw [C.left_sub H.hp'] at hx
    unfold left
    linarith only [hx,congrArg (· *p) ht]
  · have hx := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt h0) C.gap
    rw [C.right_sub] at hx
    unfold right
    linarith only [hx,ht]

end Shift
end Relative
end PL01.Family
