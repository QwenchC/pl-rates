import Papers.ArcMotion
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Direct
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {κ : Param} {P : ℝ}

def bill (κ : Param) (z e v : ℝ) :=
    tangent κ z v + stepAt κ z v * e - ratio κ z v

lemma motion_order {f g : ℝ → ℝ} (hz : 0≤z)
    (D : ∀ x, Inside κ z x → HasDerivAt f (g x) x)
    (P : ∀ x, Inside κ z x → 0<g x) :
    StrictMonoOn f (Ioc z (root κ z)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun x hx => (D x ⟨hz,hx.1,hx.2⟩).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hy := interior_subset hx
  have A : Inside κ z x := ⟨hz,hy.1,hy.2⟩
  rw [(D x A).deriv]
  exact P x A

lemma step_mono (κ : Param) (hz : 0≤z) :
    StrictMonoOn (stepAt κ z) (Ioc z (root κ z)) :=
  motion_order hz (fun _ A => A.motion) (fun _ A => A.step_move)

lemma tangent_mono (κ : Param) (hz : 0≤z) :
    StrictMonoOn (tangent κ z) (Ioc z (root κ z)) :=
  motion_order hz (fun _ A => A.projection) (fun _ A => A.proj_move)

lemma bill_mono (κ : Param) (hz : 0≤z) (he : 0≤e) :
    StrictMonoOn (bill κ z e) (Ioc z (root κ z)) := by
  have A : StrictMonoOn (fun v => -ratio κ z v) (Ioc z (root κ z)) := by
    refine motion_order hz (fun x _ => (ratio_der κ z x).neg) ?_
    intro x hx
    rw [neg_mul,neg_neg]
    exact mul_pos (ratio_pos ..) (div_pos hx.pos
      (add_pos_of_pos_of_nonneg κ.bpos (sq_nonneg x)))
  intro u hu v hv huv
  have h1 := tangent_mono κ hz hu hv huv
  have h2 := mul_le_mul_of_nonneg_right (step_mono κ hz hu hv huv).le he
  have h3 := A hu hv huv
  unfold bill
  linarith only [h1,h2,h3]

lemma gap_eq (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1<h) :
    test (param H) h e<1 ↔ offset p ℓ e h<boundary (familyAt H e h) := by
  have C := delay_shift H he he' hh.le
  have hb := delay_works H he he' hh
  have ht := C.hgt hh
  rw [familyAt_eq H C,offset]
  constructor
  · intro hu
    by_contra! hn
    have hg := C.exact_bench H.valid hh he hb
      (gap_other (C.inside H) (zero_lt_one.trans ht) (.inr (by linarith only [hn]))).symm
    exact (boundary_low H hh he hu).ne hg.symm
  intro hu
  exact ((strict_iff H (zero_lt_one.trans hh).le he he'.le).mp
    (C.strict_bench H.valid hh he hb
      (strict_gap (C.inside H) ht (by linarith only [hu])))).2

end Relative.Direct
end PL01.Family
