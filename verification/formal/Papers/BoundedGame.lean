import Papers.PlayMeas
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}


def cut (e : ℝ) := min e 1

lemma cut_nonneg (he : 0≤e) : 0≤cut e := le_min he zero_le_one
lemma cut_le (e : ℝ) : cut e≤1 := min_le_right _ _
lemma cut_self (e : ℝ) : cut e≤e := min_le_left _ _

section
omit [BorelSpace E]

lemma trivial_bound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (n : ℕ) (p ℓ e : ℝ) :
    1 ∈ bounds E n p ℓ e := by
  refine ⟨zero_le_one,Unit,inferInstance,Measure.dirac (),waitQuery E n,inferInstance,?_⟩
  intro F _ h0 B m R _ b
  simp [risk,wait_play,h0]

lemma min_le (h : r ∈ bounds E n p ℓ e) :
    minimax E n p ℓ e ≤ r := csInf_le ⟨0,fun _ h => h.1⟩ h

lemma below (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (n : ℕ) (p ℓ e : ℝ)
    (h : ∀ t ∈ bounds E n p ℓ e, r ≤ t) :
    r ≤ minimax E n p ℓ e := le_csInf ⟨1,trivial_bound _ _ _ _ _⟩ h

lemma nonneg (d n : ℕ) (p ℓ e : ℝ) : 0≤WN d n p ℓ e := below _ _ _ _ _ (fun _ h => h.1)

lemma at_most_one (d n : ℕ) (p ℓ e : ℝ) : WN d n p ℓ e ≤ 1 := min_le (trivial_bound _ _ _ _ _)
end

variable {F : Smooth E} {x y v : E} {R : B × E → E × B}

omit [BorelSpace E] [MeasurableSpace E] in
lemma unit_energy (H : Admissible F 1 ℓ) (x : E) : ‖F.g x‖^2=2*F.f x := by
  have h := H.pl x
  exact le_antisymm (F.descent H.nn _) (by linarith only [h])

omit [BorelSpace E] [MeasurableSpace E] in
lemma unit_loss (H : Admissible F 1 ℓ) (x v : E) :
    F.f (x-v) ≤ ‖v-F.g x‖^2/2 := by
  have h := (abs_le.mp (F.quadratic x (-v))).2
  rw [← sub_eq_add_neg,inner_neg_right,norm_neg] at h
  rw [norm_sub_sq_real,real_inner_comm,unit_energy H]
  linarith only [h]

omit [BorelSpace E] [MeasurableSpace E] in
lemma unit_zero (H : Admissible F 1 ℓ) (v : E) :
    F.f (-v) ≤ ‖v-F.g 0‖^2/2 := by simpa using unit_loss H 0 v

def advance (e : ℝ) (x v : E) := if e≤1 then x-v else x

lemma advance_meas (e : ℝ) {x v : A → E} (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun a => advance e (x a) (v a)) := by
  unfold advance
  split <;> first | exact hx.sub hv | exact hx

omit [BorelSpace E] [MeasurableSpace E] in
lemma advance_le (H : Admissible F 1 ℓ) (hv : ‖v-F.g x‖ ≤ e*‖F.g x‖) :
    F.f (advance e x v) ≤ cut e ^2*F.f x := by
  unfold cut advance
  split
  next he =>
    rw [min_eq_left he]
    have h := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [mul_pow,unit_energy H] at h
    linarith only [h,unit_loss H x v]
  next he =>
    rw [min_eq_right (le_of_not_ge he),one_pow,one_mul]

end PL01.Family.Relative.OneQuery.Haar.Many
