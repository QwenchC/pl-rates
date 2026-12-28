import Family.XRoot
/-! Relative steps, arbitrary adversarial readings and the one-step upper bound. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

def Step (g : E → E) (h e : ℝ) (x y : E) :=
  ‖y-(x-h • g x)‖ ≤ |h| *e*‖g x‖

omit [CompleteSpace E] in
lemma step_iff (g : E → E) (he : 0 ≤ e) :
    Step g h e x y ↔ ∃ v, ‖v-g x‖ ≤ e*‖g x‖ ∧ y=x-h • v := by
  unfold Step
  constructor
  · intro ht
    by_cases hz : h=0
    · simp [hz,sub_eq_zero] at ht
      exact ⟨g x,by rw [sub_self,norm_zero];positivity,by simp [hz,ht]⟩
    let v := h⁻¹ • (x-y)
    have hv : h • v=x-y := smul_inv_smul₀ hz _
    have hh : y=x-h • v := by rw [hv,sub_sub_cancel]
    rw [hh,show x-h • v-(x-h • g x)=-(h • (v-g x)) by module,
      norm_neg,norm_smul,Real.norm_eq_abs,mul_assoc] at ht
    exact ⟨v,le_of_mul_le_mul_left ht (abs_pos.mpr hz),hh⟩
  · rintro ⟨v,hv,rfl⟩
    rw [show x-h • v-(x-h • g x)=-(h • (v-g x)) by module,
      norm_neg,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

def Hits (p ℓ h e r : ℝ) :=
  ∃ (G : Smooth Plane) (v : ℕ → Plane),
    PL G p ∧ Strong G ℓ ∧ (∀ u, 0 ≤ G.f u) ∧ (∃ u, G.f u=0) ∧ 0 < G.f (v 0) ∧
    ∀ i, Step G.g h e (v i) (v (i+1)) ∧ G.f (v (i+1))=r*G.f (v i)

def Bound (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p ℓ h e r : ℝ) :=
  ∀ (F : Smooth E), PL F p → Strong F ℓ → (∀ u, 0 ≤ F.f u) →
    ∀ x y, Step F.g h e x y → F.f y ≤ r*F.f x

lemma price_upper (C : Lag α) (H : Valid p ℓ)
    (hb : weighted p ℓ h α=(h*e)^2) : Bound E p ℓ h e (price p ℓ h α) := by
  intro F hp hg hn x y hxy
  obtain ⟨J⟩ := Inverse.exists_inv F C.pos C.lt
  apply (J.upper (x-h • F.g x) y).trans
  have hu := price_bound C H J hp hg hn x h
  have hs := pow_le_pow_left₀ (norm_nonneg _) hxy 2
  rw [mul_pow,mul_pow,sq_abs,← mul_pow,← hb,weighted] at hs
  refine (add_le_add hu (div_le_div_of_nonneg_right hs (by linarith only [C.pos]))).trans ?_
  have ha := C.pos
  unfold budget
  apply le_of_eq
  field_simp
  ring

lemma zero_step (H : Valid p ℓ) (h : ℝ) :
    Bound E p ℓ h 0 (rate p ℓ h) ∧ Hits p ℓ h 0 (rate p ℓ h) := by
  constructor
  · intro F hp hg hn x y hxy
    have ht := (exact_rate H h).upper F hp hg hn x 1
    simp [Step,sub_eq_zero] at hxy
    simpa only [hxy,Function.iterate_one,pow_one,step] using ht
  · obtain ⟨G,v,hp,hg,hn,ho,hv,hd⟩ := equal_path H h
    refine ⟨G,v,hp,hg,hn,ho,hv,fun i => ⟨?_,(hd i).2.1⟩⟩
    simp [Step,(hd i).1,step]

end Relative
end PL01.Family
