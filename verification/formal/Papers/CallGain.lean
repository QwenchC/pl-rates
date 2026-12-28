import Papers.Coordinate
/-! Paper V §8. Half the gain at an explicit nonzero radius and the full gain for
any minimax value allowing uniform d-point randomization. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative.OneQuery
open Module
variable {p ℓ e h α R r τ m b t : ℝ} {F : Smooth E} {x y g v u w z : E}

variable {d : ℕ} {U : OrthonormalBasis (Fin d) ℝ E} {W : Fin d → E}


def options (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p ℓ e : ℝ) (d : ℕ) : Set ℝ :=
  {R | ∃ (query : Fin d → E) (out : Fin d → ℝ → E → E),
    ∀ (F : Smooth E), Admissible F p ℓ → F.f 0=1 →
    ∀ V : Fin d → E, (∀ i,‖V i-F.g (query i)‖ ≤ e*‖F.g (query i)‖) →
      (∑ i,F.f (out i (F.f (query i)) (V i)))/(d:ℝ) ≤ R}

lemma permitted (H : Valid p ℓ) (hp : p<1) (he : 0<e) (he' : e<1)
    (B : Best p ℓ e h) (hd : 0<d) (U : OrthonormalBasis (Fin d) ℝ E) (ht : 0<τ) :
    factorSq p ℓ h e-bonus p ℓ h e/(d:ℝ)+cost p ℓ h e τ ∈ options E p ℓ e d :=
  ⟨fun i => τ • U i,fun i => output h τ (U i),
    fun _ A hf V hv => coordinate H (long H hp he.le he' B) he hd U ht A hf V hv⟩

def radius (p ℓ h e : ℝ) (d : ℕ) :=
  bonus p ℓ h e/(6*(d:ℝ)*h*(3/2+e))

theorem half_gain (H : Valid p ℓ) (hp : p<1) (he : 0<e) (he' : e<1)
    (B : Best p ℓ e h) (hd : 0<d) (U : OrthonormalBasis (Fin d) ℝ E) :
    let τ := radius p ℓ h e d
    0<τ ∧ ∀ (F : Smooth E), Admissible F p ℓ → F.f 0=1 →
      ∀ V : Fin d → E, (∀ i,‖V i-F.g (τ • U i)‖ ≤ e*‖F.g (τ • U i)‖) →
      (∑ i,F.f (output h τ (U i) (F.f (τ • U i)) (V i)))/(d:ℝ) ≤
        factorSq p ℓ h e-bonus p ℓ h e/(2*d) := by
  intro τ
  obtain ⟨hb,hb',hq⟩ := bonus_size H hp he he' B
  have hh := B.1
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht : 0<τ := by unfold τ radius;positivity
  refine ⟨ht,?_⟩
  intro F A hf V hv
  apply (coordinate H (long H hp he.le he' B) he hd U ht A hf V hv).trans
  let v := h*((3/2+e)*τ)
  have h₁ : v=bonus p ℓ h e/(6*d) := by unfold v τ radius;field_simp
  have h₂ : 0<v := by rw [h₁];positivity
  have h₃ : v≤1 := by rw [h₁,div_le_iff₀ (by positivity)];linarith
  have h₄ : √(2*factorSq p ℓ h e) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨zero_le_two,by linarith⟩
  have e1 : bonus p ℓ h e/(d:ℝ)=6*v := by rw [h₁];field_simp
  have e2 : bonus p ℓ h e/(2*d)=3*v := by rw [h₁];field_simp;norm_num
  rw [e1,e2,cost]
  change _+(√(2*factorSq p ℓ h e)*v+v^2/2) ≤ _
  nlinarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ h₂.le]

theorem full_gain (H : Valid p ℓ) (hp : p<1) (he : 0<e) (he' : e<1)
    (B : Best p ℓ e h) (hd : 0<d) (U : OrthonormalBasis (Fin d) ℝ E)
    (hR : R ∈ lowerBounds (options E p ℓ e d)) :
    p*h*e*(√(factorSq p ℓ h e)-h*e)/(d:ℝ) ≤ factorSq p ℓ h e-R := by
  let f := fun τ => factorSq p ℓ h e-bonus p ℓ h e/(d:ℝ)+cost p ℓ h e τ
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (show Continuous f by unfold f cost;fun_prop).continuousWithinAt
  have hx : R ≤ f 0 := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ h =>
    hR (permitted H hp he he' B hd U h))
  simp only [f,cost,mul_zero,zero_pow (by decide : 2≠0),zero_div,add_zero,bonus] at hx
  linarith only [hx]

end Relative.OneQuery
end PL01.Family
