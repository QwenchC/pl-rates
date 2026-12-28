import Papers.AsterBeta
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}
namespace EastLaw
variable (N : EastLaw x y z k V b o w τ t l β r u γ e)
include N

lemma unit_x : x<1 := N.diff.trans (by nlinarith [N.side,N.unit])
lemma hτ : 0<τ := N.tap.trans N.before
lemma tilt : 0<o-x*τ := by
  apply pos_of_mul_pos_left _ N.front.le
  have he : o^2-x*τ*o=1-x := by
    linear_combination (norm:=ring) N.norm - x*N.angle
  linarith [N.unit_x]
lemma clean : ∑ i,(pairB x b z o w τ t u γ).Z i=(pairB x b z o w τ t u γ).h := by
  have ho := N.front
  have hb := N.side
  have he := N.angle
  simp [Fin.sum_univ_succ,pairB]
  field_simp at he ⊢
  linarith
lemma start_pos (i : Fin 3) : 0<(pairB x b z o w τ t u γ).along τ i := by
  have hb := N.side
  have ht := N.tap
  have hl := N.span
  have ho := N.front
  have hz := N.height
  have hu := N.gain
  have hg := N.gamma
  have hτ := N.hτ
  fin_cases i
  · simp [pairB,Lens.along]
    positivity
  · change 0<u*γ*t*(1/b^2/τ+-x/(b^2*o))
    apply mul_pos (by positivity)
    field_simp
    linarith [N.tilt]
  · simp [pairB,Lens.along]
    positivity
lemma jointB : (pairB x b z o w τ t u γ).along t=(tailB x b z o t l β u γ).along l := by
  have hb := N.side
  have ht := N.tap
  have hl := N.span
  have ho := N.front
  have hz := N.height
  have hu := N.gain
  have hg := N.gamma
  funext i
  fin_cases i <;> simp [Lens.along,pairB,tailB] <;> field_simp

lemma before₀ : (tailB x b z o t l β u γ).along β 0=u*x := by
  have ho := N.front
  have hl := N.span
  simp [tailB,Lens.along]
  field_simp
  linear_combination (norm:=ring) u*N.mass

lemma before₁ : (tailB x b z o t l β u γ).along β 1=u*γ*(l/β-x*t/o)/b^2 := by
  have hb := N.side
  have ht := N.tap
  have hl := N.span
  have ho := N.front
  have hz := N.height
  have hu := N.gain
  have hg := N.gamma
  have hβ := N.last
  simp [tailB,Lens.along]
  field_simp
  ring
lemma before₂ : (tailB x b z o t l β u γ).along β 2=u*(γ/z^2) := by
  have hl := N.span
  have hz := N.height
  simp [tailB,Lens.along]
  field_simp
lemma final_le (i : Fin 3) : (tailB x b z o t l β u γ).along β i≤(endB x b z o t l β u γ e) i := by
  fin_cases i
  · exact N.before₀.le
  · exact N.before₁.le
  · exact N.before₂.le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right N.atom) N.gain.le)

lemma duo : Duo (pairB x b z o w τ t u γ) (tailB x b z o t l β u γ) (endB x b z o t l β u γ e) := by
  refine ⟨N.pair_ready,N.tail_ready,N.switch,N.jointB,?_,N.clean,
    fun i => (N.start_pos i).le,N.final_le⟩
  change u*γ*t/t=u*γ*l/l
  rw [mul_div_cancel_right₀ _ N.tap.ne',mul_div_cancel_right₀ _ N.span.ne']
end EastLaw

end PL01.Family.TwoQuery.Pattern
