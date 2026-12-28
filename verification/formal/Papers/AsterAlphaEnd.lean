import Papers.AsterAlpha
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def headA (x y z k ρ s L u γ : ℝ) :=
  if s=0 then (tailA x y z k s L L u γ) else (pairA x y z k ρ s u γ)
namespace WestLaw
variable (N : WestLaw x y z k V ρ s L α R u γ)
include N

lemma start_pos (hs : 0< s) (i : Fin 3) : 0<(pairA x y z k ρ s u γ).along (1/z) i := by
  have hy := N.pos
  have hk := N.steep
  have hz := N.height
  have hl := N.span
  have hu := N.gain
  have hg := N.gamma
  have ht := N.last
  fin_cases i
  · change 0<u*γ*s*((1-x*k/y)/(1/z)+0)
    exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg (div_pos N.slope (by positivity)) le_rfl)
  · simp [pairA,Lens.along]
    positivity
  · simp [pairA,Lens.along]
    positivity
lemma join_match (hs : 0< s) : (pairA x y z k ρ s u γ).along s=(tailA x y z k s L α u γ).along L := by
  have hy := N.pos
  have hk := N.steep
  have hz := N.height
  have hl := N.span
  have hu := N.gain
  have hg := N.gamma
  have ht := N.last
  funext i
  fin_cases i <;> simp [Lens.along,pairA,tailA] <;> field_simp
  ring
lemma end_match : (tailA x y z k s L α u γ).along α=(endA x z s L α u γ) := by
  have hy := N.pos
  have hk := N.steep
  have hz := N.height
  have hl := N.span
  have hu := N.gain
  have hg := N.gamma
  have ht := N.last
  funext i
  fin_cases i <;> simp [Lens.along,tailA,endA,N.weight] <;> field_simp
  ring
lemma active (hs : 0< s) : Duo (pairA x y z k ρ s u γ) (tailA x y z k s L α u γ) (endA x z s L α u γ) := by
  refine ⟨N.tap hs,N.last_ready,N.joint,N.join_match hs,?_,by simp [pairA,Fin.sum_univ_succ],
    fun i => (N.start_pos hs i).le,fun i => (congrFun N.end_match i).le⟩
  change u*γ*s/s=u*γ*L/L
  rw [mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ N.span.ne']
lemma same (hs : s=0) : L=k := by
  apply (sq_eq_sq₀ N.span.le N.nn).mp
  rw [N.length,hs]
  ring
lemma first_zero (hs : s=0) : ∑ i,(tailA x y z k s L L u γ).Z i=L := by
  have hy := N.pos
  have hk := N.steep
  simp [tailA,Fin.sum_univ_succ,hs,N.same hs]
  field_simp
  linarith [N.cent]
lemma start_short (hs : s=0) (i : Fin 3) : 0≤(tailA x y z k s L L u γ).along L i := by
  have hy := N.pos
  have hk := N.steep
  have hz := N.height
  have hl := N.span
  have hu := N.gain
  have hg := N.gamma
  have ht := N.last
  fin_cases i
  · change 0≤u*γ*L*(1/L+-x*k/(y*L))
    rw [show 1/L+-x*k/(y*L)=(1-x*k/y)/L by ring]
    exact mul_nonneg (by positivity) (div_nonneg N.slope.le hl.le)
  · simp [tailA,Lens.along]
    positivity
  simp [tailA,Lens.along,hs]
lemma blank : (tailA x y z k s L L u γ).Ready := by
  refine ⟨⟨⟨one_pos,N.span.le,le_rfl⟩,N.span⟩,mul_pos (mul_pos N.gain N.gamma) N.span,
    N.last_ready.nn,N.last_ready.sum⟩
lemma duo : Duo (headA x y z k ρ s L u γ) (tailA x y z k s L α u γ) (endA x z s L α u γ) := by
  rw [headA]
  split
  next hs => exact ⟨N.blank,N.last_ready,rfl,rfl,rfl,N.first_zero hs,N.start_short hs,
    fun i => (congrFun N.end_match i).le⟩
  next hs => exact N.active (lt_of_le_of_ne N.head (Ne.symm hs))
end WestLaw

end PL01.Family.TwoQuery.Pattern
