import Papers.JettyPaths
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def Passage (a R z w h d : ℝ) :=
  ∃ I : Set ℝ,IsPreconnected I ∧ h∈I ∧ d∈I ∧ ∀ u∈I,covered a R z w u
namespace Passage
lemma line {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hp : ∀ u∈Icc 0 1,covered a R z w (f u)) : Passage a R z w (f 0) (f 1) := by
  refine ⟨_,isPreconnected_Icc.image f hc,mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one),
    mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one),?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hp _ ht
lemma flip (H : Passage a R z w h d) : Passage a R z w d h := by
  obtain ⟨I,h₀,h₁,h₂,h₃⟩ := H
  exact ⟨I,h₀,h₂,h₁,h₃⟩
lemma trans (H : Passage a R z w h d) (K : Passage a R z w d p) : Passage a R z w h p := by
  obtain ⟨I,h₀,h₁,h₂,h₃⟩ := H
  obtain ⟨J,k₀,k₁,k₂,k₃⟩ := K
  exact ⟨I∪J,h₀.union d h₂ k₁ k₀,Or.inl h₁,Or.inr k₂,
    fun u hu => Or.elim hu (h₃ u) (k₃ u)⟩
lemma close (H : Passage a R z w h d) (Dk : Docked a R z w d) (hw : w∈Icc 0 z)
    (M : Base a R r h 0 y z w T Y) : Bridge a R z w := by
  obtain ⟨I,h₀,h₁,h₂,h₃⟩ := H
  exact Dk.bridge hw M h₀ h₂ h₁ h₃
end Passage

end PL01.Family.TwoQuery.Pattern
