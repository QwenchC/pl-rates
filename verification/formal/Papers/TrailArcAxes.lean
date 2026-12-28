import Papers.TrailArcRun
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc
open Seeds
variable {q : Data} {s u y i j b x k : ℝ}
variable {Z : Set E}

open Module Oracle Submodule
variable [FiniteDimensional ℝ E]
def leftover (P : Submodule ℝ E) (A : E) := {z | z ∈ P ∧ ⟪z,A⟫=0}

theorem extend_axes (h : q.Good) (P : Submodule ℝ E)
    (hi : A ∈ P) (ha : ⟪A,A⟫=q.x) (hd : finrank ℝ P+3 ≤ finrank ℝ E) :
    ∃ f : Frame (leftover P A) q, f.A=A ∧
      (∀ z ∈ P, ⟪z,f.B⟫=0) ∧ (∀ z ∈ P, ⟪z,f.C⟫=0) ∧ (∀ z ∈ P, ⟪z,f.D⟫=0) := by
  obtain ⟨B,hb,hb'⟩ := axis P (by omega) h.m
  obtain ⟨P₁,h₁,b₁,d₁⟩ := enlarge P B
  obtain ⟨C,hc,hc'⟩ := axis P₁ (by omega) h.x
  obtain ⟨P₂,h₂,c₂,d₂⟩ := enlarge P₁ C
  obtain ⟨D,he,he'⟩ := axis P₂ (by omega) h.kp
  have hx : Axes (leftover P A) A B C q.x q.m :=
    ⟨⟨ha,hb,hb' _ hi,hc,hc' _ (h₁ hi),hc' _ b₁,
      fun _ hz => hz.2,fun z hz => hb' z hz.1,fun z hz => hc' z (h₁ hz.1)⟩,h.x,h.m⟩
  exact ⟨⟨A,B,C,D,h,hx,he' _ (h₂ (h₁ hi)),he' _ (h₂ b₁),he' _ c₂,he,
    fun z hz => he' z (h₂ (h₁ hz.1))⟩,rfl,hb',fun z hz => hc' z (h₁ hz),
    fun z hz => he' z (h₂ (h₁ hz))⟩

theorem dimension_four (h : Fund q δ) (hd : 4 ≤ finrank ℝ E) :
    ∃ F : Smooth E, Model (δ^2) F ∧ F.f 0=1 ∧
      ∀ l i j : ℝ, 1-δ^2*q.cost ≤ F.f ((-i) • F.g 0+(-j) • F.g ((-l) • F.g 0)) := by
  obtain ⟨A,ha,_⟩ := axis (⊥ : Submodule ℝ E) (by simp;omega) h.h.x
  obtain ⟨f,_⟩ := extend_axes h.h (ℝ ∙ A) (mem_span_singleton_self _) ha
    (by have := one_dim A;omega)
  exact f.resistant h ⟨Submodule.zero_mem _,inner_zero_left _⟩

end Arc

end Coin.Trails
end PL01.Family
