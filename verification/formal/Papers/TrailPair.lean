import Papers.TrailOffer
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

variable {x y s c J : ℝ} {T : Set ℝ} {r₀ : ℝ → Bid} {Z : Set E} {L : Set (E × ℝ)}

open Oracle Module
variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
lemma tilted {P : Submodule ℝ E} (h : finrank ℝ P < finrank ℝ E) (ha : A ∈ P)
    (aa : ⟪A,A⟫=x) (hx : 0<x) (hd : 0<x*y-s^2) :
    ∃ B : E, ⟪B,B⟫=y ∧ ⟪A,B⟫=s ∧ ∀ u ∈ P, ⟪u,A⟫=0 → ⟪u,B⟫=0 := by
  obtain ⟨e,he,hp⟩ := axis P h (div_pos hd hx)
  refine ⟨(s/x) • A+e,?_,?_,?_⟩
  · simp only [inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
      he,aa,real_inner_comm A e,hp _ ha]
    field_simp
    ring
  · rw [inner_add_right,real_inner_smul_right,aa,hp _ ha,add_zero,div_mul_cancel₀ _ hx.ne']
  · intro u hu hv
    simp [inner_add_right,real_inner_smul_right,hv,hp _ hu]

def lineCoord (δ x : ℝ) (A y : E) := ⟪y,A⟫/(δ*x)
def remainder (δ x : ℝ) (A y : E) := y-δ • lineCoord δ x A y • A

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma project {P : Submodule ℝ E} (h : A ∈ P) (hY : Y ∈ P)
    (aa : ⟪A,A⟫=x) (hd : 0<δ) (hx : 0<x) :
    remainder δ x A Y ∈ P ∧ ⟪remainder δ x A Y,A⟫=0 := by
  refine ⟨P.sub_mem hY (P.smul_mem _ (P.smul_mem _ h)),?_⟩
  rw [remainder,inner_sub_left,real_inner_smul_left,real_inner_smul_left,aa,lineCoord]
  field_simp
  ring

end Coin.Trails
end PL01.Family
