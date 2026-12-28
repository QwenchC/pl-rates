import Papers.Resisting
/-! Three dimensions suffice when queries and outputs obey the gradient-span rule. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace TwoQuery
open Oracle Module Submodule
variable {p H k Q : ℝ}

def SpanRule (M : Alg E) : Prop :=
  M [] = 0 ∧ (∀ r v, ∃ s : ℝ, M [(r,v)] = s • v) ∧
  ∀ r v t w, ∃ a b : ℝ, M [(r,v),(t,w)] = a • v + b • w

theorem Covered.three [FiniteDimensional ℝ E] (C : Covered p H k Q)
    (M : Alg E) (sp : SpanRule M) (hd : 3 ≤ finrank ℝ E) :
    ∃ G : Smooth E, Lift.convexPL p G ∧ G.f 0=H ∧ Q*H ≤ G.f (query G M 2) := by
  obtain ⟨J⟩ := Lift.frame (D:=Space) (E:=E) (by simpa [Space] using hd)
  obtain ⟨s,hs⟩ := sp.2.1 H (k • J (ax 0))
  obtain ⟨F,a,b,hf,hi,hg,hg',hq⟩ := C (s*k)
  refine answer M J F hf hi hg hg' hq ?_ ?_ ?_
  · rw [sp.1,map_zero]
  · rw [hs,map_smul,map_smul,Lift.back,smul_smul]
  · obtain ⟨l,m,hm⟩ := sp.2.2 H (k • J (ax 0)) (F.f ((s*k) • ax 0))
      (a • J (ax 0) + b • J (ax 1))
    have hr := orthonormal_iff_ite.mp ax.orthonormal
    rw [hm]
    simp only [inner_add_right,real_inner_smul_right,J.inner_map_map,hr]
    simp

end TwoQuery
end PL01.Family
