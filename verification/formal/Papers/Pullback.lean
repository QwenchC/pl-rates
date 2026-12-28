import Papers.Lift
import Papers.ScaledWalk
import Family.OPlay
/-! Orthogonal pullback for lower curvature zero. Extra directions are flat,
so a displaced query reveals no additional component of the gradient. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Lift
variable (J : D →ₗᵢ[ℝ] E)
lemma project_bound (x : E) : ‖project J x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [decompose J x]
  exact le_add_of_nonneg_right (sq_nonneg _)

def flat (F : Smooth D) : Smooth E where
  f x := F.f (project J x)
  g x := J (F.g (project J x))
  grad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (F.grad (project J x)).hasFDerivAt.comp x
      ((project J).hasFDerivAt (x:=x)) using 1
    all_goals try rfl
    ext u
    simp [dual]
  lip x y := by
    rw [← map_sub,J.norm_map]
    apply (F.lip _ _).trans
    rw [← map_sub]
    exact project_bound _ _

/-- Unnormalized convex class with optimum zero. -/
def convexPL (p : ℝ) (F : Smooth D) :=
  Strong F 0 ∧ PL F p ∧ IsGLB (range F.f) 0

theorem flat_convex {F : Smooth D} {p : ℝ} (A : convexPL p F) :
    convexPL p (flat J F) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    simpa [flat,dual] using A.1 (project J x) (project J y)
  · intro x
    simp only [flat,J.norm_map]
    exact A.2.1 _
  · rintro _ ⟨x,rfl⟩
    exact A.2.2.1 (mem_range_self _)
  · intro b hb
    apply A.2.2.2
    rintro _ ⟨x,rfl⟩
    exact hb ⟨J x,by simp [flat]⟩

end Lift

namespace TwoQuery
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev ax := EuclideanSpace.basisFun (Fin 3) ℝ

omit [CompleteSpace E] in
lemma embed3 {A B C : E} (ha : ‖A‖ = 1) (hb : ‖B‖ = 1) (hc : ‖C‖ = 1)
    (ba : ⟪B,A⟫ = 0) (ca : ⟪C,A⟫ = 0) (cb : ⟪C,B⟫ = 0) :
    ∃ J : Space →ₗᵢ[ℝ] E, J (ax 0)=A ∧ J (ax 1)=B ∧ J (ax 2)=C := by
  let f : Fin 3 → E := ![A,B,C]
  have h : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    have ab : ⟪A,B⟫ = 0 := (real_inner_comm _ _).trans ba
    have ac : ⟪A,C⟫ = 0 := (real_inner_comm _ _).trans ca
    have bc : ⟪B,C⟫ = 0 := (real_inner_comm _ _).trans cb
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,ba,ca,cb,ab,ac,bc,ha,hb,hc]
  let T := ax.toBasis.constr ℝ f
  have ht (j : Fin 3) : T (ax j) = f j := by
    change ax.toBasis.constr ℝ _ (ax.toBasis j) = _
    simp
  have hf : T ∘ ax = f := funext ht
  exact ⟨T.isometryOfOrthonormal (v:=ax.toBasis) ax.orthonormal
    (by change Orthonormal ℝ (T ∘ ax); rwa [hf]),ht 0,ht 1,ht 2⟩

lemma coordinate (J : Space →ₗᵢ[ℝ] E) (x : E) (i : Fin 3) :
    Lift.project J x i = ⟪J (ax i),x⟫ :=
  (EuclideanSpace.basisFun_inner _ _ (Lift.project J x) i).symm.trans (Lift.dual _ _ _).symm
end TwoQuery
end PL01.Family
