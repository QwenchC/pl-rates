import Papers.UniformCap
import Papers.Lift
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Search
variable {p ℓ e h k t r a b z d q u v w η : ℝ} {κ κ' : Param} {I : Set ℝ}
  {F : Smooth E} {x y V : E} {N : ℕ} {X : ℕ → E}

open Remote

lemma Move.transport (M : Move F e I x y) (J : E →ₗᵢ[ℝ] D) :
    Move (Lift.extend J F) e I (J x) (J y) := by
  have hv (z : E) : (Lift.extend J F).f (J z)=F.f z := by
    simp [Lift.value,Lift.rest]
  have hg (z : E) : (Lift.extend J F).g (J z)=J (F.g z) := by
    simp [Lift.gradient,Lift.rest]
  obtain ⟨v,hm,⟨s,hs,h⟩,hl⟩ := M
  refine ⟨J v,?_,⟨s,hs,by rw [h,map_sub,map_smul]⟩,fun t ht => ?_⟩
  · rwa [hg,← map_sub,J.norm_map,J.norm_map]
  rw [← map_smul,← map_sub,hv,hv]
  exact hl t ht

def embedFour : Plane →ₗᵢ[ℝ] Four where
  toLinearMap := (ContinuousLinearMap.adjoint proj).toLinearMap
  norm_map' v := by
    change ‖ContinuousLinearMap.adjoint proj v‖=‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,ContinuousLinearMap.adjoint_inner_left,proj_co,
      real_inner_self_eq_norm_sq]

theorem four (H : Valid p ℓ) (hl : ℓ<0) (he : 0≤e) (he' : e<1)
    (B : Best p ℓ e h) (hI : Ioi 0 ⊆ I) :
    ∃ (F : Smooth Four) (X : ℕ → Four), Admissible F p ℓ ∧ 0<F.f (X 0) ∧
      (∀ i,Move F e I (X i) (X (i+1))) ∧ ∀ i,F.f (X i)=(factorSq p ℓ h e)^i*F.f (X 0) := by
  by_cases U : Interior p ℓ
  · obtain ⟨D⟩ := wall U hl he he' B
    obtain ⟨F,X,W,hx,hm,hv,_⟩ := Route.touches D hI
    exact ⟨F,X,W,hx,hm,hv⟩
  obtain ⟨F,X,W,hx,hm,hv⟩ := convex H he he' B (.inr U) (hI B.1)
  refine ⟨Lift.extend embedFour F,fun i => embedFour (X i),Lift.admissible _ _ H W,
    ?_,fun i => (hm i).move.transport embedFour,?_⟩
  · simpa [Lift.value,Lift.rest] using hx
  intro i
  simpa [Lift.value,Lift.rest] using hv i

end Relative.Search

namespace Relative.Threshold
theorem integral_formula (θ : ℝ) :
    C θ=(∫ u in (0:ℝ)..θ, sin u^2)/(∫ u in (0:ℝ)..θ,sin u*cos u) := by
  simp only [sq,ns_int,ds_int,ns,ds,C,sin_zero,zero_mul,zero_div,sub_zero,
    div_div_div_cancel_right₀ (two_ne_zero : (2:ℝ)≠0),mul_comm (sin θ) (cos θ)]
end Relative.Threshold
end PL01.Family
