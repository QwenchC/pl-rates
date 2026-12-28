import Papers.AsterRadius
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual

open Planar
namespace Fit.Stationary
variable {X : Fit} (H : X.Stationary) {p : ℝ}
include H
theorem plane (hp : 0<p) (hp' : p<1) (ha : X.a=p/(1-p)) :
    ∃ F : Smooth Space,Lift.convexPL p F ∧ F.f 0=initial X.a X.R ∧ F.g 0=ax 0 ∧
      F.g ((-(1+X.d)) • ax 0)=X.x • ax 0+X.y • ax 1 ∧
      ∀ u : Space,u 2=0 → X.Q*initial X.a X.R≤F.f u := by
  obtain ⟨u,v,hp₀⟩ := H.complete
  let D := Planar.table X.a X.R X.r (1+X.d) X.x X.y X.z X.radius u v
  have hh : Paths (p/(1-p)) D ![X.path₀,X.path₁,finalPath X.a u v X.radius X.z] := by
    rw [← ha];exact hp₀
  obtain ⟨F,hr⟩ := (TwoQuery.interpolation hp hp' D).mpr ⟨_,hh⟩
  have hg (i : Fin 3) := hr.2.2.2 _ (mem_range_self i)
  refine ⟨F,⟨hr.1,hr.2.1,hr.2.2.1⟩,?_,(hg 0).2,(hg 1).2,?_⟩
  · have h' := (hg 0).1
    change F.f 0=Planar.cost X.a X.R+‖ax 0‖^2/2 at h'
    rw [axis_norm,one_pow] at h'
    exact h'
  intro w hw
  have ht := hr.1 (D 2).x w
  rw [(hg 2).1,(hg 2).2] at ht
  have he : (D 2).val=Planar.terminal X.a X.radius X.z := by
    change Planar.cost X.a X.radius+‖X.z • ax 2‖^2/2=_
    rw [norm_smul,Real.norm_eq_abs,axis_norm,mul_one,sq_abs];rfl
  have ho : ⟪(D 2).g,w-(D 2).x⟫=0 := by
    change ⟪X.z • ax 2,w-point u v 0⟫=0
    rw [real_inner_smul_left,EuclideanSpace.basisFun_inner]
    simp [hw,point]
  rw [ho,he] at ht
  rw [H.terminal]
  simpa using ht

theorem attain (hp : 0<p) (hp' : p<1) (ha : X.a=p/(1-p)) :
    ∃ F : Smooth Space,Lift.convexPL p F ∧ 0<F.f 0 ∧
      F.f (Oracle.query F (policy X.d X.out X.adj) 2)=X.Q*F.f 0 := by
  obtain ⟨F,hF,h0,g0,g1,hs⟩ := H.plane hp hp' ha
  refine ⟨F,hF,X.initial_pos.trans_eq h0.symm,le_antisymm (H.upper hp hp' ha hF) ?_⟩
  rw [h0]
  apply hs
  change ((-(1+X.d+X.adj)) • F.g 0+(-X.out) • F.g ((-(1+X.d)) • F.g 0)) 2=0
  rw [g0,g1]
  simp [ax]
end Fit.Stationary

end PL01.Family.TwoQuery.Pattern
