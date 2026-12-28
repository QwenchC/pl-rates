import Papers.BackSpeed
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Peak
open Relative.Search
variable {κ : Param} {z w s : ℝ} {x y : E} {F : Smooth E}
variable (H : Peak κ z F x y)
lemma fromArc (hw : 0 < w) (he : M (z)*w=‖F.g x‖)
    (hs : s ∈ Ioc (0:ℝ) (H.arc.time w)) :
    let D := H.arc.Z H.frame w s-(-((critical κ z) • F.g x)-F.g y)
    Choice.Cap κ F y D (2*⟪link κ (critical κ z) (F.g x) (F.g y),D⟫) := by
  intro D
  let P := -((critical κ z) • F.g x)-F.g y
  let B := H.arc.Z H.frame w s
  have hc : center F y D=center F x B := by
    change y-F.g y+(B-(-((critical κ z) • F.g x)-F.g y))=x-F.g x+B
    nth_rw 1 [H.move]
    unfold step
    module
  have hh := H.arc.edge H.frame hw (Ioc_subset_Icc_self hs)
  rw [H.aligned he] at hh
  change 2*⟪F.g x,B⟫-κ.m*‖B‖^2 = _ at hh
  have hu : (w-κ.a*s)^2/κ.a=2*F.f x-‖F.g x‖^2+2*⟪F.g x,B⟫-κ.m*‖B‖^2 := by
    rw [div_eq_iff κ.ha.ne']
    linarith only [H.value he,congrArg (κ.a * ·) hh]
  have hP : 2*F.f x-‖F.g x‖^2+2*⟪F.g x,P⟫-κ.m*‖P‖^2=2*F.f y-‖F.g y‖^2 := by
    have hu := touching H
    rw [show Displacement F x y=P by unfold Displacement P;rw [H.move,step];module] at hu
    exact hu
  have hp : link κ (critical κ z) (F.g x) (F.g y)=F.g x-κ.m • P-F.g y := by
    unfold link k P Param.n
    module
  have hh' : B=P+D := by change B=P+(B-P);abel
  rw [Choice.Cap,hc,hp]
  rw [hh',norm_add_sq_real,inner_add_right] at hu
  have hv : 2*F.f y-‖F.g y‖^2+2*⟪F.g y,D⟫-κ.m*‖D‖^2+
      2*⟪F.g x-κ.m • P-F.g y,D⟫=(w-κ.a*s)^2/κ.a := by
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left]
    linarith only [hu,hP]
  rw [hv]
  exact H.sweep hw he hs


end Peak
end PL01.Family
