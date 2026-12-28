import Family.Recede
/-! Upper caps centered at a common hinge and their mixtures. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


variable {κ : Param} {F : Smooth E} {x y z : E} {w s t : ℝ}

namespace Choice

def Cap (κ : Param) (F : Smooth E) (y A : E) (l : ℝ) : Prop :=
  TopQuad F (center F y A) (2*F.f y-‖F.g y‖^2+2*⟪F.g y,A⟫-κ.m*‖A‖^2+l)

variable {A B C : E} {l j : ℝ}

omit [CompleteSpace E] in
lemma variance (A B : E) (t : ℝ) :
    ‖(1-t) • A+t • B‖^2=(1-t)*‖A‖^2+t*‖B‖^2-t*(1-t)*‖B-A‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm B A,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs]
  ring

lemma Cap.combine (hf : Strong F κ.lower) (h : Cap κ F y A l) (h' : Cap κ F y B j)
    (ht : t ∈ Icc (0:ℝ) 1) :
    Cap κ F y ((1-t) • A+t • B) ((1-t)*l+t*j) := by
  intro V
  have he := hf.combine (κ.lower_le.trans κ.pl_lt) h h' ht.1 ht.2 V
  have hu : κ.lower/(1-κ.lower)= -κ.m := by
    have hn := κ.hn
    have hh := sub_pos.mpr (κ.lower_le.trans κ.pl_lt)
    rw [div_eq_iff hh.ne',Param.lower]
    field_simp;ring
  rw [hu,center,center,add_sub_add_left_eq_sub,
    show V-(y-F.g y+A)-t • (B-A)=V-center F y ((1-t) • A+t • B) by unfold center;module] at he
  rw [variance,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [he]

lemma Cap.project (h : Cap κ F y A l) (hc : ⟪F.g y,C⟫=0) :
    2*(F.f (y+C)-F.f y) ≤ l+‖C-A‖^2-κ.m*‖A‖^2 := by
  have hh := h (y+C)
  rw [show y+C-center F y A=F.g y+(C-A) by unfold center;abel,norm_add_sq_real,inner_sub_right,hc] at hh
  linarith only [hh]
end Choice

namespace Tight
open Choice
variable (H : Tight κ F x y)
include H

lemma baseHeight :
    let P := -(κ.d • F.g x)-F.g y
    2*F.f x-‖F.g x‖^2+2*⟪F.g x,P⟫-κ.m*‖P‖^2=2*F.f y-‖F.g y‖^2 := by
  intro P
  have h := H.first_difference
  rw [norm_add_sq_real,real_inner_smul_left,H.orthogonal,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,Param.n] at h
  unfold P
  rw [norm_sub_sq_real,inner_neg_left,real_inner_smul_left,H.orthogonal,norm_neg,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_sub_right,inner_neg_right,H.orthogonal,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [h]

lemma nextCap :
    Choice.Cap κ F x (-(κ.d • F.g x)-F.g y) 0 := by
  let D := -(κ.d • F.g x)-F.g y
  have ho : center F x D=y-F.g y := by unfold center D;rw [H.move,step];module
  have he : 2*F.f x-‖F.g x‖^2+2*⟪F.g x,D⟫-κ.m*‖D‖^2+0=2*F.f y-‖F.g y‖^2 := by
    rw [add_zero]
    exact H.baseHeight
  change Choice.Cap κ F x D 0
  rw [Choice.Cap,ho,he]
  exact upper_quad _ _

lemma scaledLink (he : M (starZ κ)*w=‖F.g x‖) :
    link κ κ.d (F.g x) (F.g y) =
      (k κ κ.d*(M (starZ κ)*w)) • unitLink κ H.frame := by
  have h1 : ‖F.g x‖ • H.frame.e=F.g x := by
    change ‖F.g x‖ • ‖F.g x‖⁻¹ • F.g x=_
    rw [smul_smul,mul_inv_cancel₀ H.pos_grad.ne',one_smul]
  have h2 : (rho κ (starZ κ)*‖F.g x‖) • H.frame.u= -F.g y := by
    have hy := mul_pos (rho_pos κ (starZ κ)) H.pos_grad
    change _ • ‖F.g y‖⁻¹ • (-F.g y)=_
    rw [H.speed,smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
  rw [he,unitLink,smul_add,smul_smul,mul_right_comm, tight_slope, mul_smul, mul_smul, h1,mul_smul,smul_smul (rho κ _),h2]
  unfold link
  module

lemma fromArc (hw : 0 < w) (he : M (starZ κ)*w=‖F.g x‖)
    (hs : s ∈ Ioc (0:ℝ) ((zig κ).time w)) :
    let D := (zig κ).Z H.frame w s-(-(κ.d • F.g x)-F.g y)
    Choice.Cap κ F y D (2*⟪link κ κ.d (F.g x) (F.g y),D⟫) := by
  intro D
  let P := -(κ.d • F.g x)-F.g y
  let B := (zig κ).Z H.frame w s
  have hc : center F y D=center F x B := by
    change y-F.g y+(B-(-(κ.d • F.g x)-F.g y))=x-F.g x+B
    nth_rw 1 [H.move]
    unfold step
    module
  have hh := (zig κ).edge H.frame hw (Ioc_subset_Icc_self hs)
  rw [H.aligned he] at hh
  change 2*⟪F.g x,B⟫-κ.m*‖B‖^2 = _ at hh
  have hu : (w-κ.a*s)^2/κ.a=2*F.f x-‖F.g x‖^2+2*⟪F.g x,B⟫-κ.m*‖B‖^2 := by
    rw [div_eq_iff κ.ha.ne']
    linarith only [H.value hw he,congrArg (κ.a * ·) hh]
  have hP : 2*F.f x-‖F.g x‖^2+2*⟪F.g x,P⟫-κ.m*‖P‖^2=2*F.f y-‖F.g y‖^2 := by
    exact H.baseHeight
  have hp : link κ κ.d (F.g x) (F.g y)=F.g x-κ.m • P-F.g y := by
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

lemma pastCap (hw : 0 < w) (he : M (starZ κ)*w=‖F.g x‖)
    (hs : backTime κ w s ∈ Ioc (0:ℝ) ((zig κ).time w)) :
    Choice.Cap κ F y (past κ H.frame w s)
      (2*(k κ κ.d*(M (starZ κ)*w))*⟪unitLink κ H.frame,past κ H.frame w s⟫) := by
  have h := H.fromArc hw he hs
  dsimp only at h
  rw [H.scaledLink he,real_inner_smul_left,← mul_assoc] at h
  rw [past,H.termination hw he]
  exact h

lemma future (J : Tight κ F y z) :
    Choice.Cap κ F y
      ((κ.d*‖F.g y‖) • (H.frame.u-κ.seqC • H.frame.e)) 0 := by
  have hy : 0 < ‖F.g y‖ := H.speed.symm ▸ mul_pos (rho_pos κ (starZ κ)) H.pos_grad
  have ha : (κ.d*‖F.g y‖) • H.frame.u= -(κ.d • F.g y) := by
    change _ • ‖F.g y‖⁻¹ • (-F.g y)=_
    rw [mul_smul,smul_smul ‖F.g y‖,mul_inv_cancel₀ hy.ne',one_smul,smul_neg]
  have hb : (κ.d*‖F.g y‖) • κ.seqC • H.frame.e=F.g z := by
    change _ • _ • ‖F.g x‖⁻¹ • F.g x=_
    rw [H.rigidity J,H.speed,smul_smul,smul_smul,Param.seqC,Param.Q]
    have hd := κ.dpos
    have hg := H.pos_grad
    congr 1
    field_simp
  rw [smul_sub,ha,hb]
  exact J.nextCap
end Tight

#print axioms Tight.pastCap
#print axioms Tight.future
end PL01.Family
