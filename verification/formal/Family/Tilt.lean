import Family.Pasting
/-! A rotation that makes the gradient point along one axis and fixes the incoming line. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace E] [CompleteSpace V]
variable {K p ℓ t s δ : ℝ} {x y : E} {A : Motion E V} {F : Smooth V}
open ContinuousLinearMap

structure Tilt (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace E] [CompleteSpace V] where
  P : E →L[ℝ] V
  co : ∀ z, P (adjoint P z)=z
  u : E
  e : V
  hu : ‖u‖=1
  he : ‖e‖=1
  zero : P u=0

namespace Tilt
variable (T : Tilt E V)

def angle (t : ℝ) := π/2*t

def mix (t : ℝ) := T.P+
  (cos (angle t)-1) • ((innerSL ℝ (adjoint T.P T.e)).smulRight T.e)+
  sin (angle t) • ((innerSL ℝ T.u).smulRight T.e)

lemma mix_at (t : ℝ) (x : E) :
    T.mix t x=T.P x+(cos (angle t)-1) • (⟪T.e,T.P x⟫ • T.e)+
    sin (angle t) • (⟪T.u,x⟫ • T.e) := by
  simp only [mix,add_apply,smul_apply,smulRight_apply,innerSL_apply_apply,adjoint_inner_left]

lemma twist (t : ℝ) (z : V) : adjoint (T.mix t) z=adjoint T.P z+
    ((cos (angle t)-1)*⟪z,T.e⟫) • adjoint T.P T.e+
    (sin (angle t)*⟪z,T.e⟫) • T.u := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,T.mix_at]
  simp only [inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
    adjoint_inner_left]
  ring

lemma mix_co (t : ℝ) (z : V) : T.mix t (adjoint (T.mix t) z)=z := by
  have hh : ⟪T.u,adjoint T.P z⟫=0 := by rw [adjoint_inner_right,T.zero,inner_zero_left]
  have hv : ⟪T.u,adjoint T.P T.e⟫=0 := by rw [adjoint_inner_right,T.zero,inner_zero_left]
  rw [T.mix_at,T.twist]
  simp only [map_add,map_smul,T.co,T.zero,smul_zero,add_zero,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,T.he,T.hu,hh,hv,
    real_inner_comm T.e z]
  have h := sin_sq_add_cos_sq (angle t)
  trans z+((sin (angle t)^2+cos (angle t)^2-1)*⟪T.e,z⟫) • T.e
  · module
  simp [h]

lemma adjoint_norm (t : ℝ) (z : V) : ‖adjoint (T.mix t) z‖^2=‖z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,adjoint_inner_left,T.mix_co,real_inner_self_eq_norm_sq]

lemma mix_zero : T.mix 0=T.P := by simp [mix,angle]
lemma adjoint_one : adjoint (T.mix 1) T.e=T.u := by
  rw [T.twist,real_inner_self_eq_norm_sq,T.he]
  simp [angle]

def carried (b t : ℝ) := exp (b*t) • T.mix t
def weight (b t : ℝ) := exp (-(b*t))^2

lemma carried_adj (b t : ℝ) (z : V) :
    adjoint (T.carried b t) z = exp (b*t) • adjoint (T.mix t) z := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,real_inner_smul_left,adjoint_inner_left,
      carried,smul_apply,real_inner_smul_right]

def motion (b : ℝ) : Motion E V where
  W := T.carried b
  D := weight b
  wreg := by unfold carried mix angle;fun_prop
  dreg := by unfold weight;fun_prop
  pos _ := by unfold weight;positivity
  iso t z := by
    rw [T.carried_adj,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_pow,T.adjoint_norm,
      weight,exp_neg]
    have := exp_pos (b*t)
    field_simp

variable {r b q : ℝ}

lemma base (F : Smooth V) (b : ℝ) (hd : 0 < δ) (hx : radius δ ≤ ‖x‖) :
    (T.motion b).fn F δ x=F.f (T.P x) ∧
    (T.motion b).gr F δ x=adjoint T.P (F.g (T.P x)) := by
  obtain ⟨h1,h2⟩ := slow_off hd hx
  simp [Motion.fn,Motion.gr,Motion.value,Motion.field,h1,h2,motion,weight,carried,T.mix_zero]

lemma center (F : Smooth V) (b δ : ℝ) (he : F.g 0=(-r) • T.e) :
    (T.motion b).fn F δ 0=exp (-b)^2*F.f 0 ∧
    (T.motion b).gr F δ 0=(-(exp (-b)*r)) • T.u := by
  have hs := at_origin (E:=E) δ
  simp only [Motion.fn,Motion.gr,Motion.value,Motion.field,hs.1,hs.2,motion,
    smul_zero,add_zero,map_zero,weight,mul_one,T.carried_adj,he]
  rw [true_and,map_smulₛₗ,RingHom.id_apply,T.adjoint_one,smul_smul,smul_smul]
  congr 1
  rw [exp_neg]
  have := exp_pos b
  field_simp

lemma weight_min (hb : 0 < b) (ht : t ≤ 1) : exp (-b)^2 ≤ weight b t := by
  apply pow_le_pow_left₀ (exp_pos _).le
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ht hb.le]

lemma weight_strict (hb : 0 < b) (ht : t < 1) : exp (-b)^2 < weight b t := by
  apply pow_lt_pow_left₀ _ (exp_pos _).le (by decide)
  rw [exp_lt_exp]
  linarith only [mul_lt_mul_of_pos_left ht hb]

lemma incoming (F : Smooth V) (hb : 0 < b) (hd : 0 < δ) (hf : 0 < F.f 0)
    (hx : x ≠ 0) (hp : T.P x=0) (ho : ⟪T.u,x⟫=0) :
    exp (-b)^2*F.f 0 < (T.motion b).fn F δ x := by
  have h0 (t : ℝ) : T.carried b t x=0 := by simp [carried,T.mix_at,hp,ho]
  simp only [Motion.fn,Motion.value,motion,h0]
  exact mul_lt_mul_of_pos_right (weight_strict hb (slow_lt hd hx)) hf

lemma outgoing (F : Smooth V) (hb : 0 < b) (hd : 0 < δ) (hf : 0 < F.f 0)
    (hq : q ∈ Ioo (0:ℝ) 1) (hl : ∀ r : ℝ, q*F.f 0 ≤ F.f (r • T.e))
    (hp : T.P x=0) :
    q*(exp (-b)^2*F.f 0) < (T.motion b).fn F δ x := by
  have he (t : ℝ) : ∃ r : ℝ, T.carried b t x=r • T.e := by
    refine ⟨exp (b*t)*(sin (angle t)*⟪T.u,x⟫),?_⟩
    simp [carried,T.mix_at,hp,smul_smul]
  simp only [Motion.fn,Motion.value,motion]
  rcases eq_or_ne x 0 with hx|hx
  · subst x
    simp only [(at_origin (E:=E) δ).1,map_zero,weight,mul_one]
    exact mul_lt_of_lt_one_left (by positivity) hq.2
  obtain ⟨r,hr⟩ := he (slow δ x)
  rw [hr,mul_left_comm q]
  have hw := weight_strict hb (slow_lt hd hx)
  exact (mul_lt_mul_of_pos_right hw (mul_pos hq.1 hf)).trans_le
    (mul_le_mul_of_nonneg_left (hl r) (by unfold weight;positivity))
end Tilt

#print axioms Tilt.outgoing
end PL01.Family.Remote
