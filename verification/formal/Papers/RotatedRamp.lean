import Papers.SlowRamp
/-! Exact axial values and strict inequalities for the infinitely differentiable transition. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Remote
open ContinuousLinearMap
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [CompleteSpace E] [CompleteSpace V]
variable {q p p' ℓ t s δ a b r : ℝ} {x y : E}

namespace Tilt
variable (T : Tilt E V)
lemma base2 (F : Smooth V) (b : ℝ) (hd : 0 < δ) (hx : radius δ ≤ ‖x‖) :
    (T.adapted 2 b).fn F δ x=F.f (T.P x) ∧
    (T.adapted 2 b).gr F δ x=adjoint T.P (F.g (T.P x)) := by
  obtain ⟨h1,h2⟩ := slow_off hd hx
  simp [Motion.fn,Motion.gr,Motion.value,Motion.field,h1,h2,adapted,ramp_zero,weight,carried,T.mix_zero]

lemma center2 (F : Smooth V) (b δ : ℝ) (he : F.g 0=(-r) • T.e) :
    (T.adapted 2 b).fn F δ 0=exp (-b)^2*F.f 0 ∧
    (T.adapted 2 b).gr F δ 0=(-(exp (-b)*r)) • T.u := by
  have hs := at_origin (E:=E) δ
  simp only [Motion.fn,Motion.gr,Motion.value,Motion.field,hs.1,hs.2,adapted,ramp_one (le_refl 2),
    smul_zero,add_zero,map_zero,weight,mul_one,T.carried_adj,he]
  rw [true_and,map_smulₛₗ,RingHom.id_apply,T.adjoint_one,smul_smul,smul_smul]
  congr 1
  rw [exp_neg]
  have := exp_pos b
  field_simp

lemma incoming2 (F : Smooth V) (hb : 0 < b) (hd : 0 < δ) (hf : 0 < F.f 0)
    (hx : x ≠ 0) (hp : T.P x=0) (ho : ⟪T.u,x⟫=0) :
    exp (-b)^2*F.f 0 < (T.adapted 2 b).fn F δ x := by
  have h0 (t : ℝ) : T.carried b t x=0 := by simp [carried,T.mix_at,hp,ho]
  simp only [Motion.fn,Motion.value,adapted,h0]
  exact mul_lt_mul_of_pos_right (weight_strict hb (ramp_lt (slow_lt hd hx))) hf

lemma outgoing2 (F : Smooth V) (hb : 0 < b) (hd : 0 < δ) (hf : 0 < F.f 0)
    (hq : q ∈ Ioo (0:ℝ) 1) (hl : ∀ r : ℝ, q*F.f 0 ≤ F.f (r • T.e))
    (hp : T.P x=0) :
    q*(exp (-b)^2*F.f 0) < (T.adapted 2 b).fn F δ x := by
  have he (t : ℝ) : ∃ r : ℝ, T.carried b t x=r • T.e := by
    refine ⟨exp (b*t)*(sin (angle t)*⟪T.u,x⟫),?_⟩
    simp [carried,T.mix_at,hp,smul_smul]
  simp only [Motion.fn,Motion.value,adapted]
  rcases eq_or_ne x 0 with hx|hx
  · subst x
    simp only [(at_origin (E:=E) δ).1,map_zero,ramp_one (le_refl 2),weight,mul_one]
    exact mul_lt_of_lt_one_left (by positivity) hq.2
  obtain ⟨r,hr⟩ := he (ramp 2 (slow δ x))
  rw [hr,mul_left_comm q]
  have hw := weight_strict hb (ramp_lt (slow_lt hd hx))
  exact (mul_lt_mul_of_pos_right hw (mul_pos hq.1 hf)).trans_le
    (mul_le_mul_of_nonneg_left (hl r) (by unfold weight;positivity))
end Tilt
end PL01.Family.Remote
