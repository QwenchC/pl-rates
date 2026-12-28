import Papers.TrailClip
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

def line (a d H : ℝ) (Y v B : E) (u : ℝ) :=
  Y+(H*(1-u^2)/a) • v-share d u • B
def tipVel (a d H : ℝ) (v B : E) := (2*H) • v-(2*a/d) • B

omit [CompleteSpace E]
variable {u : ℝ}
lemma line_end (hd : 0<d) (Y v B : E) :
    line a d H Y v B 1=Y := by simp [line,share_tip hd]

lemma secant (ha : 0<a) (hd : 0<d) (h : u<t) (Y v B : E) :
    a • (line a d H Y v B u-line a d H Y v B t) =
      (t-u) • (((u+t)/2-weight d t u) • (2*H) • v+
        weight d t u • tipVel a d H v B) := by
  have h₁ : a*(H*(1-u^2)/a-H*(1-t^2)/a)=(t-u)*((u+t)/2)*(2*H) := by
    field_simp
    ring
  have h₂ : a*(share d u-share d t)=(t-u)*weight d t u*(2*a/d) := by
    have hh : 0<t-u := sub_pos.mpr h
    unfold share weight
    field_simp
    ring
  rw [show line a d H Y v B u-line a d H Y v B t=
        (H*(1-u^2)/a-H*(1-t^2)/a) • v-(share d u-share d t) • B by
      unfold line;module,smul_sub,smul_smul,smul_smul,h₁,h₂,tipVel]
  module

lemma velocity (hd : d ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (h : u<t) 
    (h₀ : (1-d)*‖X‖ ≤ r) (h₁ : ‖Y‖ ≤ r) :
    ‖((u+t)/2-weight d t u) • X+weight d t u • Y‖ ≤ r := by
  obtain ⟨hp,hm,hq⟩ := shares hd ht hu h
  have he : weight d t u ≤ 1 := by linarith only [hm,ht.2,hu.2]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hm)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,
    mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_right hq (norm_nonneg X)]

end Coin.Trails
end PL01.Family
