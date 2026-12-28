import Papers.TrailMotion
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

/-- Energy and speed hypotheses for simultaneous extensions. The cut is d=δb
in normalized time. τ is the excess of the squared length of the drift over 1/2. -/
structure Wave (p d l τ m Q H : ℝ) : Prop where
  p₀ : 0 < p
  time : d ∈ Ioc (0:ℝ) 1
  l₀ : 0 < l
  τ₀ : 0 ≤ τ
  m₀ : 0 < m
  Q₀ : 0 ≤ Q
  sq : d^2=2*p*m
  side : d*H ≤ 2*l*m
  speed : τ+p*(m+Q/(2*l*m)) ≤ d

variable {p τ Q h : ℝ}
namespace Wave
variable (s : Wave p d l τ m Q H)
include s

lemma base : τ+p*m ≤ d := by
  have hh := mul_nonneg s.p₀.le (div_nonneg s.Q₀ (mul_nonneg
    (mul_nonneg (by norm_num : (0:ℝ)≤2) s.l₀.le) s.m₀.le))
  linarith only [hh,s.speed]
lemma lower : τ ≤ d :=
  (le_add_of_nonneg_right (mul_nonneg s.p₀.le s.m₀.le)).trans s.base
lemma cutoff : (1-d)^2*(1+2*τ) ≤ 1 := by
  have hl : (1-d)^2 ≤ 1-2*τ := by linarith only [s.base,s.sq]
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ 1+2*τ by linarith only [s.τ₀]),sq_nonneg τ]
lemma upper (hh : l ≤ h) : (2*p/d)^2*Q ≤ 4*h*(d-τ) := by
  have hp := s.p₀
  have hd := s.time.1
  have hl := s.l₀
  have hm := s.m₀
  have hq : p*(Q/(2*l*m)) ≤ d-τ := by
    linarith only [s.speed,mul_pos hp hm]
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at hq
  rw [show (2*p/d)^2=2*p/m by rw [div_pow,s.sq];field_simp]
  rw [div_mul_eq_mul_div,div_le_iff₀ hm]
  linarith only [hq,mul_le_mul_of_nonneg_right hh (mul_nonneg (sub_nonneg.mpr s.lower) hm.le)]

omit [CompleteSpace E] in
lemma motion (he : h ∈ Icc l 1) (hv : ‖v‖^2 ≤ 1/2+τ) (hb : ‖B‖^2 ≤ Q)
    (hi : ⟪v,B⟫=m) (ha : 1 ≤ ⟪A,v⟫) (hy : ⟪A,B⟫ ≤ H) : Motion p d h A v B := by
  have hn := s.l₀.le.trans he.1
  have hp : 0 ≤ 2*p/d := div_nonneg (mul_nonneg (by norm_num) s.p₀.le) s.time.1.le
  have hm : 2*p/d*m=d := by
    rw [div_mul_eq_mul_div,div_eq_iff s.time.1.ne'];linarith only [s.sq]
  refine ⟨s.p₀,s.time,hn,?_,?_,zero_le_one.trans ha,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg (sq_nonneg (1-d)) (sq_nonneg (2*h))),
      mul_le_mul_of_nonneg_right s.cutoff (sq_nonneg h),mul_le_mul_of_nonneg_left he.2 hn]
  · rw [tipVel,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,hi,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
    have hh := mul_le_mul_of_nonneg_left he.2 hn
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (2*h)),
      mul_le_mul_of_nonneg_left hb (sq_nonneg (2*p/d)),s.upper he.1,
      congrArg (fun x => x*h) hm,hh,mul_le_mul_of_nonneg_right hh s.τ₀]
  · rw [tipVel,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    have hx : 2*p/d*H ≤ 2*l := by
      apply le_of_mul_le_mul_right _ s.m₀
      rw [mul_right_comm,hm]
      exact s.side
    linarith only [hx,he.1,mul_le_mul_of_nonneg_left hy hp,mul_le_mul_of_nonneg_left ha hn]
end Wave

end Coin.Trails
end PL01.Family
