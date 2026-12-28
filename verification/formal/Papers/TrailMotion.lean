import Papers.TrailSecant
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

structure Motion (a d H : ℝ) (A v B : E) : Prop where
  pos : 0 < a
  time : d ∈ Ioc (0:ℝ) 1
  nn : 0 ≤ H
  slow : (1-d)^2*‖(2*H) • v‖^2 ≤ 2*H
  fast : ‖tipVel a d H v B‖^2 ≤ 2*H
  start : 0 ≤ ⟪A,v⟫
  stop : 0 ≤ ⟪A,tipVel a d H v B⟫

omit [CompleteSpace E]
namespace Motion
variable (s : Motion a d H A v B) {u : ℝ}
include s

lemma travel_order (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h : u<t) (Y : E) :
    ‖a • (line a d H Y v B u-line a d H Y v B t)‖^2 ≤ (u-t)^2*(2*H) := by
  have hs : (1-d)*‖(2*H) • v‖ ≤ √(2*H) :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow];exact s.slow)
  have hf := Real.le_sqrt_of_sq_le s.fast
  have hv := velocity s.time ht hu h hs hf
  rw [secant s.pos s.time.1 h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sub_sq_comm t u]
  have hz := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s.nn)] at hz
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

lemma travel (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (Y : E) :
    ‖a • (line a d H Y v B u-line a d H Y v B t)‖^2 ≤ (u-t)^2*(2*H) := by
  rcases lt_trichotomy u t with h|h|h
  · exact s.travel_order hu ht h Y
  · simp [h]
  · rw [←neg_sub (line _ _ _ _ _ _ t),smul_neg,norm_neg,sub_sq_comm]
    exact s.travel_order ht hu h Y

lemma side (hY : ⟪A,A⟫ ≤ ⟪A,Y⟫) (hu : u ∈ Icc (0:ℝ) 1) :
    ⟪A,A⟫ ≤ ⟪A,line a d H Y v B u⟫ := by
  rcases hu.2.eq_or_lt with hu'|hu'
  · rwa [hu',line_end s.time.1]
  have h₁ := right_mem_Icc.mpr (show (0:ℝ)≤1 by norm_num)
  obtain ⟨hp,hm,_⟩ := shares s.time h₁ hu hu'
  have h : 0 ≤ ⟪A,a • (line a d H Y v B u-line a d H Y v B 1)⟫ := by
    rw [secant s.pos s.time.1 hu',real_inner_smul_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right]
    exact mul_nonneg (sub_nonneg.mpr hu.2)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hm)
        (mul_nonneg (mul_nonneg (by norm_num) s.nn) s.start)) (mul_nonneg hp s.stop))
  rw [line_end s.time.1,real_inner_smul_right,inner_sub_right] at h
  exact hY.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right h s.pos))
end Motion

end Coin.Trails
end PL01.Family
