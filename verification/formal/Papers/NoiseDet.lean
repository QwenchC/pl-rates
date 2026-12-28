import Papers.NoiseDecode
import Papers.StepResult
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

open Asymptotics
open Fixed.Core.Steps
def K := 2*W^2

lemma fixed_weight : Fixed.weight 2=W := by
  norm_num [Fixed.weight,Fixed.half,W,a]

lemma fixed_width : Fixed.Core.width 2 1=a := by
  norm_num [Fixed.Core.width,Fixed.Core.off,Finset.sum_range_succ,Fixed.wt,Fixed.node,Fixed.half,a]

lemma fixed_factor : 4*Fixed.weight 2^2*Fixed.Core.widthB 2 1=2*m := by
  rw [fixed_weight,Fixed.Core.widthB,fixed_width,m]
  have hh := sqrt_pos.mpr (show 0<2*a by linarith only [ap])
  have hw := wp
  have hx := xp
  have hy := yp
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity) <;>
    simp only [mul_pow,sq_sqrt (show 0≤2*a by linarith only [ap]),Xsq,Ysq,W]
  · linear_combination (64*(1+2*a)^3)*aa
  · linear_combination -(64*(1+2*a)^3)*aa

lemma two_ref (p : ℝ) : leading 2 p = 1-K*p+2*m*p^(3/2:ℝ) := by
  rw [leading,show 2/2=(1:ℕ) by decide,fixed_factor,fixed_weight,K]

lemma zero_power (hx : 0<x) :
    Tendsto (fun p : ℝ => p^x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [Real.zero_rpow hx.ne'] using
    (Real.continuousAt_rpow_const 0 x (Or.inr hx.le)).continuousWithinAt (s:=Ioi 0) |>.tendsto


lemma deterministic_limit :
    Tendsto (fun p : ℝ => (detValue p 2-(1-K*p))/p^(3/2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (2*m)) := by
  have he : (fun p : ℝ => p^2) =o[𝓝[>] (0:ℝ)] (fun p => p^(3/2:ℝ)) := by
    apply (isLittleO_iff_tendsto' ?_).mpr
    · apply (zero_power (show (0:ℝ)<1/2 by norm_num)).congr'
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hh := mem_Ioi.mp hp
      rw [← Real.rpow_two,← Real.rpow_sub hh]
      norm_num
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact fun e => ((Real.rpow_pos_of_pos (mem_Ioi.mp hp) _).ne' e).elim
  have ht := ((Fixed.Core.Steps.deterministic (N:=2) le_rfl).1.trans_isLittleO he).tendsto_div_nhds_zero
  have hx := ht.add_const (2*m)
  rw [zero_add] at hx
  apply hx.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' := mem_Ioi.mp hp
  rw [two_ref]
  field_simp
  ring

end PL01.Family.Coin.Noise
