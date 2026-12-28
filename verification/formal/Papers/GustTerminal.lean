import Papers.GustCoarse
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

namespace Base
variable (H : Base D)
include H

lemma orth : ⟪D.C,D.out⟫=0 := H.out_orth

lemma initial_step :
    ‖D.mid+a • D.C₀‖^2 + D.slack + fee D.F D.x D.out +
      (D.F.f D.out-D.h)≤K+250000*D.r^2 := by
  simpa only [Ref.mid,Ref.slack,Ref.slopeC_zero,Ref.vector,Ref.slopeB_zero,Ref.row_zero,Ref.exit_zero,
    zero_mul,add_zero] using H.standard.telescoped H

lemma output_gap : D.F.f D.out-D.h ≤ 270012*D.coarse^2 := by
  have hl : 0≤D.slack := H.fees _ _
  linarith only [H.initial_step,H.z_low,H.rsq,hl,H.fees D.x D.out]

lemma close : ‖D.C-D.C₀‖ ≤ 800*D.coarse := by
  have hc : ‖D.C-D.C₀‖^2≤2*(D.F.f D.out-D.h) := H.minor.close H.orth
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) H.cp.le)
  linarith only [hc,H.output_gap,sq_nonneg D.coarse]

omit H in
lemma gap_move (F : Smooth E) (y o C R : E) (h : ℝ) (ho : ⟪C,o⟫=0) (hu : R=negGrad F o) :
    gap F h C y-fee F y o=
      F.f o-h+⟪C-R,tip F y-o-R⟫-‖C-R‖^2/2 := by
  rw [fee_gap,← hu,gap,gap,inner_sub_left,inner_sub_right,inner_sub_right,
    inner_sub_right,inner_sub_right,ho,norm_sub_sq_real,real_inner_self_eq_norm_sq]
  ring

lemma debt_high : D.debt D.C ≤ D.fieldCost+2000000*D.coarse := by
  have hm : ‖tip D.F D.y-D.out-D.C₀‖≤1500 := by
    linarith only [norm_sub_le (tip D.F D.y) D.out,norm_sub_le (tip D.F D.y-D.out) D.C₀,
      H.ty,H.out_norm,H.gc0]
  have h : gap D.F D.h D.C D.y-fee D.F D.y D.out≤2000000*D.coarse := by
    rw [gap_move D.F D.y D.out D.C D.C₀ D.h H.orth rfl]
    linarith only [(abs_le.mp (inner_abs H.close hm)).2,sq_nonneg ‖D.C-D.C₀‖,H.output_gap,H.csq,H.cp]
  rw [Ref.debt,Ref.fieldCost,Ref.trialCost,Ref.row_zero,Ref.exit_zero]
  linarith only [mul_le_mul_of_nonneg_left h ap.le,mul_le_mul_of_nonneg_right au.le H.cp.le]

lemma debt_low : D.fieldCost ≤ D.debt D.C+2000000*D.coarse := by
  have hm : ‖tip D.F D.y-D.out-D.C₀‖≤1500 := by
    linarith only [norm_sub_le (tip D.F D.y) D.out,norm_sub_le (tip D.F D.y-D.out) D.C₀,
      H.ty,H.out_norm,H.gc0]
  have h : fee D.F D.y D.out-gap D.F D.h D.C D.y≤2000000*D.coarse := by
    have he := gap_move D.F D.y D.out D.C D.C₀ D.h H.orth rfl
    have hh := H.standard.level
    rw [Ref.exit_zero] at hh
    linarith only [he,hh,(abs_le.mp (inner_abs H.close hm)).1,
      pow_le_pow_left₀ (norm_nonneg _) H.close 2,H.csq,H.cp]
  rw [Ref.debt,Ref.fieldCost,Ref.trialCost,Ref.row_zero,Ref.exit_zero]
  linarith only [mul_le_mul_of_nonneg_left h ap.le,mul_le_mul_of_nonneg_right au.le H.cp.le]

lemma prices : D.δ*D.debt D.C ≤ D.τ*(20000000*D.coarse^2) := by
  have hr := H.rp
  have hp := H.cp
  have hf := H.tc_nn
  have h₁ : D.r*(D.fieldCost+2000000*D.coarse)≤20000000*D.coarse^2 := by
    linarith only [H.square,mul_le_mul_of_nonneg_right H.larger hp.le,sq_nonneg D.r,sq_nonneg D.coarse]
  have hd := H.δp
  have ht := H.τp
  linear_combination D.δ*H.debt_high+(D.fieldCost+2000000*D.coarse)*H.ratio+D.τ*h₁

lemma total : ‖D.z‖^2+D.slack+D.tail ≤ K+250000*D.r^2 := by
  have hf := H.standard.bill_range H (H.gc.trans (by norm_num))
  linarith only [tel D H.orth,H.ref,(abs_le.mp hf).1]

lemma seed : K-(20012+6*2000000)*D.coarse^2 ≤ ‖D.z‖^2 :=
  H.path (by norm_num) (tested_C H.minor) (by linarith only [H.debt_high,H.tc_nn])

lemma bands : D.slack+D.tail≤20000000*D.coarse^2 := by
  linarith only [H.seed,H.total,H.rsq,sq_nonneg D.coarse]

end Base

end PL01.Family.Coin.Noise.Growth
