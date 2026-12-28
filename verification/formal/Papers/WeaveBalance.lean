import Papers.WeaveClear
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma out_id (h : B.Room T c t) :
    c*B.U T t*B.out T c t=B.U T t*(T t-t)+B.S t*(Ω p ℓ T t+B.U T t*B.j T t) := by
  rw [out,help]
  have hh := h.hu
  have hc := h.cp
  field_simp

lemma drop_id (h : B.Room T c t) :
    c*B.U T t*B.drop T c t=(c-B.S t)*excess B c T t := by
  have hb : (c-B.S t)*B.back T c t=T t-t := mul_div_cancel₀ _ (sub_pos.mpr h.sl).ne'
  have he : B.U T t*B.help T t=Ω p ℓ T t+B.U T t*B.j T t := by
    rw [help,mul_add,mul_div_cancel₀ _ h.hu.ne']
  rw [drop,excess]
  linear_combination c*he-out_id h+B.U T t*hb

lemma factor_id (h : B.Room T c t) :
    (B.v-t*B.S t)*((B.flow 1).t t/(1-(B.flow 1).t t))=t*B.S t := by
  change (B.v-t*B.S t)*(t*B.S t/B.v/(1-t*B.S t/B.v))=_
  have hv := B.vp'
  have hs := sub_pos.mpr h.angle
  have h' := sub_pos.mpr (show B.S t*t<B.v by rw [mul_comm];exact h.angle)
  field_simp

set_option maxHeartbeats 900000 in
lemma true_ps (h : B.Room T c t) (hs : 0≤crest B c T t) : B.good T c t := by
  have hv := sub_pos.mpr h.angle
  have hc := h.cp
  have hj : (B.v-t*B.S t)*B.j T t=1-t*T t := mul_div_cancel₀ _ hv.ne'
  have hf := factor_id h
  have hd : B.U T t*B.drop T c t=Ω p ℓ T t+B.U T t*B.j T t-B.U T t*B.out T c t := by
    rw [drop,help,mul_sub,mul_add,mul_div_cancel₀ _ h.hu.ne']
  rw [crest_eq h,← hj] at hs
  unfold good
  apply le_of_mul_le_mul_left _ (show 0<c*(B.v-t*B.S t)^2 by positivity)
  linarith only [hs,congrArg (fun x => B.v*(B.v-t*B.S t)*x) (out_id h),
    congrArg (fun x => c*(B.v-t*B.S t)*B.U T t*B.drop T c t*x) hf,
    congrArg (fun x => c*(B.v-t*B.S t)*t*B.S t*x) hd]

lemma drop_nn (h : B.Room T c t) (hs : 0≤excess B c T t) : 0≤B.drop T c t := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos h.cp h.hu)
  rw [drop_id h]
  exact mul_nonneg (sub_pos.mpr h.sl).le hs

lemma drop_zero (h : B.Room T c t) (hs : excess B c T t=0) : B.drop T c t=0 := by
  apply mul_left_cancel₀ (mul_pos h.cp h.hu).ne'
  rw [drop_id h,hs,mul_zero,mul_zero]

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
