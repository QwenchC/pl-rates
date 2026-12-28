import Papers.NettleBase
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {t s u v x : ℝ} {b : Bool}
namespace Slide
variable (H : Y.Good)
include H

lemma linked (off : Bool) : Linked off (row Y 0) := by
  have h₀ : move Y 0 0=Y.x := by rw [first,add_zero]
  have h₁ : ContinuousAt (move Y 0) 0 := by unfold move;fun_prop
  have hh : ∀ᶠ t in 𝓝 (0:ℝ),move Y 0 t∈Ioo 0 Y.B :=
    h₁ (Ioo_mem_nhds (h₀.symm ▸ H.x0) (h₀.symm ▸ H.xB))
  have hp : ∀ᶠ t in 𝓝 (0:ℝ),(row Y 0 t).Proper := by
    filter_upwards [hh] with t ht
    let x := move Y 0 t
    have hx : x∈Ioo 0 Y.B := ht
    have hs : x^2<Y.B := by
      rw [sq]
      exact (mul_lt_of_lt_one_right hx.1 (hx.2.trans H.B1)).trans hx.2
    have hg : (node Y x).Good Y.z := ⟨H.B,hs,hx.2.trans H.B1,H.z,H.beta⟩
    have he : Y.S=(node Y x).S (Y.row false) := by
      unfold Node.S
      rw [radius]
      exact (show Y.S=(Y.R2-Y.r2)/(2*Y.e^2) from by
        have hd : Y.R2=Y.r2+2*Y.e^2*Y.S := (H.frame false).total
        rw [hd,add_sub_cancel_left,mul_div_cancel_left₀ _ (mul_pos two_pos (sq_pos_of_pos H.pos)).ne'])
    exact ⟨hg,hx.2.le,H.t,(fixed_length H x).symm,(radius Y x).symm,he,
      (Raw.loss_eq H).trans (fixed_fee H x).symm,price H x false⟩
  refine ⟨⟨?_,?_,differentiableAt_const _,differentiableAt_const _,differentiableAt_const _,
    Eventually.of_forall (fun _ => price H _ off)⟩,hp⟩
  · change node Y (move Y 0 0)=_
    rw [h₀];rfl
  change DifferentiableAt ℝ (move Y 0) 0
  unfold move;fun_prop

omit H in
lemma flow (Y : Alpha.Data) (s t : ℝ) : Flow (path Y s) t := by
  refine ⟨?_,continuousAt_const,continuousAt_const,continuousAt_const⟩
  change ContinuousAt (move Y s) t
  unfold move;fun_prop
end Slide

end PL01.Family.TwoQuery.Slate.Motion
