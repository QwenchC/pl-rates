import Papers.NettleSetup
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

lemma valid (hx : x∈Icc Y.x Y.B) : (node Y x).Good Y.z := by
  have hx₀ := H.x0.trans_le hx.1
  have hx₁ := hx.2.trans_lt H.B1
  have h : x^2<Y.B := by rw [sq];exact (mul_lt_of_lt_one_right hx₀ hx₁).trans_le hx.2
  exact ⟨H.B,h,hx₁,H.z,H.beta⟩
lemma fixed_length (x : ℝ) : (node Y x).l Y.z=Y.l := by
  change √(Y.t^2+1/Y.z^2)=_
  rw [H.z2,← H.l_eq,Real.sqrt_sq H.l0.le]
lemma fixed_fee (x : ℝ) : (node Y x).J₂ Y.z=Y.J2 := by
  rw [Node.J₂,fixed_length H]
  exact H.J2
omit H in
lemma radius (Y : Alpha.Data) (x : ℝ) : (node Y x).r2=Y.r2 := by
  change 1/(1/Y.B+Y.beta^2)=1/(1/Y.B+Y.beta*Y.beta)
  rw [sq]
lemma price (x : ℝ) (off : Bool) : (node Y x).before (Y.row off) := by
  change (node Y x).r2/2-(node Y x).J₂ Y.z=Y.q
  rw [radius,fixed_fee H];rfl
lemma proper (hx : x∈Icc Y.x Y.B) : (atX Y x).Proper := by
  refine ⟨valid H hx,hx.2,H.t,(fixed_length H x).symm,(radius Y x).symm,?_,?_,price H x false⟩
  · change Y.S=(Y.R2-(node Y x).r2)/(2*Y.e^2)
    rw [radius]
    have he : Y.R2=Y.r2+2*Y.e^2*Y.S := (H.frame false).total
    rw [he,add_sub_cancel_left,mul_div_cancel_left₀ _ (mul_pos two_pos (sq_pos_of_pos H.pos)).ne']
  · exact (Raw.loss_eq H).trans (fixed_fee H _).symm
omit H in
lemma interval (_hs : 0≤ s) (he : Y.x+s≤Y.B) (ht : t∈Icc (0:ℝ) 1) :
    Y.x+s≤ move Y s t ∧ move Y s t≤Y.B := by
  have hh : 0≤Y.B-Y.x-s := by linarith
  unfold move
  constructor
  · linarith [mul_nonneg hh ht.1]
  linarith [mul_le_of_le_one_right hh ht.2]
omit H in
lemma between (hs : 0≤ s) (he : Y.x+s≤Y.B) (ht : t∈Icc (0:ℝ) 1) :
    move Y s t∈Icc Y.x Y.B := by
  obtain ⟨h,h'⟩ := interval (Y:=Y) hs he ht
  exact ⟨(le_add_of_nonneg_right hs).trans h,h'⟩
end Slide

end PL01.Family.TwoQuery.Slate.Motion
