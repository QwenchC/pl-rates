import Papers.TransferEntries
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

lemma dw (ht : |t|<1) : HasDerivAt W (-t/W t) t := by
  unfold W
  have h : HasDerivAt w (-2*t) t := by
    unfold w
    convert! (((hasDerivAt_id' t).pow 2).const_sub 1) using 1;ring
  convert! h.sqrt (wpos ht).ne' using 1;ring

lemma dv (hl : ℓ<1) (ht : |t|<1) : HasDerivAt (V ℓ) (-ℓ*t/V ℓ t) t := by
  unfold V
  have h : HasDerivAt (n ℓ) (-2*ℓ*t) t := by
    unfold n
    convert! ((((hasDerivAt_id' t).pow 2).const_mul ℓ).const_sub 1) using 1;ring
  convert! h.sqrt (npos hl ht).ne' using 1;ring

lemma diff (hl : ℓ<1) (ht : |t|<1) : V ℓ t^2-ℓ*W t^2=1-ℓ := by rw [ws ht,vs hl ht];ring

namespace Frame
variable (L : Frame p ℓ)
lemma ddiag (ht : |t|<1) :
    HasDerivAt L.diag (p*L.top t/w t+L.bot t/n ℓ t) t := by
  have hw := wp ht
  have hv := vp L.lt ht
  convert! (((L.fst.dx t ht).mul (L.snd.dy t ht)).add
    ((L.fst.dy t ht).mul (L.snd.dx t ht))) using 1
  rw [show w t=W t^2 from (ws ht).symm,
      show n ℓ t=V ℓ t^2 from (vs L.lt ht).symm,top,bot,Transfer.B,Transfer.C]
  field_simp
  ring

lemma dtop (ht : |t|<1) :
    HasDerivAt L.top (2*L.diag t/n ℓ t+t*(1-ℓ)*L.top t/(w t*n ℓ t)) t := by
  have hw := wp ht
  have hv := vp L.lt ht
  convert! ((((L.fst.dx t ht).const_mul 2).mul (L.snd.dx t ht) |>.mul
    (dv L.lt ht)).div (dw ht) hw.ne') using 1
  rw [show w t=W t^2 from (ws ht).symm,
      show n ℓ t=V ℓ t^2 from (vs L.lt ht).symm,top,diag,Transfer.B,← diff L.lt ht]
  simp only [Pi.mul_apply]
  field_simp
  ring

lemma dbot (ht : |t|<1) :
    HasDerivAt L.bot (2*p*L.diag t/w t-t*(1-ℓ)*L.bot t/(w t*n ℓ t)) t := by
  have hw := wp ht
  have hv := vp L.lt ht
  convert! ((((L.fst.dy t ht).const_mul 2).mul (L.snd.dy t ht) |>.mul
    (dw ht)).div (dv L.lt ht) hv.ne') using 1
  rw [show w t=W t^2 from (ws ht).symm,
      show n ℓ t=V ℓ t^2 from (vs L.lt ht).symm,bot,diag,Transfer.C,← diff L.lt ht]
  simp only [Pi.mul_apply]
  field_simp
  ring
end Frame
end PL01.Family.PG.Transfer
