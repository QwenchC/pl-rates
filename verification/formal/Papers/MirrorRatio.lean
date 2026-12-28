import Papers.MirrorOrigin
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma gsq (hl : ℓ<1) (ht : |t|<1) : gamma ℓ t^2=rwgt ℓ t := by
  rw [gamma,div_pow,ws ht,vs hl ht]
  rfl

lemma gn (hl : ℓ<1) (ht : |t|<1) : gamma ℓ t^2*n ℓ t=w t := by
  rw [gsq hl ht,rwgt,div_mul_cancel₀ _ (npos hl ht).ne']

def slope (ℓ t : ℝ) := (1-ℓ)/n ℓ t

lemma slope_pos (hl : ℓ<1) (ht : |t|<1) : 0< slope ℓ t :=
  div_pos (sub_pos.mpr hl) (npos hl ht)

lemma e_id (hl : ℓ<1) (ht : |t|<1) : 1-ℓ*gamma ℓ t^2=slope ℓ t := by
  rw [gsq hl ht,rwgt,slope]
  have hn := npos hl ht
  field_simp
  unfold n w
  ring

lemma u_id (hl : ℓ<1) (ht : |t|<1) : 1-gamma ℓ t^2=slope ℓ t*t^2 := by
  rw [gsq hl ht,rwgt,slope]
  have hn := npos hl ht
  field_simp
  unfold n w
  ring

lemma h_id (hl : ℓ<1) (ht : |t|<1) : (1-ℓ)*gamma ℓ t^2=slope ℓ t*w t := by
  rw [gsq hl ht,rwgt,slope]
  ring

lemma sep (hl : ℓ<1) (ht : |t|<1) (hz : |z|<1) :
    (gamma ℓ t^2-gamma ℓ z^2)*n ℓ t*n ℓ z=(1-ℓ)*(z^2-t^2) := by
  calc
    _ = w t*n ℓ z-w z*n ℓ t := by
      linear_combination n ℓ z * gn hl ht - n ℓ t * gn hl hz
    _ = _ := by unfold n w;ring

lemma slide (hl : -1≤ℓ) (hh : ℓ<1) (ht : 0< t) (h : t≤z) (hz : z<1) :
    t*w z*(gamma ℓ t-gamma ℓ z)≤gamma ℓ z*(z-t) := by
  have he : |t|<1 := (abs_of_pos ht).trans_lt (h.trans_lt hz)
  have hf : |z|<1 := (abs_of_pos (ht.trans_le h)).trans_lt hz
  have hi : t*(z+t)*(1-ℓ)≤2*n ℓ t := by
    unfold n
    have htz : t*z≤1 := (mul_le_of_le_one_right ht.le hz.le).trans (h.trans hz.le)
    linarith only [htz,mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr h))
      (show 0≤1+ℓ by linarith only [hl])]
  have hd : 2*gamma ℓ z*(gamma ℓ t-gamma ℓ z)≤gamma ℓ t^2-gamma ℓ z^2 := by
    linarith only [sq_nonneg (gamma ℓ t-gamma ℓ z)]
  have hg := gp hh hf
  have hn := npos hh he
  have hm := npos hh hf
  apply le_of_mul_le_mul_left _ (show 0<2*gamma ℓ z*n ℓ t by positivity)
  rw [← gn hh hf]
  linear_combination (gamma ℓ z)^2 * (t*n ℓ t*n ℓ z*hd+
    t*sep hh he hf+(z-t)*hi)

end PL01.Family.PG.Transfer.Seed.Mirror
