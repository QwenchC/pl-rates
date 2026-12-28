import Papers.MirrorMix
import Papers.MirrorRatio
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
namespace Forms
def ker (m y : ℝ) := y^2-m*y^2*(1-y^2)*(1+m*y^2+m^2*y^4)
def prim (g m y : ℝ) := y-(1-g)*(y^3/3-m*(y^3/3-y^5/5)-m^2*(y^5/5-y^7/7)-m^3*(y^7/7-y^9/9))

lemma rem (hy : |y|≤1) (m : ℝ) :
    y^2*(1-m)≤ker m y*(1-m*y^2) := by
  have ht : 0≤1-y^2 := by nlinarith only [(abs_le.mp hy).1,(abs_le.mp hy).2]
  unfold ker
  linear_combination m^4*y^8*ht

lemma prim_ends (g m : ℝ) : prim g m 1 - prim g m (-1) = 2*avg g m := by
  unfold prim avg
  ring

set_option maxHeartbeats 600000 in
lemma prim_deriv (g m y : ℝ) :
    HasDerivAt (prim g m) (1-(1-g)*ker m y) y := by
  have H := hasDerivAt_id' y
  have d (k : ℕ) := (H.pow k).div_const (k:ℝ)
  have ha := (d 3).sub (((d 3).sub (d 5)).const_mul m)
  have hb := ha.sub (((d 5).sub (d 7)).const_mul (m^2))
  have hc := hb.sub (((d 7).sub (d 9)).const_mul (m^3))
  convert! H.sub (hc.const_mul (1-g)) using 1
  unfold ker
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma ker_bound (hl : ℓ<1) (ht : 0< t) (hu : t<1) (hy : |y|≤1) :
    1-(1-gamma ℓ t)*ker (ℓ*t^2) y≤gamma ℓ (t*y) := by
  have hh : |t|<1 := (abs_of_pos ht).trans_lt hu
  have hm : |t*y|≤ t := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hy
  have hs := hm.trans_lt hu
  have h1 := sub_nonneg.mpr (Cutoff.gamma_le hl hh)
  have h2 := sub_nonneg.mpr (Cutoff.gamma_le hl hs)
  have hg := gp hl hh
  have hn := npos hl hs
  have he : (1-gamma ℓ (t*y)^2)*n ℓ (t*y)=(1-gamma ℓ t^2)*y^2*n ℓ t := by
    calc
      _ = (n ℓ (t*y)-w (t*y)) := by rw [sub_mul,one_mul,gn hl hs]
      _ = (n ℓ t-w t)*y^2 := by unfold n w;ring
      _ = _ := by rw [← gn hl hh];ring
  have ha := rem hy (ℓ*t^2)
  rw [show 1-ℓ*t^2*y^2=n ℓ (t*y) by unfold n;ring] at ha
  change y^2*n ℓ t≤_ at ha
  have hb := Orbit.gamma_min hl hu (abs_le.mp hm)
  apply le_of_mul_le_mul_right _ (show 0<(1+gamma ℓ t)*n ℓ (t*y) by positivity)
  linear_combination he+(1-gamma ℓ t)*(1+gamma ℓ t)*ha+
    (1-gamma ℓ (t*y))*n ℓ (t*y)*hb

end Forms
end PL01.Family.PG.Transfer.Seed.Mirror
