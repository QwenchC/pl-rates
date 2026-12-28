import Papers.NoiseSlope
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

lemma strict_tangent (hx : r₀<x) : L*x-g₀*x^4 < C := by
  have hr := rpos
  have hg := gp
  have hs := sq_pos_of_pos (sub_pos.mpr hx)
  have hu : 0 < x^2+2*r₀*x+3*r₀^2 := by nlinarith only [sq_nonneg (x+r₀),sq_pos_of_pos hr]
  unfold C
  linear_combination g₀*(x-r₀)^2*hu+(3*r₀/4-x)*cube

lemma cap (hc : 0≤c) (he : H c=C+c*B) : (B-slope)*c ≤ C/3 := by
  have hp : g₀*r₀^4=C/3 := by rw [C,← cube];ring
  by_contra! h
  have hu := hp.trans_lt h
  have hx : 0≤(B-slope)*c/g₀ :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr slope_lt.le) hc) gp.le
  let r := ((B-slope)*c/g₀)^(1/4:ℝ)
  have hr : g₀*r^4=(B-slope)*c := by rw [show r^4=_ from fourth hx,mul_div_cancel₀ _ gp.ne']
  have hz : r₀<r := by
    by_contra! e
    have h0 : 0≤r := by unfold r;positivity
    linarith only [hr,hu,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 e 4) gp.le]
  have ht := cut hc hz.le hr.ge
  linarith only [he,ht,strict_tangent hz,hr]

lemma limit_upper (hc : 0≤c) (he : H c=C+c*B) : c<47 := by
  have hb : 255/1000 ≤ B-slope := by linarith only [constants.2.1.1,slope_hi]
  linarith only [cap hc he, mul_le_mul_of_nonneg_right hb hc,constants.1.2]

lemma left (he : H c=C+c*B) (hx : 0≤x) (hxc : x≤c) :
    H x=C+x*B := by
  have h := H_lipschitz hx hxc
  linarith only [he,h,H_le hx]

end PL01.Family.Coin.Noise
