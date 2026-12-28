import Papers.CutoffBounds
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Cutoff
variable {u v d e g h j a b : ℝ}

def pivot (q : ℝ) := max (7*q) (15*q-7)/8
lemma pivot_le (D : Polys.Zone q y ℓ) : pivot q≤(1+ℓ)*q/2 := by
  have h1 := mul_le_mul_of_nonneg_right D.hl D.hq
  rw [pivot,div_le_iff₀ (by norm_num : (0:ℝ)<8)]
  exact max_le (by linarith) (by linarith [D.corner])

lemma convex (a b x : ℝ) (he : 0≤x) (hu : x≤1) (hs : (a+b)/2≤1) :
    (1-(a+b)/2*x)^2*((1-a)*(1-b))≤(1-(a+b)/2)^2*((1-a*x)*(1-b*x)) := by
  have hv : 0≤1+x-(a+b)*x := by linarith only [hu,mul_le_mul_of_nonneg_right hs he]
  have hh := mul_nonneg (mul_nonneg (sq_nonneg (a-b)) (sub_nonneg.mpr hu)) hv
  linear_combination hh/4

lemma mean (D : Polys.Zone (z^2) y ℓ) (hl : ℓ<1) (hz : 0<z) (hu : z<1) :
    R ℓ z*(1-pivot (z^2)*y^2)≤R ℓ (z*y)*(1-pivot (z^2)) := by
  have h : |z|<1 := (abs_of_pos hz).trans_lt hu
  have hy : |y|≤1 := abs_le.mpr D.hy
  have ht : |z*y|<1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans_lt h
  have hh := (pow_le_pow_left₀ (abs_nonneg _) hy 2)
  rw [sq_abs,one_pow] at hh
  let a := (z^2+ℓ*z^2)/2
  have ha : pivot (z^2)≤a := (pivot_le D).trans_eq (by unfold a;ring)
  have hb : a<1 := by unfold a;linarith only [D.hu,mul_lt_of_lt_one_left hz hl,
    mul_le_of_le_one_left (sq_nonneg z) hl.le]
  have h1 : 0<1-a*y^2 := by
    rcases lt_or_eq_of_le hh with h'|h'
    · linarith only [h',mul_le_mul_of_nonneg_right hb.le (sq_nonneg y)]
    rw [h',mul_one];exact sub_pos.mpr hb
  have hr := Rp hl ht
  have hp : R ℓ z*(1-a*y^2)≤R ℓ (z*y)*(1-a) := by
    apply le_of_sq_le_sq _ (mul_pos hr (sub_pos.mpr hb)).le
    rw [mul_pow,mul_pow,R_sq hl h,R_sq hl ht]
    unfold n w a
    linarith only [convex (z^2) (ℓ*z^2) (y^2) (sq_nonneg _) hh hb.le]
  apply le_of_mul_le_mul_right _ h1
  have h2 : 0≤1-pivot (z^2)*y^2 := by linarith only [h1,mul_le_mul_of_nonneg_right ha (sq_nonneg y)]
  have h3 := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hh)
  linarith only [mul_le_mul_of_nonneg_right hp h2,mul_nonneg hr.le h3]
end Cutoff
end PL01.Family.PG.Transfer
