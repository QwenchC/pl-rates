import Papers.Matched
/-! Exact first-order interpolation between the two models. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} {Y : E} 
variable {K L : ℝ}
variable {σ ε : ℝ}

def avg (F J : Smooth E) (t : ℝ) (z : E) := (1-t)*F.f z+t*J.f z
def field (F J : Smooth E) (t : ℝ) (z : E) := (1-t) • F.g z+t • J.g z

lemma avg_grad (F J : Smooth E) (t : ℝ) (z : E) :
    HasGradientAt (avg F J t) (field F J t z) z :=
  grad_add (scalar_grad (F.grad z) _) (scalar_grad (J.grad z) _)

lemma linear_relief {A B Z : ℝ} (hZ : 0 ≤ Z) (hc : c ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc 0 (c/32)) (ha : 0 ≤ A) (hb : -4*Z ≤ B) (h : c*Z ≤ max A B) :
    c*t*Z ≤ (1-t)*A + t*B := by
  have h1 : t ≤ 1 := by linarith only [ht.2,hc.2]
  have h2 : c*t ≤ t := by nlinarith [hc.2,ht.1]
  rcases le_max_iff.mp h with he|he
  · have hu : c*t ≤ (1-t)*c-4*t := by linarith only [ht.2,h2,ht.1]
    linarith only [mul_le_mul_of_nonneg_right hu hZ,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left hb ht.1]
  linarith only [mul_nonneg (sub_nonneg.mpr h1) ha,mul_le_mul_of_nonneg_left he ht.1]

namespace Matched
variable (D : Matched F J o x p ℓ H Q c σ R Y θ)
include D

lemma upper (ht : t ∈ Icc (0:ℝ) 1) (y : E) : avg F J t y ≤ ‖y-o‖^2/2 := by
  unfold avg
  linarith only [mul_le_mul_of_nonneg_left (D.pad.upper y) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (D.other.upper y) ht.1]

lemma jnn (y : E) : 0 ≤ J.f y := by
  have hh := D.other.low o y
  rw [D.other.zero,D.other.grad0,inner_zero_left] at hh
  linarith only [hh]

lemma nn (ht : t ∈ Icc (0:ℝ) 1) (y : E) : 0 ≤ avg F J t y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (D.pad.nn _)) (mul_nonneg ht.1 (D.jnn _))

lemma grad_bound (y : E) : ‖F.g y‖ ≤ ‖y-o‖ := by simpa only [D.pad.zero,sub_zero] using F.lip y o

lemma room_lb (y : E) : -4*‖y-o‖^2 ≤ room F p o y := by
  have hh : ‖F.g y-(y-o)‖ ≤ 2*‖y-o‖ :=
    (norm_sub_le _ _).trans (by linarith only [D.grad_bound y])
  unfold room
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,
    mul_nonneg (sub_nonneg.mpr D.pad.hp.2.le) (sq_nonneg ‖y-o‖)]

lemma price (y : E) :
    room F p o y - c/4*‖y-o‖^2 ≤ 2*⟪F.g y,J.g y⟫-‖F.g y‖^2-2*p*J.f y := by
  have hi := (abs_le.mp ((abs_real_inner_le_norm (F.g y) (J.g y-(y-o))).trans
    (mul_le_mul (D.grad_bound y) (D.other.close y) (norm_nonneg _) (norm_nonneg _)))).1
  rw [inner_sub_right] at hi
  rw [room,norm_sub_sq_real (F.g y) (y-o)]
  linarith only [hi,mul_le_mul_of_nonneg_left (D.other.upper y) D.pad.hp.1.le]

lemma test (ht : t ∈ Icc 0 (c/32)) (y : E) :
    2*(p+c*t/2)*avg F J t y ≤ ‖field F J t y‖^2 := by
  have hu := linear_relief (sq_nonneg _) D.cpos ht (sub_nonneg.mpr (D.pad.pl y)) (D.room_lb y)
    (D.pad.room y)
  have hh := D.upper (t:=t) ⟨ht.1,by linarith only [ht.2,D.cpos.2]⟩ y
  have hq := mul_le_mul_of_nonneg_left hh (mul_nonneg D.cpos.1.le ht.1)
  have hn := mul_nonneg (sq_nonneg t) (sq_nonneg ‖F.g y-J.g y‖)
  rw [norm_sub_sq_real] at hn
  unfold avg field
  unfold avg at hq
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  linarith only [hu,mul_le_mul_of_nonneg_left (D.price y) ht.1,hq,hn,
    mul_nonneg (mul_nonneg D.cpos.1.le ht.1) (sq_nonneg ‖y-o‖)]
end Matched

end PL01.Family.Ties
