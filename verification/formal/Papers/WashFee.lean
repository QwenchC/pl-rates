import Papers.FreeCoordinate
import Papers.ShieldAngle
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

open Sphere
def square (t : ℝ) := ENNReal.ofReal (t^2)
def fee (ν : ℝ) (J X : E) := ENNReal.ofReal (18/ν^2)*square ⟪ray J,ray X⟫
def allowance (ν : ℝ) (k : ℕ) := ENNReal.ofReal (18/ν^2)*ENNReal.ofReal (1/((k:ℝ)+2))

omit [FiniteDimensional ℝ E] in
lemma fee_large (hν : 0 < ν) (hJ : ‖J‖ ≤ 3) (ht : ¬ Tiny ν J X) : 2 ≤ fee ν J X := by
  have he : |⟪J,X⟫|=‖J‖*‖X‖*|⟪ray J,ray X⟫| := by
    calc
      _ = |⟪‖J‖ • ray J,‖X‖ • ray X⟫| := by rw [ray_restore,ray_restore]
      _ = _ := by rw [real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,
                    abs_norm,abs_norm,mul_assoc]
  have hh : ν ≤ 3*|⟪ray J,ray X⟫| := by
    by_contra! hv
    apply ht
    rw [Tiny,he]
    linarith only [mul_le_mul_of_nonneg_right hv.le (norm_nonneg X),
      mul_le_mul_of_nonneg_right hJ (mul_nonneg (norm_nonneg X) (abs_nonneg ⟪ray J,ray X⟫))]
  have hs := pow_le_pow_left₀ hν.le hh 2
  rw [mul_pow,sq_abs] at hs
  rw [fee,square,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_ofNat (n:=2)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hs]

lemma meas_square : Measurable square := by unfold square;fun_prop
lemma coords_sq (k : ℕ) :
    ∫⁻ z,square z ∂coords k=ENNReal.ofReal (1/((k:ℝ)+2)) := by
  have hi : Integrable (fun z : ℝ => z^2) (coords k) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
    filter_upwards [coords_support k] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg z)]
    nlinarith only [hz.1,hz.2]
  rw [←second_moment k,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg x)]
  rfl

end PL01.Family.Coin.Trails.Arc.Shield
