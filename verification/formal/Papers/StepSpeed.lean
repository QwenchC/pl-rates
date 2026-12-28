import Papers.StepDamping
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

namespace Scale
variable (d : Scale R δ A)
include d

lemma velocity (hh : h∈Icc (1/2:ℝ) 1) (ha : 0≤a) (hm : a≤weight N/A-R.κ*τ^2)
    (hb : b≤R.Q^2) (hw : R.B^2/2-R.J*τ ≤ w) :
    (2*h)^2*a - 2*((2*h)*(2*δ/R.B)*w)+(2*δ/R.B)^2*b ≤ 2*h := by
  rw [d.share,Constants.mass] at hm
  have hd := div_pos d.pos R.Bp
  have he : 2*(δ/R.B)*(R.B^2/2)=R.B*δ := by have := R.Bp;field_simp
  have hp : 0≤h := by linarith only [hh.1]
  have hs : h*a-2*(δ/R.B)*w+2*(δ/R.B)^2*R.Q^2 ≤ 1/2 := by
    linarith only [hm,he,mul_le_of_le_one_left ha hh.2,allowance R δ τ,
      mul_le_mul_of_nonneg_left hw hd.le]
  have hQ := mul_le_mul_of_nonneg_left hh.1 (mul_nonneg (sq_nonneg (δ/R.B)) (sq_nonneg R.Q))
  rw [show 2*δ/R.B=2*(δ/R.B) by ring]
  linarith only [mul_le_mul_of_nonneg_left hs hp,hQ,
    mul_le_mul_of_nonneg_left hb (sq_nonneg (δ/R.B))]

end Scale

end PL01.Family.Coin.Fixed.Core.Steps
