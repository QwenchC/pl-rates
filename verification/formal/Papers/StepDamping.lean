import Papers.StepSizes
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

lemma allowance (R : Constants N) (δ τ : ℝ) :
    2*(δ/R.B)*(R.J*τ)+2*(δ/R.B)^2*R.Q^2 ≤ R.K*δ^2+R.κ*τ^2 := by
  rw [R.damping]
  have h : 0≤(δ*(R.J/R.B)-R.κ*τ)^2/R.κ := div_nonneg (sq_nonneg _) R.spent.le
  have he : (δ*(R.J/R.B)-R.κ*τ)^2/R.κ=
      (2*R.Q^2/R.B^2+(R.J/R.B)^2/R.κ)*δ^2+R.κ*τ^2-
      (2*(δ/R.B)*(R.J*τ)+2*(δ/R.B)^2*R.Q^2) := by
    have := R.Bp
    have := R.spent
    field_simp;ring
  exact sub_nonneg.mp (he ▸ h)

lemma coast_bound (hd : t∈Icc (0:ℝ) 1) :
    (1-t)^2*(1/2+t)≤1/2 := by
  nlinarith only [mul_le_mul_of_nonneg_left hd.2 (sq_nonneg t),sq_nonneg t]

namespace Scale
variable (d : Scale R δ A)
include d

lemma coast (hh : h∈Icc (1/2:ℝ) 1) (ha : 0≤a) (hm : a≤weight N/A-R.κ*τ^2) :
    (1-δ*R.B)^2*((2*h)^2*a) ≤ 2*h := by
  rw [d.share,Constants.mass] at hm
  have h₁ : h*a ≤ 1/2+δ*R.B := by
    linarith only [hm,mul_le_of_le_one_left ha hh.2,
      mul_nonneg R.spent.le (sq_nonneg τ),mul_nonneg R.Kp.le (sq_nonneg δ)]
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1-δ*R.B))).trans
    (coast_bound ⟨mul_nonneg d.pos.le R.Bp.le,d.small⟩)
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0≤h by linarith only [hh.1])]

end Scale

end PL01.Family.Coin.Fixed.Core.Steps
