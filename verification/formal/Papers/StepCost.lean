import Papers.StepWitness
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

def err (R : Constants N) := (4*R.B^2+2*R.K)*R.L*weight N
lemma err_pos (R : Constants N) : 0<err R := by
  have hw := zero_lt_one.trans_le R.wp
  have := R.Kp
  have := R.Lp
  unfold err;positivity

lemma Scale.approx (d : Scale R δ A) :
    expansion N (N/2) δ-err R*δ^4 ≤ goal δ A N := by
  have hw := zero_lt_one.trans_le R.wp
  have hl : A*weight N=2*weight N^2-4*R.B*δ*weight N^2+
      (4*R.B^2+2*R.K-4*R.B*R.K*δ)*A*weight N*δ^2 := by
    have hh := (div_eq_iff d.Ap.ne').mp d.share
    rw [Constants.mass] at hh
    linear_combination (4*R.B*δ-2)*weight N*hh
  have h₁ := mul_le_mul_of_nonneg_right (show 4*R.B^2+2*R.K-4*R.B*R.K*δ ≤ 4*R.B^2+2*R.K by
    exact sub_le_self _ (by have := R.Bp;have := R.Kp;have := d.pos;positivity)) d.Ap.le
  have h₂ := mul_le_mul_of_nonneg_left d.short (show 0≤4*R.B^2+2*R.K by have := R.Kp;positivity)
  rw [goal,hl,expansion,← R.central,err]
  linarith only [mul_le_mul_of_nonneg_right (h₁.trans h₂) (mul_nonneg hw.le (pow_nonneg d.pos.le 4))]

end PL01.Family.Coin.Fixed.Core.Steps
