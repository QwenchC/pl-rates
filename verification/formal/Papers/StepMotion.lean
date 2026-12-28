import Papers.StepSpeed
import Papers.StepCap
import Papers.StepReward
import Papers.TrailPlane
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

open Trails

omit [FiniteDimensional ℝ E]
namespace Approx
variable (H₀ : Approx R P G v A τ N)
include H₀

lemma motion (d : Scale R δ A) (hi : i<N) (ht : 0≤τ) (he : τ≤R.η)
    (hm : ‖v‖^2≤weight N/A-R.κ*τ^2) :
    Motion (δ^2) (δ*R.B) (Trails.level (δ^2) (-bill A i)) (0:E) v (adjust R G v τ i) := by
  have hh : Trails.level (δ^2) (-bill A i)∈Icc (1/2:ℝ) 1 := by
    rw [Trails.level,mul_neg,← sub_eq_add_neg]
    exact d.floor hi
  have hv : ‖v‖^2≤1 := by
    linarith only [hm,d.cap,mul_nonneg R.spent.le (sq_nonneg τ)]
  refine ⟨sq_pos_of_pos d.pos,⟨mul_pos d.pos R.Bp,d.small⟩,by linarith only [hh.1],
    ?_,?_,by simp,by simp⟩
  · simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    simpa only [mul_pow] using d.coast hh (sq_nonneg _) hm
  have hh₁ : 2*δ^2/(δ*R.B)=2*δ/R.B := by have := d.pos;have := R.Bp;field_simp
  rw [tipVel,hh₁,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have h := d.velocity hh (sq_nonneg _) hm
    (pow_le_pow_left₀ (norm_nonneg _) (H₀.capped hi ht he hv) 2) (H₀.useful hi ht hv)
  linarith only [h]

end Approx

end PL01.Family.Coin.Fixed.Core.Steps
