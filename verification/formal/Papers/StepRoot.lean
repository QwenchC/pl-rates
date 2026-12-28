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

def liftSq (A β z t : ℝ) := A+2*A*β*z+β*(1-β)*t^2

namespace Scale

variable {R : Constants N}
variable (d : Scale R δ A)
include d

lemma dot_cost (ht : t≤1) (hz : |z|≤ t) :
    |2*A*R.β*z+R.β*t^2| ≤ t := by
  apply (abs_add_le _ _).trans
  have hp := R.rate
  have ha := d.Ap
  have hn := (abs_nonneg _).trans hz
  rw [abs_mul,abs_of_nonneg (show 0≤2*A*R.β by positivity),abs_of_nonneg (show 0≤R.β*t^2 by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hz (show 0≤2*A*R.β by positivity)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_of_le_one hn ht (by decide : 2≠(0:ℕ))) hp.le
  linarith only [h1,h2,mul_le_mul_of_nonneg_right d.slow hn,
    mul_le_mul_of_nonneg_right R.rate_bound hn,hn]

lemma root_bounds (ht : t≤1) (hz : |z|≤ t) :
    0 < liftSq A R.β z t ∧ liftSq A R.β z t ≤ 2*A := by
  have h1 := abs_le.mp hz
  have h2 := R.rate
  have h3 := R.rate_bound
  have h4 := d.Ap
  have h5 := mul_le_mul_of_nonneg_left
    (show -1 ≤ z by linarith only [h1.1,ht]) (show 0≤A*R.β by positivity)
  unfold liftSq
  constructor
  · linarith only [h5,d.unit,d.slow,
      mul_nonneg (mul_nonneg h2.le (show 0≤1-R.β by linarith only [h3])) (sq_nonneg t)]
  linarith only [(abs_le.mp (d.dot_cost ht hz)).2,mul_nonneg (sq_nonneg R.β) (sq_nonneg t),
    d.unit,ht]

lemma reduction (ht : t≤1) (hz : |z|≤ t) :
    ((1+R.β*z)/√(liftSq A R.β z t))^2 ≤ 1/A-R.κ*t^2 := by
  have hb := d.root_bounds ht hz
  have hp := d.Ap
  have hc := R.rate
  have hj := R.spent
  have hl : A*liftSq A R.β z t ≤ 2*R.L^2 := by
    have ht := pow_le_pow_left₀ hp.le d.short 2
    linarith only [ht,mul_le_mul_of_nonneg_left hb.2 hp.le]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hu
  rw [div_pow,sq_sqrt hb.1.le,div_le_iff₀ hb.1]
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc,mul_sub,show A*(1/A)=1 by field_simp]
  have hlt : R.κ*(A*liftSq A R.β z t) ≤ R.β/2 := by
    linarith only [R.clip,mul_le_mul_of_nonneg_left hl hj.le]
  unfold liftSq at *
  linarith only [mul_le_mul_of_nonneg_left hu (show 0≤A*R.β^2 by positivity),
    mul_le_mul_of_nonneg_right hlt (sq_nonneg t),
    mul_le_mul_of_nonneg_right d.slow (show 0≤R.β*t^2 by positivity),
    mul_le_mul_of_nonneg_right R.rate_bound (show 0≤R.β*t^2 by positivity),
    mul_nonneg hc.le (sq_nonneg t)]
end Scale

end PL01.Family.Coin.Fixed.Core.Steps
