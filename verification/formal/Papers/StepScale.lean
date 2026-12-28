import Papers.StepPlan
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

namespace Constants
variable (R : Constants N)

lemma Lp : 0<R.L := by linarith only [R.positive]
include R in
lemma wp : 1 ≤ weight N := weight_bound (by have := R.enough;omega)
lemma Bp : 0<R.B := R.central ▸ bpos R.enough _
lemma toll_pos (n : ℕ) : 0< toll R.L n := by unfold toll;have := R.Lp;positivity
lemma Jp : 0<R.J := by rw [R.cost]; have := R.Lp;have := R.toll_pos N;positivity
lemma Qp : 0<R.Q := by rw [R.lengths];have := R.Lp;have := R.Jp;positivity
lemma Kp : 0<R.K := by rw [R.damping];have := R.Qp;have := R.Bp;have := R.spent;positivity
lemma rate_bound : R.β ≤ 1/4 := by
  linarith only [R.slow,mul_le_mul_of_nonneg_right R.positive R.rate.le]

def mass (δ : ℝ) := 1/2+R.B*δ-R.K*δ^2
def amp (δ : ℝ) := weight N/R.mass δ

@[simp] lemma mass_zero : R.mass 0=1/2 := by simp [mass]
@[simp] lemma amp_zero : R.amp 0=2*weight N := by rw [amp,mass_zero];ring

end Constants

structure Scale (R : Constants N) (δ A : ℝ) : Prop where
  pos : 0<δ
  unit : 1≤A
  top : 2*A≤R.L
  share : weight N/A=R.mass δ
  cap : weight N/A≤1
  far : weight N/A-R.κ*R.η^2≤1/2
  small : δ*R.B ≤ 1
  budget : δ^2*(A*weight N) ≤ 1/2

end PL01.Family.Coin.Fixed.Core.Steps
