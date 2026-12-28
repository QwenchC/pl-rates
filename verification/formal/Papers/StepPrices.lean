import Papers.StepGlobal
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

def past (n : ℕ) := (n:ℝ)+half
def bill (A : ℝ) (n : ℕ) := A*past n
def liftH (δ A : ℝ) (n : ℕ) := 1-δ^2*bill A n
def goal (δ A : ℝ) (N : ℕ) := 1-δ^2*(A*weight N)

lemma half_pos : 0<half := by linarith only [mid.1]
lemma half_inv : half⁻¹=2*half := by
  apply inv_eq_of_mul_eq_one_right
  linarith only [half_sq]

lemma past_next (n : ℕ) : past (n+1)=past n+1 := by simp [past];ring

lemma past_last (h : n+1=N) : weight N=past n+half := by
  subst N
  simp [past,weight];ring

lemma past_nn (n : ℕ) : 0 ≤ past n := by unfold past;have := half_pos;positivity

lemma past_mono (h : i≤j) : past i≤past j := by unfold past;gcongr

lemma past_le (h : i<N) : past i ≤ weight N := by
  have hb : (i:ℝ)+1≤N := by exact_mod_cast h
  unfold past weight
  linarith only [hb,half_pos]

lemma bill_nn (ha : 0<A) (n : ℕ) : 0≤bill A n := mul_nonneg ha.le (past_nn n)

lemma bill_next (A : ℝ) (n : ℕ) : bill A (n+1)=bill A n+A := by
  rw [bill,bill,past_next];ring

lemma height_le (ha : 0<A) (h : i≤j) (δ : ℝ) : liftH δ A j≤liftH δ A i := by
  unfold liftH bill
  gcongr
  exact past_mono h

lemma last_cost (h : n+1=N) (A : ℝ) : A*weight N=bill A n+(A/half)/2 := by
  rw [past_last h,bill,div_eq_mul_inv A,half_inv];ring

end PL01.Family.Coin.Fixed.Core.Steps
