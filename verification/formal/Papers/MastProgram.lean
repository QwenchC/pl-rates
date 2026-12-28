import Papers.MastCont
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

abbrev Directions (N : ℕ) := Mat N × Mat N
def symmetric (M : Mat N) := fun i j => if i=j then M i i else offMat M i j
def shiftM (B : Slot N) (x : Directions N) := matrix B+symmetric x.1
def shiftD (B : Slot N) (x : Directions N) := table B+x.2
def profile (B : Slot N) (k : ℕ) (x : Directions N) :=
  panel k (shiftD B x) (shiftM B x)
def startE (B : Slot N) (k : ℕ) (δ : ℝ) (x : Directions N) :=
  1-δ^2*debitAt k (shiftD B x) (shiftM B x)
def expense (B : Slot N) (x : Directions N) := meanLoss (shiftD B x) (shiftM B x)
def barrier (B : Slot N) (R : Device N k) (δ : ℝ) (x : Directions N) :=
  height R (δ,profile B k x)
def testF (B : Slot N) (R : Device N k) (δ : ℝ) (x : Directions N) :=
  (√(2*startE B k δ x)-√(2*barrier B R δ x))/√2

lemma symmetric_row (P : Mat N) : symm (symmetric P) := by
  intro i j
  by_cases h : i=j
  · rw [h]
  rw [symmetric,symmetric,ite_eq_right h,ite_eq_right (Ne.symm h),off_mirror P]

lemma shift_symm (B : Slot N) (x : Directions N) : symm (shiftM B x) := by
  intro i j
  simp only [shiftM,Pi.add_apply,symmetric_row _ i j,matrix]
  rw [matrix_symm _ _ i j]

lemma clean_profile (B : Slot N) (k : ℕ) (x : Directions N) : Clean k (profile B k x) :=
  ⟨shift_symm B x,gap_pin _ _ _⟩

@[simp] lemma symmetric_zero (N : ℕ) : symmetric (0:Mat N)=0 := by
  funext i j
  simp [symmetric,offMat]
@[simp] lemma shiftM_zero (B : Slot N) (D : Mat N) : shiftM B (0,D)=matrix B := by
  simp [shiftM]
@[simp] lemma shiftD_zero (B : Slot N) (M : Mat N) : shiftD B (M,0)=table B := by
  simp [shiftD]
@[simp] lemma profile_zero (B : Slot N) (k : ℕ) : profile B k 0=issue k B := by
  change profile B k (0,0)=_
  rw [profile,shiftM_zero,shiftD_zero];rfl

lemma shiftM_cda (B : Slot N) : ContDiffAt ℝ ω (shiftM B) 0 := by
  unfold shiftM symmetric
  fun_prop
lemma shiftD_cda (B : Slot N) : ContDiffAt ℝ ω (shiftD B) 0 := by
  unfold shiftD
  fun_prop
lemma profile_cda (B : Slot N) (k : ℕ) : ContDiffAt ℝ ω (profile B k) 0 :=
  (shiftM_cda B).prodMk (gap_cda (shiftD_cda B) (shiftM_cda B) k)

lemma expense_cda (B : Slot N) (hn : 0<N) : ContDiffAt ℝ ω (expense B) 0 := by
  have hd := shiftD_cda B
  have hm := shiftM_cda B
  change ContDiffAt ℝ ω (fun x => Core.score N (lift (shiftD B x)) (lift (shiftM B x))) 0
  simp only [score_eq hn]
  exact (debit_cda hd hm N).sub (by unfold lift;fun_prop)

lemma startE_cda (B : Slot N) (k : ℕ) (δ : ℝ) : ContDiffAt ℝ ω (startE B k δ) 0 :=
  contDiffAt_const.sub (contDiffAt_const.mul (debit_cda (shiftD_cda B) (shiftM_cda B) k))

end PL01.Family.Coin.Fixed.Core.Star
