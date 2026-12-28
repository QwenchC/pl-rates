import Papers.LoomTerms
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}

def firstSum (p : Ix N) (f : Row N) := ∑ q : Ix N, if q<p then f q else 0
def triangular (V : Mat N) := ∀ p q,V p q≠0 → q<p ∧ p.val<N
def perturb (B : Slot N) (V : Mat N) (t : ℝ) := table B+t • V
def strain (B : Slot N) (V O : Mat N) (t : ℝ) : Mat N := fun p q =>
  if p=q then -firstSum p (fun j => perturb B V t p j*O p j+V p j*matrix B p j)
  else offMat O p q
def answer (B : Slot N) (V O : Mat N) (t : ℝ) := matrix B+t • strain B V O t

lemma strain_symm (B : Slot N) (V O : Mat N) (t : ℝ) : Saddle.symm (strain B V O t) := by
  intro i j
  by_cases e : i=j
  · rw [e]
  rw [strain,strain,ite_eq_right e,ite_eq_right (Ne.symm e),off_mirror O]

lemma answer_symm (B : Slot N) (V O : Mat N) (t : ℝ) : Saddle.symm (answer B V O t) := by
  intro i j
  simp only [answer,matrix,Pi.add_apply,Pi.smul_apply,matrix_symm B.1 B.2.1 i j,strain_symm B V O t i j]

lemma strain_entry (h : q<p) : strain B V O t p q=O p q := by
  rw [strain,ite_eq_right h.ne',offMat,ite_eq_left h]

lemma answer_entry (h : q<p) : answer B V O t p q=matrix B p q+t*O p q := by
  simp only [answer,Pi.add_apply,Pi.smul_apply,smul_eq_mul,strain_entry h]

lemma perturb_entry (B : Slot N) (V : Mat N) (t : ℝ) (p q : Ix N) :
    perturb B V t p q=table B p q+t*V p q := rfl

@[simp] lemma perturb_zero (B : Slot N) (V : Mat N) : perturb B V 0=table B := by simp [perturb]
@[simp] lemma answer_zero (B : Slot N) (V O : Mat N) : answer B V O 0=matrix B := by simp [answer]

lemma firstSum_eq (p : Ix N) (f : ℕ → ℝ) : firstSum p (fun q => f q.val)=∑ j ∈ Finset.range p.val,f j := by
  let g := fun j => if j<p.val then f j else 0
  have hz : firstSum p (fun q => f q.val) =
      ∑ i : Fin (N+1), g i.val := by
    unfold firstSum
    exact sum_congr rfl fun j _ => by simp only [g,Fin.lt_def]
  rw [hz,Fin.sum_univ_eq_sum_range g]
  change ∑ j∈Finset.range (N+1),(if j<p.val then f j else 0)=_
  rw [←sum_filter]
  have e : (Finset.range (N+1)).filter (fun j => j<p.val) = Finset.range p.val := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
    exact and_iff_right_of_imp fun h => h.trans p.isLt
  rw [e]

lemma dot_fin (p q : Ix N) (D M : Mat N) : dot (lift D) (lift M) p.val q.val=
    M q p+firstSum p (fun j => D p j*M q j) := by
  rw [dot,lift_val,←firstSum_eq p (fun j => lift D p.val j*lift M q.val j)]
  simp only [lift_val]

lemma diagonal_reply (B : Slot N) (V O : Mat N) (t : ℝ) (p : Ix N) :
    dot (lift (perturb B V t)) (lift (answer B V O t)) p.val p.val=
      dot (lift (table B)) (lift (matrix B)) p.val p.val := by
  rw [dot_fin,dot_fin]
  have eq : answer B V O t p p=matrix B p p-t*firstSum p
      (fun j => perturb B V t p j*O p j+V p j*matrix B p j) := by
    simp only [answer,Pi.add_apply,Pi.smul_apply,smul_eq_mul,strain,ite_true,mul_neg,sub_eq_add_neg]
  rw [eq,sub_add_eq_add_sub,sub_eq_iff_eq_add]
  simp only [firstSum,mul_sum,add_assoc,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  split
  next e => rw [answer_entry e,perturb_entry];ring
  ring

end PL01.Family.Coin.Fixed.Core.Star
