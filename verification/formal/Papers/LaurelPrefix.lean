import Papers.HawthornLower
import Papers.FlintResult
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)} {h : ℕ → ℝ}

def subtotal (p : Ix N) (f : Star.Row N) := ∑ i, if i ≤ p then f i else 0

lemma subtotal_eq (p : Ix N) (f : ℕ → ℝ) :
    subtotal p (fun i => f i.val)=∑ i ∈ Finset.range (p.val+1), f i := by
  let g := fun j => if j < p.val+1 then f j else 0
  have hz : subtotal p (fun i => f i.val)=(∑ i : Ix N,g i.val) := by
    unfold subtotal
    exact sum_congr rfl fun i _ => by simp only [g,Fin.le_def,Nat.lt_succ_iff]
  rw [hz,Fin.sum_univ_eq_sum_range g]
  change ∑ j ∈ Finset.range (N+1),(if j < p.val+1 then f j else 0)=_
  rw [←sum_filter]
  have he : (Finset.range (N+1)).filter (fun j => j < p.val+1)=Finset.range (p.val+1) := by
    ext i
    rw [mem_filter,Finset.mem_range,Finset.mem_range]
    omega
  rw [he]

def addRow (D M : Mat N) (h : ℕ → ℝ) (i : Ix N) :=
  if i.val=0 then M i i/2 else
    M i i+firstSum i (fun j => D i j*M i j)+h (i.val-1)

def account (D M : Mat N) (h : ℕ → ℝ) (i : Ix N) :=
  debitAt i.val D M+charges h i.val

lemma account_eq (D M : Mat N) (h : ℕ → ℝ) (p : Ix N) :
    account D M h p=subtotal p (addRow D M h) := by
  let g (j : ℕ) := if j=0 then lift M 0 0/2 else Core.dot (lift D) (lift M) j j+h (j-1)
  have he : addRow D M h=fun i => g i.val := by
    funext i
    simp only [addRow,g,dot_fin]
    split
    next hi => rw [←lift_val M i i,hi]
    rfl
  rw [he,subtotal_eq p g,sum_range_succ']
  simp only [g,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,sum_add_distrib,
    account,debitAt,debit,charges]
  ring

lemma mark_eq (D M : Mat N) (p q : Ix N) :
    mark (lift D) (lift M) p.val q.val=
      subtotal p (fun i => M q i+firstSum i (fun j => D i j*M q j)) := by
  let f j := Core.dot (lift D) (lift M) j q.val
  have he : (fun i => M q i+firstSum i (fun j => D i j*M q j))=fun i => f i.val :=
    funext fun i => (dot_fin i q D M).symm
  rw [he,subtotal_eq p f,sum_range_succ',mark,add_comm]
  simp only [f,Core.dot,Finset.range_zero,sum_empty,add_zero]

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
