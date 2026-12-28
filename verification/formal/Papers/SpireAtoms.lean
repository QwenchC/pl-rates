import Papers.SpireModel
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}

def cut (N : ℕ) (M : Table) : Mat N := fun i j => M i.val j.val

lemma restrict_lift (M : Mat N) : cut N (lift M)=M :=
  funext fun i => funext fun j => lift_val _ i j

lemma restrict_spike (h : q≤p) : cut N (spike p.val q.val)=atom p q := by
  funext i j
  have he : (max i.val j.val=p.val ∧ min i.val j.val=q.val) ↔
      (i=p ∧ j=q) ∨ (i=q ∧ j=p) := by
    simp only [←Fin.val_inj]
    change q.val≤p.val at h
    omega
  simp only [cut,spike,atom,ite_apply,bump,Pi.add_apply,he]
  split_ifs <;> first | norm_num;done | grind

lemma restrict_entry (M : Table) (hi : i≤N) (hj : j≤N) : lift (cut N M) i j=M i j := by
  rw [lift_coe _ hi hj]
  rfl

lemma nat_symm (h : symm M) : Sym (lift M) := by intro i j;exact h _ _

def bill (k : ℕ) (δ m : ℝ) (A : Jet (Ix N)) (D : Mat N) (P : Table) :=
  2*m^2*(δ^2*debit (lift D) P k+Saddle.bound δ A (cut N P)
    (fun j => residual (lift D) P k j.val))

lemma bill_lift (k : ℕ) (δ m : ℝ) (A : Jet (Ix N)) (D M : Mat N) :
    bill k δ m A D (lift M)=tariff k δ m A D M := by
  rw [bill,restrict_lift]
  rfl

lemma bill_cut (hk : k≤N) (δ m : ℝ) (A : Jet (Ix N)) (D : Mat N) (P : Table) :
    bill k δ m A D P=tariff k δ m A D (cut N P) := by
  have he : ∀ i≤N,∀ j≤N,lift (cut N P) i j=1*P i j :=
    fun _ h _ g => by rw [one_mul,restrict_entry P h g]
  have hd : ∀ i≤N,∀ j< i,lift D i j=lift D i j := fun _ _ _ _ => rfl
  have hg : gap k D (cut N P)=fun j => residual (lift D) P k j.val := by
    funext j
    exact (res_scale hd he hk (Nat.le_of_lt_succ j.isLt)).trans (one_mul _)
  rw [bill,tariff,hg,debitAt,debit_scale hd he hk,one_mul]

lemma repr_sum : ∀ {f : Ix N → Table → ℝ}, (∀ i,Repr N (f i)) → Repr N (fun M => ∑ i, f i M) := by
    intro f he M hs
    simp only [components]
    rw [show ∑ i,f i M=∑ i,components N (f i) M from
      sum_congr rfl (fun i _ => he i M hs)]
    simp only [components,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
lemma raw_fee (A : Jet (Ix N)) : Repr N (fun P => Saddle.charge (cut N P) A) := by
  refine repr_sum (f:=fun i P => ∑ j : Ix N,A.second i j*P i.val j.val) ?_
  intro i
  refine repr_sum (f:=fun j P => A.second i j*P i.val j.val) ?_
  intro j
  exact Repr.mul _ (Repr.entry (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))

end PL01.Family.Coin.Fixed.Core.Star
