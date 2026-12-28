import Papers.FlintDiagonal
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

def movement (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) (H : Mat N) (P : Table) : ℝ :=
  Core.score N (lift (table B+H)) P-mult B*bill k δ (Saddle.total B.1) A (table B+H) P

lemma movement_repr (hk : k<N) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) (H : Mat N) :
    Repr N (movement k δ B A H) := by
  have hn : 0<N := by omega
  have h : Repr N (fun P => Core.score N (lift (table B+H)) P) := by
    simp only [score_eq hn,div_eq_inv_mul]
    exact (Repr.cost _ le_rfl).sub (Repr.mul _ (Repr.entry le_rfl le_rfl))
  exact h.sub (Repr.mul _ (repr_bill hk.le _ _ _ _))

lemma atom_symm (p q : Ix N) : symm (atom p q) := by
  intro i j
  have hb (p q : Ix N) : bump p q i j=bump q p j i := by
    unfold bump
    split_ifs <;> rfl
  rw [atom]
  split
  next e => subst q;exact hb _ _
  change bump p q i j+bump q p i j=bump p q j i+bump q p j i
  rw [hb,hb q,add_comm]

lemma movement_cut (hk : k<N) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) (H : Mat N) (P : Table) :
    movement k δ B A H P=remainder k δ B A (table B+H) (cut N P) := by
  have hn : 0<N := by omega
  have h : ∀ i≤N,∀ j≤N,lift (cut N P) i j=1*P i j :=
    fun _ hi _ hj => by rw [restrict_entry _ hi hj,one_mul]
  rw [movement,bill_cut hk.le,remainder,meanLoss,score_eq hn,score_eq hn,
    debit_scale (D₂:=lift (table B+H)) (fun _ _ _ _ => rfl) h le_rfl,
    h _ le_rfl _ le_rfl,one_mul,one_mul]

lemma movement_spike (K : Point k δ B A) (hk : k<N) (H : Mat N)
    {i j : Ix N} (h : j≤ i) :
    movement k δ B A H (spike i.val j.val)=lowerProd H (column k δ B A (atom i j)) := by
  rw [movement_cut hk,restrict_spike h,K.increment hk (atom_symm _ _)]

lemma resolve (K : Point k δ B A) (hk : k<N) (H : Mat N) (hs : symm M) :
    lowerProd H (column k δ B A M) =
      (∑ i : Ix N, lowerProd H (column k δ B A (atom i i))*M i i)+
      lowerProd (fun i j => lowerProd H (column k δ B A (atom i j))) M := by
  let f := movement k δ B A H
  have e := movement_repr hk δ B A H (lift M) (nat_symm hs)
  rw [movement_cut hk,restrict_lift,K.increment hk hs,components_eq,lower,←Fin.sum_univ_eq_sum_range] at e
  rw [e,lowerProd,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [movement_spike K hk H (i:=i) le_rfl,lift_val]
  congr 1
  change (∑ j∈Finset.range i.val,f (spike i.val j)*lift M i.val j)=_
  rw [←firstSum_eq i (fun j => f (spike i.val j)*lift M i.val j),firstSum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j< i
  · simp only [ite_eq_left h,f,movement_spike K hk H h.le,lift_val]
  simp only [ite_eq_right h]

end PL01.Family.Coin.Fixed.Core.Star.Fair
