import Papers.SpireAtoms
import Papers.SpireSolution
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

lemma repr_bill (hk : k≤N) (δ m : ℝ) (A : Jet (Ix N)) (D : Mat N) :
    Repr N (bill k δ m A D) := by
  refine Repr.mul _ ((Repr.mul _ (Repr.cost (lift D) hk)).add (Repr.mul _ ?_))
  apply Repr.add
  · apply Repr.mul
    refine repr_sum (f:=fun j M => theta A j*residual (lift D) M k j.val) ?_
    exact fun j => Repr.mul _ (Repr.delta _ hk (Nat.le_of_lt_succ j.isLt))
  simp only [div_eq_inv_mul]
  exact Repr.mul _ (raw_fee A)

lemma Point.all (K : Point k δ B A) (hk : k≤N) (hs : symm M) :
    meanLoss (table B) M=mult B*cost k δ B A M := by
  let f := fun P => mult B*bill k δ (Saddle.total B.1) A (table B) P
  have h : Repr N f := Repr.mul _ (repr_bill hk _ _ _ _)
  have he : mult B*cost k δ B A M=f (lift M) := by
    unfold f cost
    rw [bill_lift]
  have h₁ (p q : Ix N) (hu : q≤p) :
      f (spike p.val q.val)=mult B*cost k δ B A (atom p q) := by
    unfold f cost
    rw [bill_cut hk,restrict_spike hu]
  rw [he,h _ (nat_symm hs),components_eq]
  unfold meanLoss Core.score lower
  refine sum_congr rfl fun i hi => ?_
  let p : Ix N := ⟨i,mem_range.mp hi⟩
  have hd : f (spike i i)=wt N i^2 := (h₁ p p le_rfl).trans (K.diagonal p).symm
  dsimp only
  rw [hd]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  let q : Ix N := ⟨j,by have := mem_range.mp hi;have := mem_range.mp hj;omega⟩
  have hu : q<p := mem_range.mp hj
  have hx : f (spike i j)=lift (table B) i j :=
    ((h₁ p q hu.le).trans (K.off hu).symm).trans (lift_val _ p q).symm
  rw [hx]

def earn (B : Slot N) :=
    mult B*(2*Saddle.total B.1^2)

lemma Point.score (K : Point k δ B A) (hk : k≤N) :
    meanLoss (table B) (matrix B)=earn B := by
  rw [K.all hk K.price.shape,cost,tariff,K.price.sharp,←K.height]
  unfold earn
  ring

end PL01.Family.Coin.Fixed.Core.Star
