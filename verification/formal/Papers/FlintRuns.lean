import Papers.FlintEnergy
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

def row (p : Ix N) (D : Mat N) : Mat N := fun i j => if i=p then D p j else 0
def side (K : Couple N p.val) (q : Ix N) (δ β τ : ℝ) :=
  K.scheme δ+(β • tweak K p q δ+τ • row p (K.scheme δ))
def weight (F : Smooth E) (D : Mat N) (p : Ix N) :=
  firstSum p (fun i => ‖vectors F D i‖)
def sumRow (G : Ix N → E) (D : Mat N) (p : Ix N) :=
  ∑ j : Ix N, if j<p then D p j • G j else 0

def arm (K : Couple N p.val) (δ : ℝ) (F : Smooth E) (D : Mat N) :=
  sumRow (vectors F D) (K.scheme δ) p
def drift (K : Couple N p.val) (δ : ℝ) (q : Ix N) (F : Smooth E) (D : Mat N) :=
  sumRow (vectors F D) (tweak K p q δ) p
def deltaG (F : Smooth E) (D H : Mat N) (i : Ix N) := vectors F D i-vectors F H i
def joint (K : Couple N k) (δ : ℝ) (F : Smooth E) (D H : Mat N) :=
  space K δ F D+space K δ F H

lemma grad_eq (F : Smooth E) (D : Mat N) (i : Ix N) :
    vectors F D i=negGrad F (positions F D i.val) := rfl

omit [CompleteSpace E] in
lemma sumRow_eq (G : Ix N → E) (D : Mat N) (p : Ix N) :
    sumRow G D p=∑ j∈Finset.range p.val,lift D p.val j • G (Fin.ofNat (N+1) j) := by
  let f := fun j => lift D p.val j • G (Fin.ofNat (N+1) j)
  have h : sumRow G D p = ∑ j : Fin (N+1), (if j.val<p.val then f j.val else 0) := by
    refine sum_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [lift_val,show Fin.ofNat (N+1) j.val=j by ext;simp [Fin.ofNat,Nat.mod_eq_of_lt j.isLt]]
    rfl
  let g := fun i => if i<p.val then f i else 0
  have he := Fin.sum_univ_eq_sum_range g (N+1)
  refine Eq.trans (h.trans he) ?_
  simp only [g,←sum_filter]
  have hz : (Finset.range (N+1)).filter (fun i => i<p.val)=Finset.range p.val := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [hz]

lemma pos_next (F : Smooth E) (D : Mat N) (h : p.val=i+1) :
    positions F D p.val=tip F (positions F D i)+sumRow (vectors F D) D p := by
  rw [sumRow_eq,h,positions,Core.move,place]
  congr 1
  apply sum_congr rfl
  intro j hj
  have he : (Fin.ofNat (N+1) j).val=j := by
    simp [Fin.ofNat,Nat.mod_eq_of_lt (show j<N+1 by have := Finset.mem_range.mp hj;omega)]
  rw [vectors,he]

end PL01.Family.Coin.Fixed.Core.Star.Fair
