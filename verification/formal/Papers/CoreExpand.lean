import Papers.CoreEntries
import Papers.CoreWeight
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

namespace Core
open Finset
variable {N m : ℕ} {G H T : ℕ → E} {M D' : Table} {w h : ℕ → ℝ} {σ s v : ℝ}

namespace Repr

lemma row (D' : Table) (hi : i≤N) (hj : j≤N) : Repr N (fun M => dot D' M i j) := by
  unfold dot
  exact (entry hj hi).add (total (g:=fun l M => D' i l*M j l)
    fun _ h => mul _ (entry hj (by omega)))

lemma cost (D' : Table) (hi : i≤N) : Repr N (fun M => debit D' M i) := by
  unfold debit
  simp only [show ∀ x : ℝ, x/2=(2:ℝ)⁻¹*x by intro x;ring]
  exact (mul _ (entry (Nat.zero_le _) (Nat.zero_le _))).add
    (total (g:=fun l M => dot D' M (l+1) (l+1)) fun _ h => row D' (by omega) (by omega))

lemma tip (D' : Table) (hi : i≤N) (hj : j≤N) : Repr N (fun M => mark D' M i j) :=
  (entry hj (Nat.zero_le _)).add
    (total (g:=fun l M => dot D' M (l+1) j) fun _ h => row D' (by omega) hj)

lemma delta (D' : Table) (hi : i≤N) (hj : j≤N) : Repr N (fun M => residual D' M i j) :=
  (((cost D' hj).sub (cost D' hi)).add (tip D' hi hj)).sub (tip D' hj hj)

lemma all (D' : Table) (hk : k≤N) (w : ℕ → ℝ) : Repr N (gaps N k w D') :=
  total (g:=fun j M => w j*residual D' M k j) fun _ h => mul _ (delta D' hk (by omega))

end Repr

def testCost (N k : ℕ) (b δ : ℝ) (w : ℕ → ℝ) (D' M : Table) :=
  (2*sumW N w/b)*gaps N k w D' M+
    δ*(2*sumW N w^2*(1-δ*b))*debit D' M k

lemma repr_cost (hk : k≤N) (b δ : ℝ) (w : ℕ → ℝ) (D' : Table) :
    Repr N (testCost N k b δ w D') :=
  (Repr.mul _ (Repr.all D' hk w)).add (Repr.mul _ (Repr.cost D' hk))

end Core

end Coin.Fixed
end PL01.Family
