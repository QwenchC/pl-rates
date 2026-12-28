import Papers.HawthornPositive
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Star.Play Finset
variable {N i j k l : ℕ} {δ x y : ℝ} {p q : Ix N} {D M : Mat N}
  {U : Block (N+1)} {s : Source (N+1)}

def addTo (f : ℕ → Cell) : ℕ → Cell
  | 0 => 0
  | i+1 => addTo f i+f i

lemma sum_ok {f : ℕ → Cell} {g : ℕ → ℝ} (h : ∀ j < i, (f j).Holds (g j)) :
    (addTo f i).Holds (∑ j ∈ range i, g j) := by
  induction i with
  | zero => simpa only [sum_range_zero,addTo] using Cell.zero
  | succ i ih =>
    rw [sum_range_succ,addTo]
    exact (ih (fun j hj => h j (by omega))).add (h i (by omega))

def elt (U : Block (N+1)) (i j : ℕ) := U (Fin.ofNat _ i) (Fin.ofNat _ j)
def dotB (D M : Block (N+1)) (i j : ℕ) :=
  elt M j i+addTo (fun l => elt D i l*elt M j l) i
def debitB (D M : Block (N+1)) (i : ℕ) :=
  elt M 0 0/2+addTo (fun l => dotB D M (l+1) (l+1)) i
def markB (D M : Block (N+1)) (i j : ℕ) :=
  elt M j 0+addTo (fun l => dotB D M (l+1) j) i
def gapB (D M : Block (N+1)) (i j : ℕ) :=
  debitB D M j-debitB D M i+markB D M i j-markB D M j j

namespace enclose
variable {V : Block (N+1)} (hd : enclose U D) (hm : enclose V M)
include hd
lemma entry (i j : ℕ) : (elt U i j).Holds (lift D i j) := hd _ _
include hm
lemma dot (i j : ℕ) : (dotB U V i j).Holds (Core.dot (lift D) (lift M) i j) :=
  (hm.entry _ _).add (sum_ok fun _ _ => (hd.entry _ _).mul (hm.entry _ _))
lemma debit (i : ℕ) : (debitB U V i).Holds (Core.debit (lift D) (lift M) i) :=
  ((hm.entry _ _).div Cell.two rfl).add (sum_ok fun _ _ => hd.dot hm _ _)
lemma mark (i j : ℕ) : (markB U V i j).Holds (Core.mark (lift D) (lift M) i j) :=
  (hm.entry _ _).add (sum_ok fun _ _ => hd.dot hm _ _)
lemma residual (i j : ℕ) :
    (gapB U V i j).Holds (Core.residual (lift D) (lift M) i j) :=
  (((hd.debit hm j).sub (hd.debit hm i)).add (hd.mark hm i j)).sub (hd.mark hm j j)
end enclose

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
