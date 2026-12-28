import Papers.MintWeights
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Price
variable {i j h : ℚ} {x y u v w z t b s c : ℝ} {A : Plan} {R : Ray}

inductive Ledger
| empty
| leaf (i : Node) (q : Qty)
| pair (l r : Ledger)

namespace Ledger

def total (G : Market) : Ledger → ℝ
  | empty => 0
  | leaf i q => q.total G i
  | pair l r => total G l + total G r

def check : Ledger → Bool
  | empty => true
  | leaf i q => decide (i.check ∧ i.cap ∧ q.check)
  | pair l r => check l && check r

lemma nonneg (G : Market) (l : Ledger) (h : l.check=true) : 0≤l.total G := by
  induction l with
  | empty => exact le_rfl
  | leaf i q =>
    rw [check,decide_eq_true_eq] at h
    exact q.positive G i h.1 h.2.1 h.2.2
  | pair l r hl hr =>
    rw [check,Bool.and_eq_true] at h
    exact add_nonneg (hl h.1) (hr h.2)

def merge : Ledger → Ledger → Ledger
  | empty,r => r
  | l,empty => l
  | leaf i q,leaf j p => if i=j then leaf i (q.add p) else pair (leaf i q) (leaf j p)
  | pair a b,pair c d => pair (merge a c) (merge b d)
  | a,b => pair a b

lemma sum_merge (G : Market) (l r : Ledger) :
    (l.merge r).total G=l.total G+r.total G := by
  induction l generalizing r with
  | empty => simp [merge,total]
  | leaf i q =>
    cases r with
    | empty => simp [merge,total]
    | pair _ _ => rfl
    | leaf j p =>
      rw [merge]
      split
      · subst j
        exact q.total_add p G _
      rfl
  | pair a b ha hb =>
    cases r with
    | empty => simp [merge,total]
    | leaf _ _ => rfl
    | pair c d =>
      rw [merge,total,ha,hb,total,total]
      ring

def place (i : Node) (q : Qty) (j : ℕ) : ℕ → Ledger
  | 0 => leaf i q
  | k+1 =>
    if j%2=0 then pair (place i q (j/2) k) empty else pair empty (place i q (j/2) k)

lemma value_place (G : Market) (i : Node) (q : Qty) (j k : ℕ) :
    (place i q j k).total G=q.total G i := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [place]
    split <;> simp only [total,ih,zero_add,add_zero]
end Ledger

end PL01.Family.Coin.Noise.Price
