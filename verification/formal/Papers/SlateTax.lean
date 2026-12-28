import Papers.SlateSigned
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

lemma taxi_bound (hi : i< n) (F : ℕ → ℤ) : (F i).natAbs≤ taxi n F := by
  exact single_le_sum (f:=fun j => (F j).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
lemma taxi_add (n : ℕ) (F G : ℕ → ℤ) :
    taxi n (fun i => F i+G i)≤ taxi n F+taxi n G := by
  rw [taxi,taxi,taxi,← sum_add_distrib]
  exact sum_le_sum (fun _ _ => Int.natAbs_add_le ..)
lemma small_total (hf : ∀ i< n,f i<2*radix h) (hw : n*(2*radix h)<radix w-1) :
    ∑ i∈range n,f i<radix w-1 := by
  apply lt_of_le_of_lt _ hw
  calc _ ≤ ∑ _i∈range n, 2*radix h := sum_le_sum (fun _ hi => (hf _ (mem_range.mp hi)).le)
       _ = _ := by simp
lemma Signed.spread_eq (D : Signed w h n z F) (hw : n*(2*radix h)<radix w-1) :
    spread w h n z=taxi n F := by
  have H := D.digs.above D.wide D.limit
  have he := H.weight_eq (Nat.zero_lt_of_lt D.wide)
    (small_total (fun i hi => lt_of_le_of_lt (Nat.sub_le _ _) (D.limit i hi)) hw)
  rw [spread,he,D.digs.weight_eq (Nat.zero_lt_of_lt D.wide) (small_total D.limit hw)]
  have hh : 2*(∑ i∈range n,(bump h F i-radix h))+n*radix h=taxi n F+∑ i∈range n,bump h F i := by
    rw [taxi,mul_sum,show n*radix h=∑ _i∈range n,radix h by simp,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := D.limits i (mem_range.mp hi)
    unfold bump
    omega
  rw [hh,Nat.add_sub_cancel]

end PL01.Family.TwoQuery.Slate
