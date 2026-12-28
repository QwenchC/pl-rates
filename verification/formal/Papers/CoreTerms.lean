import Papers.CoreExpand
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

def taxes (N : ℕ) (b δ : ℝ) (w : ℕ → ℝ) :=
  δ*((2*sumW N w/b)*sumW N w+δ*(2*sumW N w^2*(1-δ*b)))

lemma charge_le (hk : k≤N) (hh : ∀ i<N, 0 ≤ h i) : charges h k ≤ charges h N :=
  sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i hi _ => hh i (mem_range.mp hi)

lemma charge_nn (hk : k≤N) (hh : ∀ i<N, 0 ≤ h i) : 0 ≤ charges h k :=
  sum_nonneg fun i hi => hh i ((mem_range.mp hi).trans_le hk)

lemma sum_nonnegative (N : ℕ) (hw : ∀ i≤N, 0≤w i) : 0 ≤ sumW N w :=
  sum_nonneg fun i hi => hw i (Nat.le_of_lt_succ (mem_range.mp hi))

lemma surcharge_le (hk : k≤N) (hh : ∀ i<N, 0 ≤ h i) (hw : ∀ i≤N, 0≤w i) :
    surcharges N k w h ≤ sumW N w*charges h N := by
  rw [surcharges,sumW,sum_mul]
  apply sum_le_sum
  intro i hi
  have hj := Nat.le_of_lt_succ (mem_range.mp hi)
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (charge_nn hk hh)).trans (charge_le hj hh))
    (hw i hj)

lemma taxes_le (hk : k≤N) (hb : 0<b) (hd : 0<δ) (hu : δ*b ≤ 1)
    (ht : taxes N b δ w ≤ 1) (hh : ∀ i<N, 0 ≤ h i) (hw : ∀ i≤N, 0≤w i) :
    δ*((2*sumW N w/b)*surcharges N k w h+δ*(2*sumW N w^2*(1-δ*b))*charges h k) ≤
      charges h N := by
  have := sum_nonnegative N hw
  apply le_trans _ (mul_le_of_le_one_left (charge_nn le_rfl hh) ht)
  rw [taxes,mul_assoc δ _ (charges h N),add_mul,mul_assoc (2*sumW N w/b)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (surcharge_le hk hh hw) (by positivity))
      (mul_le_mul_of_nonneg_left (charge_le hk hh)
        (mul_nonneg hd.le (mul_nonneg (by positivity) (sub_nonneg.mpr hu))))) hd.le

end Core

end Coin.Fixed
end PL01.Family
