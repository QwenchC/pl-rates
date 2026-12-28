import Papers.GroveShift
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}

def weight2 (A : Grid) := 2*A.d+2*A.d
def upward (A : Grid) (X : Box) : Bool :=
  let k := weight2 A
  X.ok && decide (k< size A ∧ (dropMag A k X.word:ℤ)+3*X.err<2*coeffInt X k)

lemma Field.truncate (H : Field A X.word F) (S : Context A z x) (hk : k< size A) :
    ‖dropVal A k F z x-F k‖+((F k).natAbs:ℝ)≤dropMag A k X.word := by
  rw [H.drop S.toRoom hk.le,dropVal,taxi]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show size A-k≠0 by omega)
  rw [hm,sum_range_succ',sum_range_succ',show power A z x 0=1 by simp [power],
    Nat.add_zero,mul_one,add_sub_cancel_right,Nat.cast_add]
  apply add_le_add_left
  rw [Nat.cast_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,Complex.norm_intCast,abs_nat_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (power_norm S.p S.q _ _)
lemma Field.positive (H : Field A X.word F) (S : Context A z x) (h : upward A X=true) :
    3*(X.err:ℝ)<(dropVal A (weight2 A) F z x).re := by
  simp only [upward,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc : coeffInt X (weight2 A)=F (weight2 A) := H.get h.2.1
  have ht := H.truncate S h.2.1
  rw [abs_nat_abs] at ht
  have hb := (Complex.abs_re_le_norm (dropVal A (weight2 A) F z x-F (weight2 A)))
  rw [Complex.sub_re,Complex.intCast_re] at hb
  have hu : (dropMag A (weight2 A) X.word:ℝ)+3*X.err<2*(F (weight2 A):ℝ) := by
    rw [hc] at h;exact_mod_cast h.2.2
  linarith [le_abs_self (F (weight2 A):ℝ),neg_le_abs ((dropVal A (weight2 A) F z x).re-
    (F (weight2 A):ℝ))]

end PL01.Family.TwoQuery.Slate.Plane
