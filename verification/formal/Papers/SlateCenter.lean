import Papers.SlateProduct
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
variable {X Y Z : Jet}

namespace Grid
def pivot (_A : Grid) (X : Jet) := lane 512 X.p 0
def plus0 (A : Grid) (X : Jet) := A.pivot X-radix 192
def neg0 (A : Grid) (X : Jet) := radix 192-A.pivot X
def abs0 (A : Grid) (X : Jet) := A.plus0 X+A.neg0 X
def radius (A : Grid) (X : Jet) := A.total X-A.abs0 X
def lower (A : Grid) (X : Jet) := A.abs0 X-A.radius X
def positive (A : Grid) (X : Jet) := A.plus0 X-A.radius X
def negative (A : Grid) (X : Jet) := A.neg0 X-A.radius X
end Grid

lemma horner_tail (hz : ‖z‖≤1) (h : 0<k) (F : ℕ → ℤ) :
    ‖horner k F z-F 0‖+((F 0).natAbs:ℝ)≤(taxi k F:ℝ) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [horner,taxi,sum_range_succ',sum_range_succ',Nat.cast_add,pow_zero,mul_one,add_sub_cancel_right]
    apply add_le_add_left
    rw [Nat.cast_sum]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro i hi
    rw [norm_mul,norm_pow,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg z) hz)

namespace Valid
variable (H : Valid A X F G) (S : A.Small)
include H S
lemma pivot : (A.pivot X:ℤ)-radix 192=F 0 := H.val.get (by
  have he := S.deg
  rw [Grid.cols];omega)
lemma pivot_abs : A.abs0 X=(F 0).natAbs := by
  have he := H.pivot S
  unfold Grid.abs0 Grid.plus0 Grid.neg0
  omega
lemma abs_le : A.abs0 X≤A.total X := by
  rw [H.pivot_abs S,Grid.total,H.val_eq]
  exact (taxi_bound (by have := S.deg;omega) F).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
lemma around (h : Domain A z U) (hf : ‖(A.unit:ℂ)*f-model A F G z U‖≤X.err) :
    ‖(A.unit:ℂ)*f-F 0‖≤A.radius X := by
  have he := horner_tail h.1 (show 0<2*A.d by have := S.deg;omega) F
  have hm := H.vg h
  rw [Grid.radius,Nat.cast_sub (H.abs_le S),Grid.total,Nat.cast_add,Nat.cast_add,
    H.val_eq,H.pivot_abs S]
  have heq : (A.unit:ℂ)*f-F 0=
      (A.unit*f-model A F G z U)+(horner (2*A.d) F z-F 0)+rows A.d A.n G z U := by
    rw [model];ring
  rw [heq]
  apply (norm_add_le ..).trans
  apply (add_le_add_left (norm_add_le ..) _).trans
  linarith
end Valid

end PL01.Family.TwoQuery.Slate
