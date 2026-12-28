import Papers.CedarLoad
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

def Grid.atInt (_A : Grid) (X : Jet) (j : ℕ) : ℤ := (lane 512 X.p j:ℤ)-radix 192
def Grid.rest (A : Grid) (X : Jet) : ℕ :=
  A.total X-((A.atInt X 0).natAbs+(A.atInt X 1).natAbs)

lemma horner_two (hz : ‖z‖≤1) (h : 2≤k) (F : ℕ → ℤ) :
    ‖horner k F z-((F 0:ℂ)+F 1*z)‖+(((F 0).natAbs+(F 1).natAbs:ℕ):ℝ)≤ taxi k F := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [horner,taxi,sum_range_add,sum_range_add,sum_range_succ,sum_range_one,pow_zero,
    mul_one,pow_one,add_sub_cancel_left,add_comm (∑ i∈range 2, (F i).natAbs),
    Nat.cast_add,sum_range_succ _ 1,sum_range_one]
  simp only [Nat.cast_add]
  apply add_le_add_left
  rw [Nat.cast_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow,Complex.norm_intCast,abs_nat_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

lemma Encloses.line (S : A.Small) (he : Encloses A z U X f) (h : Domain A z U) :
    ‖(A.unit:ℂ)*f-((A.atInt X 0:ℂ)+A.atInt X 1*z)‖≤(A.rest X:ℝ) := by
  obtain ⟨F,G,hx,hr⟩ := he
  have hd := S.deg
  have hj (i : ℕ) (hi : i<2) : A.atInt X i=F i :=
    hx.val.get (by rw [Grid.cols];omega)
  have h₁ := horner_two h.1 (show 2≤2*A.d by omega) F
  have h₂ := hx.vg h
  rw [Grid.rest,hj 0 (by decide),hj 1 (by decide)]
  have hb : (F 0).natAbs+(F 1).natAbs≤A.total X := by
    rw [Grid.total,hx.val_eq]
    have he' : (F 0).natAbs+(F 1).natAbs≤ taxi (2*A.d) F := by
      exact_mod_cast (le_trans (le_add_of_nonneg_left (norm_nonneg _)) h₁)
    omega
  rw [Nat.cast_sub hb,Grid.total,Nat.cast_add,Nat.cast_add,hx.val_eq]
  have heq : (A.unit:ℂ)*f-((F 0:ℂ)+F 1*z)=
      (A.unit*f-model A F G z U)+(horner (2*A.d) F z-(F 0+F 1*z))+rows A.d A.n G z U := by
    rw [model];ring
  rw [heq]
  apply (norm_add_le ..).trans
  apply (add_le_add_left (norm_add_le ..) _).trans
  linarith

end PL01.Family.TwoQuery.Slate
