import Papers.TansyOrder
open Finset Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}
open Complex
variable {U : ℕ → ℂ} {X : Jet} {f : ℂ}
def Grid.rest₂ (A : Grid) (X : Jet) : ℕ :=
  A.total X-((A.atInt X 0).natAbs+(A.atInt X 1).natAbs+(A.atInt X 2).natAbs)

lemma horner_three (hz : ‖z‖≤1) (h : 3≤k) (F : ℕ → ℤ) :
    ‖horner k F z-((F 0:ℂ)+F 1*z+F 2*z^2)‖+(((F 0).natAbs+(F 1).natAbs+(F 2).natAbs:ℕ):ℝ)≤ taxi k F := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [horner,taxi,sum_range_add,sum_range_add,sum_range_succ _ 2,sum_range_succ _ 1,sum_range_one,pow_zero,
    mul_one,pow_one,add_sub_cancel_left,add_comm (∑ i∈Finset.range 3, (F i).natAbs),
    Nat.cast_add,sum_range_succ _ 2,sum_range_succ _ 1,sum_range_one]
  simp only [Nat.cast_add]
  apply add_le_add_left
  rw [Nat.cast_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow,Complex.norm_intCast,abs_nat_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

lemma Encloses.quadratic (hd : 2≤A.d) (he : Encloses A z U X f) (h : Domain A z U) :
    ‖(A.unit:ℂ)*f-((A.atInt X 0:ℂ)+A.atInt X 1*z+A.atInt X 2*z^2)‖≤(A.rest₂ X:ℝ) := by
  obtain ⟨F,G,hx,hr⟩ := he
  have hj (i : ℕ) (hi : i<3) : A.atInt X i=F i :=
    hx.val.get (by rw [Grid.cols];omega)
  have h₁ := horner_three h.1 (show 3≤2*A.d by omega) F
  have h₂ := hx.vg h
  rw [Grid.rest₂,hj 0 (by decide),hj 1 (by decide),hj 2 (by decide)]
  have hb : (F 0).natAbs+(F 1).natAbs+(F 2).natAbs≤A.total X := by
    rw [Grid.total,hx.val_eq]
    have he' : (F 0).natAbs+(F 1).natAbs+(F 2).natAbs≤ taxi (2*A.d) F := by
      exact_mod_cast (le_trans (le_add_of_nonneg_left (norm_nonneg _)) h₁)
    omega
  rw [Nat.cast_sub hb,Grid.total,Nat.cast_add,Nat.cast_add,hx.val_eq]
  have heq : (A.unit:ℂ)*f-((F 0:ℂ)+F 1*z+F 2*z^2)=
      (A.unit*f-model A F G z U)+(horner (2*A.d) F z-(F 0+F 1*z+F 2*z^2))+rows A.d A.n G z U := by
    rw [model];ring
  rw [heq]
  apply (norm_add_le ..).trans
  apply (add_le_add_left (norm_add_le ..) _).trans
  linarith


end PL01.Family.TwoQuery.Slate
