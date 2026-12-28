import Papers.FixedStage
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

omit [CompleteSpace E] in
lemma overlap (P Q : E) : ⟪P,Q⟫ ≤ ‖P‖^2/4+‖Q‖^2 := by
  have hh := sq_nonneg ‖P-(2:ℝ) • Q‖
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    real_inner_smul_right] at hh
  linarith only [hh]

variable {w : E} {μ : ℝ}
namespace Stage
variable (s : Stage F e β μ x y w z U A B V X P R Z)
include s

lemma slide : (1-β)*⟪P,V⟫ ≤ 2*rem F x (x-V)-fee F y x-⟪P,X⟫-3*‖P‖^2/4 := by
  let Q := negGrad F (x-V)-negGrad F x
  have he : tip F x-tip F (x-V)=V-Q := by unfold tip Q;abel
  have h := first_support F x y (x-V)
  rw [s.diff,←sub_add_sub_cancel (tip F y) (tip F x) (tip F (x-V)),
    s.change_tip,he,inner_add_right,inner_add_right,inner_sub_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,inner_sub_right] at h
  rw [fee_eq]
  change _ ≤ 2*(fee F (x-V) x+‖Q‖^2/2)-_-_-_
  linarith only [h,s.ok (x-V) y,s.ok (x-V) x,overlap P Q]

lemma both : ⟪P,U+(2:ℝ) • B⟫ ≤ e+2*μ*e-μ*fee F y x-μ*⟪P,X⟫-(3*μ+1)*‖P‖^2/4 := by
  have he := mul_le_mul_of_nonneg_left s.slide (sub_nonneg.mpr s.large)
  have hb := mul_le_mul_of_nonneg_left s.shift (by linarith only [s.large] : 0 ≤ μ)
  rw [←mul_assoc,s.inv] at hb
  have hx : (μ-1)*(1-β)=β := by linarith only [s.inv]
  rw [←mul_assoc,hx] at he
  linarith only [he,hb,s.first]

lemma square : -μ*‖X‖^2 ≤ μ*(⟪P,X⟫+‖P‖^2/4) := by
  have hh := overlap P (-X)
  rw [inner_neg_right,norm_neg] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (by linarith only [s.large] : 0 ≤ μ)]

theorem bound :
    ⟪U-A,X⟫-μ*(‖X‖^2+7*e) ≤ ⟪A+(2:ℝ) • R,P⟫ := by
  have ht : ⟪A+(2:ℝ) • R,P⟫=2*⟪Z,P⟫-⟪P,U+(2:ℝ) • B⟫-⟪P,U-A⟫ := by
    rw [real_inner_comm P _,real_inner_comm P Z,s.weights]
    simp only [inner_add_right,inner_sub_right,real_inner_smul_right]
    ring
  rw [ht]
  have hp := sub_nonneg.mpr s.large
  linarith only [s.both,s.last,s.square,s.mass,mul_nonneg hp (s.ok y x),
    mul_nonneg hp s.err,sq_nonneg ‖P‖,mul_nonneg hp (sq_nonneg ‖P‖)]

end Stage

end Coin.Fixed
end PL01.Family
