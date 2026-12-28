import Papers.FixedShift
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

structure Stage (F : Smooth E) (e β μ : ℝ) (x y w z U A B V X P R Z : E) : Prop where
  ok : Supports F
  err : 0 ≤ e
  ratio : β ∈ Icc (0:ℝ) 1
  inv : μ*β=μ-1
  large : 1 ≤ μ
  orig : negGrad F x=U
  follows : negGrad F z=A
  diff : negGrad F y-negGrad F x=P
  pos : y=x-β • V+X
  prev : tip F x-tip F w=U+(2:ℝ) • B
  start : fee F w x ≤ e
  stop : fee F x z ≤ e
  shift : β*rem F x (x-V) ≤ e
  small : β*⟪U-A,V⟫ ≤ e
  weights : Z=U+B+R
  mass : -‖P‖^2/4-e ≤ ⟪Z,P⟫

variable {w : E} {μ : ℝ}
namespace Stage
variable (s : Stage F e β μ x y w z U A B V X P R Z)
include s

lemma change_tip : tip F y-tip F x=X-β • V+P := by
  rw [tip,tip,add_sub_add_comm,s.diff]
  rw [s.pos]
  abel

lemma first : ⟪P,U+(2:ℝ) • B⟫ ≤ e-fee F y x-⟪P,X⟫-‖P‖^2+β*⟪P,V⟫ := by
  have h := first_support F x y w
  rw [s.diff,←sub_add_sub_cancel (tip F y) (tip F x) (tip F w),
    s.change_tip,s.prev,inner_add_right,inner_add_right,inner_sub_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  linarith only [h,s.start,s.ok w y]

lemma last : ⟪P,U-A⟫ ≤ fee F y x-⟪U-A,X⟫+2*e := by
  have h := next_support F x y z
  rw [s.change_tip,s.orig,s.follows,inner_add_right,inner_sub_right,real_inner_smul_right,
    real_inner_comm P (U-A)] at h
  linarith only [h,s.stop,s.ok y z,s.small]

lemma short : ‖P‖ ≤ ‖X‖+√(2*e) :=
  segment_shift s.ok s.ratio s.shift s.pos s.diff

end Stage

end Coin.Fixed
end PL01.Family
