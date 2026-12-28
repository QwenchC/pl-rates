import Papers.FixedTrial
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

def value (F : Smooth E) (x D₀ : E) (t : ℝ) := rem F x (x+t • D₀)
def gain (F : Smooth E) (x D₀ : E) (t : ℝ) :=
  -⟪negGrad F (x+t • D₀)-negGrad F x,D₀⟫

lemma chord (h : Supports F) (x D₀ : E) (t r : ℝ) :
    value F x D₀ t-value F x D₀ r ≤ (t-r)*gain F x D₀ t := by
  have he := rem_add F x (x+t • D₀) (x+r • D₀)
  rw [add_sub_add_left_eq_sub,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right] at he
  unfold value gain
  linarith only [he,rem_nonneg h (x+t • D₀) (x+r • D₀)]

def goal (x D₀ B : E) (α b : ℝ) := x+D₀-(b/(b-α)) • B

structure Probe (F : Smooth E) (n : ℕ) (e α t : ℝ) (D₀ x y w z P U A B R Z : E) : Prop where
  ok : Supports F
  err : 0 ≤ e
  len : 0<n
  mode : Mode α
  point : t ∈ Icc (0:ℝ) 1
  pos : y=x+t • D₀
  orig : negGrad F x=U
  follows : negGrad F z=A
  diff : negGrad F y-negGrad F x=P
  weights : Z=U+B+R
  mass : -‖P‖^2/4-e ≤ ⟪Z,P⟫
  start : fee F w x ≤ e
  stop : fee F x z ≤ e
  small : -⟪U-A,D₀⟫ ≤ e
  lift : ⟪P,tip F w-goal x D₀ B α (factor n α)⟫ ≤ e
  tested : ⟪α • A+factor n α • R,P⟫ ≤ 25^n*(‖P‖^2+9*e)

variable {w : E}
namespace Probe
variable (m : Probe F n e α t D₀ x y w z P U A B R Z)
include m

lemma first :
    ⟪U+(factor n α/(factor n α-α)) • B,P⟫ ≤
      2*e-fee F y x-‖P‖^2-(1-t)*gain F x D₀ t := by
  have h := first_support F x y w
  have he : tip F y-tip F w =
      U+(factor n α/(factor n α-α)) • B+P+(t-1) • D₀-
       (tip F w-goal x D₀ B α (factor n α)) := by
    unfold goal
    rw [tip,show negGrad F y=P+U by rw [←m.diff,m.orig.symm];abel,m.pos]
    module
  rw [m.diff,he,inner_sub_right,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,real_inner_comm (U+_)] at h
  rw [gain,←m.pos,m.diff]
  linarith only [h,m.start,m.lift,m.ok w y]

lemma second : ⟪U-A,P⟫ ≤ fee F y x+2*e := by
  have he : tip F y-tip F x=t • D₀+P := by
    rw [tip,tip,add_sub_add_comm,m.diff,m.pos,add_sub_cancel_left]
  have h := next_support F x y z
  rw [he,m.orig,m.follows,inner_add_right,real_inner_smul_right] at h
  linarith only [h,m.ok y z,m.stop,mul_le_mul_of_nonneg_left m.small m.point.1,
    mul_le_mul_of_nonneg_right m.point.2 m.err]

end Probe

end Coin.Fixed
end PL01.Family
