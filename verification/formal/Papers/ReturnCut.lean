import Papers.ReturnBasin
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Return
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Saturated
variable {q : ℝ} {o : E} {N : ℕ}

namespace Back
variable (B : Back α F G R) (ha : Shift α)
include B ha

lemma position (hu : y=x-adjusted α h • G.g x) :
    R y=R x-h • F.g (R x)+α • F.g (R y) := by
  apply sub_eq_iff_eq_add.mp
  rw [B.pay,hu,B.grad,smul_smul,adjusted,div_mul_cancel₀ _ ha.gap.ne']
  conv_lhs => lhs;rw [← B.pay x]
  module

lemma same (hl : ‖G.g y‖=r*‖G.g x‖) (hv : G.f y=r^2*G.f x) :
    ‖F.g (R y)‖=r*‖F.g (R x)‖ ∧ F.f (R y)=r^2*F.f (R x) := by
  rw [B.grad,B.grad,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha.gap,mul_left_comm r] at hl
  have hx := mul_left_cancel₀ ha.gap.ne' hl
  refine ⟨hx,?_⟩
  rw [B.cost,B.cost,hx,mul_pow,mul_left_comm (r^2)] at hv
  linarith only [mul_left_cancel₀ ha.gap.ne' hv]

lemma positive (hx : 0<G.f x) : 0<F.f (R x) := by
  rw [B.cost] at hx
  exact lt_of_lt_of_le (pos_of_mul_pos_right hx ha.gap.le)
    (sub_le_self _ (mul_nonneg (div_nonneg ha.nn zero_le_two) (sq_nonneg _)))

lemma exact (hh : 0<h) (hb : α*r≤h*e) (hu : y=x-adjusted α h • G.g x)
    (hl : ‖G.g y‖=r*‖G.g x‖) (hv : G.f y=r^2*G.f x) :
    Step F.g h e (R x) (R y) ∧ F.f (R y)=r^2*F.f (R x) := by
  obtain ⟨hn,hf⟩ := B.same ha hl hv
  refine ⟨?_,hf⟩
  rw [Step,sub_eq_iff_eq_add.mpr (show R y=α • F.g (R y)+(R x-h • F.g (R x))
    from (B.position ha hu).trans (add_comm ..)),norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.nn,
    abs_of_pos hh,hn,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end Back

end Relative.Return
end PL01.Family
