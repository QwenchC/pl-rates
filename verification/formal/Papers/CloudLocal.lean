import Papers.Cloud
/-! Exact equality of both values and gradients throughout a prescribed ball. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma norm_pair (x y o : E) : ‖x-y‖^2 ≤ 2*‖x-o‖^2+2*‖y-o‖^2 := by
  have h := norm_sub_le (x-o) (y-o)
  rw [sub_sub_sub_cancel_right] at h
  nlinarith [norm_nonneg (x-y),sq_nonneg (‖x-o‖-‖y-o‖)]

namespace Cloud

def offset (B R : ℝ) := R^2+B^2+1
lemma offset_pos (B R : ℝ) : 0 < offset B R := by unfold offset;positivity

lemma inside (D : Cloud M o B) (hb : 2 ≤ b)
    (hx : ‖x-o‖ ≤ R) (hC : C=offset B R) (hb' : 0 ≤ b) (hC' : 0 ≤ C) :
    (D.lift hb' hC').grad x = M.grad x ∧ (D.lift hb' hC').value x = M.value x := by
  apply (D.lift hb' hC').hit x (u:=M.pt x) (in_hull (S:=expand M o b C) (Or.inl (M.mem _)))
  apply extend_support
  apply Interp.support_iff.mpr
  intro v hv
  rcases hv with h|h
  · exact (M.support x).weak h
  change energy M.m v=b/2*‖v.1-o‖^2+C at h
  change energy M.m (M.pt x)+⟪M.grad x,v.1-(M.pt x).1⟫-
    M.m/2*‖v.1-(M.pt x).1‖^2 ≤ energy M.m v
  have h1 := sq_nonneg ‖M.grad x - (v.1-(M.pt x).1)‖
  rw [norm_sub_sq_real] at h1
  have h2 : energy M.m (M.pt x)+‖M.grad x‖^2/2 ≤ ‖x-o‖^2/2 := D.global_bound
  have h3 := norm_pair v.1 (M.pt x).1 o
  rw [hC,offset] at h
  linarith only [h,h1,h2,h3,pow_le_pow_left₀ (norm_nonneg _) (D.bound _ (M.mem x)) 2,
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v.1-o‖),
    mul_nonneg D.m.le (sq_nonneg ‖v.1-(M.pt x).1‖),
    pow_le_pow_left₀ (norm_nonneg _) hx 2,sq_nonneg R]

end Cloud

end PL01.Family.Ties
