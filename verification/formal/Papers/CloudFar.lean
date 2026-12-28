import Papers.CloudTail
/-! An outer gradient estimate independent of the offset and of sufficiently large tail curvature. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}

namespace Cloud

lemma upper (D : Cloud M o B) (hb : 0 ≤ b) (hC : 0 ≤ C) (x : E) :
    (D.lift hb hC).value x ≤ ‖x-o‖^2/2 := by
  obtain ⟨u,hu,he,hh⟩ := D.center
  apply (isMinOn_iff.mp ((D.lift hb hC).minimal x) u (in_hull (Or.inl hu))).trans
  change energy M.m u+‖x-u.1‖^2/2 ≤ _
  rw [he,hh,zero_add]

lemma away (D : Cloud M o B) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hU : 0 < U) (hUb : U ≤ b) (hB : U*B^2 ≤ ‖x-o‖^2)
    (ht : 0 < t) (hu : 2 ≤ U*t^2) :
    ‖(D.lift hb hC).grad x-(x-o)‖ ≤ t*‖x-o‖ := by
  let N := D.lift hb hC
  have he : ∀ v ∈ expand M o b C, U/2*‖v.1-o‖^2-U/2*B^2 ≤ energy M.m v := by
    intro v hv
    rcases hv with h|h
    · exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (D.bound v h) 2) (half_pos hU).le)).trans (D.energy_nn v h)
    change energy M.m v = b/2*‖v.1-o‖^2+C at h
    linarith only [h,hC,mul_nonneg hU.le (sq_nonneg B),mul_le_mul_of_nonneg_right hUb
      (sq_nonneg ‖v.1-o‖)]
  have hn := growth D.m.le hU.le he (N.mem x)
  have hq : energy M.m (N.pt x) + ‖N.grad x‖^2/2 ≤ ‖x-o‖^2/2 := D.upper hb hC x
  change ‖x-(N.pt x).1-(x-o)‖ ≤ t*‖x-o‖
  rw [sub_sub_sub_cancel_left,norm_sub_rev]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ hU
  linarith only [hn,hq,hB,sq_nonneg ‖N.grad x‖,mul_le_mul_of_nonneg_right hu (sq_nonneg ‖x-o‖)]

end Cloud

end PL01.Family.Ties
