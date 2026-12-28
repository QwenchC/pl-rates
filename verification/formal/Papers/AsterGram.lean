import Papers.AsterShape
import Papers.AsterTrace
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

lemma normA : diagonal X.A X.x X.y X.z=X.A.duration := by
  apply Lens.trace _ X.first.width
  · rw [X.AD,d₀,dot_point,show X.A.v=X.ρ from rfl,X.first.w_sq];ring
  · rw [X.AZ,e₂,dot_point];norm_num
  rw [X.AD,X.AZ,d₀,e₂,dot_point];ring
lemma normN : diagonal X.N X.x X.y X.z=X.N.duration := by
  apply Lens.trace _ (show (0:ℝ)<1 from one_pos)
  · rw [X.ND,g₀,dot_point,show X.N.v=1 from rfl];norm_num
  · rw [X.NZ,n₀,dot_point]
    have h := X.first.span
    field_simp
    linarith [X.first.length]
  rw [X.ND,X.NZ,g₀,n₀,dot_point];ring
lemma normB : diagonal X.B X.x X.y X.z=X.B.duration := by
  apply Lens.trace _ X.next.width
  · rw [X.BD];exact X.next.pair_dir
  · rw [X.BZ];exact X.next.perp_dir
  rw [X.BD,X.BZ,d₁,n₁,dot_point,X.next.orient];ring
lemma normJ : diagonal X.J X.x X.y X.z=X.J.duration := by
  apply Lens.trace _ X.next.side
  · rw [X.JD];exact X.next.main_dir
  · rw [X.JZ];exact X.next.post_dir
  rw [X.JD,X.JZ,e₁,z₁,dot_point,X.next.orient];ring

def dur₀ := X.A.duration+X.N.duration
def dur₁ := X.B.duration+X.J.duration
lemma total_trace :
    X.dur₀+X.dur₁=2*X.a*(Dual.L X.P X.T 0 0+2*X.x*Dual.L X.P X.T 0 1+
      (X.x^2+X.y^2)*Dual.L X.P X.T 1 1+X.z^2*Dual.L X.P X.T 2 2) := by
  have he : X.dur₀+X.dur₁=X.sum 0 0+2*X.x*X.sum 0 1+
      (X.x^2+X.y^2)*X.sum 1 1+X.z^2*X.sum 2 2 := by
    rw [dur₀,dur₁,← X.normA,← X.normN,← X.normB,← X.normJ]
    simp only [diagonal,sum]
    ring
  rw [he,X.sum_eq,X.sum_eq,X.sum_eq,X.sum_eq]
  ring
end Fit

end PL01.Family.TwoQuery.Pattern
