import Papers.NettleAlpha
import Papers.NettleBeta
import Papers.NettleGamma
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

theorem first_half {e : ℝ} (he : e∈Ioc (0:ℝ) 1) : (firstHalf e).Full := by
  unfold firstHalf
  split
  next h₃ => exact Delta.full ⟨he.1,h₃⟩
  next h₃ =>
    split
    next h₂ => exact gamma_full ⟨le_of_not_ge h₃,h₂⟩
    next h₂ =>
      unfold midShape
      split
      next h₁ => exact beta_full ⟨le_of_not_ge h₂,h₁⟩
      next h₁ => exact alpha_full ⟨le_of_not_ge h₁,he.2⟩

theorem low_full {p : ℝ} (hp : 0<p) (hh : p≤1/2) : (chosen p).Full := by
  rw [chosen,ite_eq_left hh]
  exact first_half (half_coord hp hh)

universe u
theorem half_exact (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {p H : ℝ}
    (hp : 0<p) (hh : p≤1/2) (hH : 0<H) : Pattern.Exact E p H (chosen p).Q := by
  have hu : p<1 := by linarith
  obtain ⟨hr,ha⟩ := solution_all hp hu
  exact hr.exact E (low_full hp hh) ha hp hu hH

end PL01.Family.TwoQuery.Slate.Motion
