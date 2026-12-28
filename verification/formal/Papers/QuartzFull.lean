import Papers.QuartzEnds
import Papers.NettleHalf
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem upper_full {w : ℝ} (hw : w∈Ioc (0:ℝ) (1/2)) : (Upper.shape w).Full := by
  have H := Upper.good hw
  obtain ⟨hr,hl⟩ := Upper.Certified.routes (s:=w) ⟨by linarith [hw.1],by linarith [hw.2]⟩
  obtain ⟨_,ar⟩ := readUR H hr
  obtain ⟨_,al⟩ := readUL H hl
  exact Motion.full H.root (Reference.left H ar) (Reference.right H al)

theorem complete {p : ℝ} (hp : 0<p) (hu : p<1) : (chosen p).Full := by
  rcases le_or_gt p (1/2) with h|h
  · exact low_full hp h
  rw [chosen,ite_eq_right (not_le.mpr h)]
  exact upper_full ⟨by linarith,by linarith⟩
universe u
theorem minimax (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {p H : ℝ} (hp : 0<p) (hu : p<1) (hH : 0<H) :
    Pattern.Exact E p H (chosen p).Q := by
  obtain ⟨ht,ha⟩ := solution_all hp hu
  exact ht.exact E (complete hp hu) ha hp hu hH

end PL01.Family.TwoQuery.Slate.Motion.High
