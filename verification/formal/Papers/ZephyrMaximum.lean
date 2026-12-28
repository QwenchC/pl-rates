import Papers.ZephyrDigits
import Papers.ZephyrHigh
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

lemma rise : StrictMonoOn gain (Ioc (0:ℝ) peak) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc ..)
  · intro p h
    exact (gain_diff ⟨h.1,h.2.trans_lt peak_inner.2⟩).continuousAt.continuousWithinAt
  rw [interior_Ioc]
  exact fun _ h => increasing h

lemma descend : StrictAntiOn gain (Icc peak (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
  · intro p h
    exact (gain_diff ⟨peak_inner.1.trans_le h.1,by linarith [h.2]⟩).continuousAt.continuousWithinAt
  rw [interior_Icc]
  exact fun _ h => decreasing (Ioo_subset_Ioc_self h)

/-- The global peak, including the last compact chart. -/
theorem maximum {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) (h : p≠peak) : gain p<gain peak := by
  rcases lt_or_gt_of_ne h with h₁|h₁
  · exact rise ⟨hp.1,h₁.le⟩ ⟨peak_inner.1,le_rfl⟩ h₁
  rcases le_total p (1/2) with h₂|h₂
  · exact descend (left_mem_Icc.mpr peak_range.2.le) ⟨h₁.le,h₂⟩ h₁
  exact (high_bound ⟨h₂,hp.2⟩).trans
    (lt_trans (by norm_num : (1:ℝ)/25<407926582554972/10^16) gain_digits.1)

theorem unique_peak :
    ∃ p∈Ioo (501259749254404/10^16:ℝ) (501259749254405/10^16),
      gain p∈Ioo (407926582554972/10^16) (407926582554973/10^16) ∧
      p∈Ioo (0:ℝ) 1 ∧ ∀ q∈Ioo (0:ℝ) 1,q≠p → gain q<gain p :=
  ⟨peak,peak_digits,gain_digits,peak_inner,fun _ hq hn => maximum hq hn⟩

end PL01.Family.TwoQuery.Slate.Profit
