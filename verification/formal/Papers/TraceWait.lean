import Papers.TraceOrder
/-! While profit vanishes the path visits points along a single segment. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
namespace Trace
variable (H : Trace P δ)

def Along (x y z : E) := ‖y-x‖+‖z-y‖=‖z-x‖

lemma onto {a b t : ℝ} (ha : a ∈ H.I) (hb : b ∈ H.I) (hab : a ≤ b)
    (ht : t ∈ Icc (H.τ a) (H.τ b)) : ∃ s ∈ Icc a b, H.τ s=t :=
  intermediate_value_Icc hab (H.ct.mono (Icc_subset_Icc ha.1 hb.2)) ht

lemma fixed (hs : s ∈ H.I) (ht : t ∈ H.I) (hst : s ≤ t) (h : H.B s=H.B t) :
    H.U s=H.U t ∧ ‖H.Y t-H.Y s‖ ≤ ⟪H.U s,H.Y t-H.Y s⟫ := by
  have hh := H.law _ hs _ ht hst
  have hc : ‖H.U t-H.U s‖ ≤ H.K*(H.B t-H.B s) := hh.cost
  have hg : (H.τ t-H.τ s)*(⟪H.U s,(0:E)⟫-‖(0:E)‖) ≤
      ⟪H.U s,H.Y t-H.Y s⟫-‖H.Y t-H.Y s‖+H.K*(2*(H.τ t-H.τ s))*(H.B t-H.B s) :=
    hh.policy 0 (by simp)
  rw [h,sub_self,mul_zero] at hc
  exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hc (norm_nonneg _)))).symm,
    by simpa [h,sub_nonneg] using hg⟩

lemma segment [FiniteDimensional ℝ E] (h : H.Balanced) (ha : a ∈ H.I)
    (hz : ∀ s ∈ Ioo 0 a, H.W s=0) (ht : t ∈ Icc (0:ℝ) (H.τ a)) :
    Along P.x (H.X t) (H.Y a) := by
  obtain ⟨s,hs,rfl⟩ := H.onto H.beg ha ha.1 (by rw [H.τ0];exact ht)
  have hs' : s ∈ H.I := ⟨hs.1,hs.2.trans ha.2⟩
  rw [← H.Y0]
  change Along (H.Y 0) (H.Y s) (H.Y a)
  rcases ha.1.eq_or_lt with he|he
  · have h0 : s=0 := by linarith [hs.1,hs.2]
    simp [Along,h0]
  have hB := H.still h ha hz
  have h1 := le_antisymm (H.accumulates H.beg hs' hs.1)
    ((H.accumulates hs' ha hs.2).trans_eq hB.symm)
  have h2 := h1.symm.trans hB
  obtain ⟨hu,hi⟩ := H.fixed H.beg hs' hs.1 h1
  have hq := (H.fixed hs' ha hs.2 h2).2
  rw [← hu] at hq
  have hnorm : ‖H.U 0‖ ≤ 1 := by
    obtain ⟨w,hw,hw'⟩ := exists_between he
    have hm := H.monotone h H.beg ⟨hw.le,hw'.le.trans ha.2⟩ hw.le
    rw [hz _ ⟨hw,hw'⟩] at hm
    exact le_of_not_gt fun hh => (H.wpos.mpr hh).not_ge hm
  have hm := (real_inner_le_norm (H.U 0) (H.Y a-H.Y 0)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hnorm)
  unfold Along
  refine le_antisymm ?_ ?_
  · rw [inner_sub_right] at hi hq hm;linarith only [hi,hq,hm]
  linarith only [norm_sub_le_norm_sub_add_norm_sub (H.Y a) (H.Y s) (H.Y 0)]

end Trace

end PL01.Family.Interp.Billiard
