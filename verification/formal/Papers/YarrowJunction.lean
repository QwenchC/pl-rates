import Papers.YarrowCurve
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

def zone := Ioo (ratio leftEnd) (ratio rightEnd)
lemma within : zone ⊆ Ioo (0:ℝ) 1 :=
  Ioo_subset_Ioo (ratio_pos ends.1).le (ratio_lt _).le
lemma inside : p₃∈zone :=
  ⟨ratio_mono ends.1.le ends.2.1,ratio_mono ordered.1.le ends.2.2.1⟩
lemma open_zone : IsOpen zone := isOpen_Ioo
lemma maps : MapsTo coordinate zone (Ioo leftEnd rightEnd) := by
  intro p hp
  have ht := within hp
  have hr : 0≤rightEnd := (ordered.1.trans ends.2.2.1).le
  exact ⟨lt_of_not_ge ((coord_to ends.1.le ht).not.mpr hp.1.not_ge),
    lt_of_not_ge ((coord_from hr ht).not.mpr hp.2.not_ge)⟩

lemma once : ContDiffOn ℝ 1 (deriv objective) zone := by
  have hc : ContDiffOn ℝ 1 coordinate zone :=
    fun _ hu => (coordinate_an (within hu)).contDiffAt.contDiffWithinAt
  apply (smooth_gradient.comp hc maps).neg.congr
  intro p hp
  have hu := within hp
  change deriv objective p= - -deriv objective (ratio (coordinate p))
  rw [inverse hu.1.le hu.2,neg_neg]

theorem twice : ContDiffOn ℝ 2 objective zone := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n:=1) open_zone).mpr
  exact ⟨fun p hp => (slope (within hp)).differentiableAt.differentiableWithinAt,
    by simp,once⟩
theorem at_third : ContDiffAt ℝ 2 objective p₃ :=
  twice.contDiffAt (open_zone.mem_nhds inside)

lemma chain : deriv gradient =ᶠ[𝓝 Delta.mark]
    (fun s => -(deriv (deriv objective) (ratio s)*deriv ratio s)) := by
  have h : ∀ᶠ u in 𝓝 Delta.mark,ratio u∈zone :=
    (ratio_smooth _).continuousAt (open_zone.mem_nhds inside)
  filter_upwards [h] with u hu
  have hd := (once.contDiffAt (open_zone.mem_nhds hu)).differentiableAt (by norm_num)
  exact (hd.hasDerivAt.comp u (ratio_smooth _).differentiableAt.hasDerivAt).neg.deriv

theorem no_third : ¬DifferentiableAt ℝ (deriv (deriv objective)) p₃ := by
  intro ht
  have hr := ratio_smooth Delta.mark
  have hu : DifferentiableAt ℝ (deriv (deriv objective) ∘ ratio) Delta.mark :=
    ht.comp Delta.mark hr.differentiableAt
  apply third_excluded
  exact (hu.mul hr.deriv.differentiableAt).neg.congr_of_eventuallyEq chain

end PL01.Family.TwoQuery.Slate.Boundary
