import Papers.ErrorEnergy
/-! Paper III §8. A pointwise displacement estimate on tails where the density is positive. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}
variable {ι : Type*} [Fintype ι] {R A : ℝ} {X : ℝ → E}
namespace Gauge
variable (P : Gauge ι a) (d : ι → Site E)


def ψ (u : ℝ) (j : ι) := ∫ t in Ioc u 1, P.coefficient j t
def err (X : ℝ → E) (u : ℝ) := X 1 - X u - ∑ j, P.ψ u j • (d j).g

variable {u : ℝ}

lemma tail_le (hu : 0≤u) : volume.restrict (Ioc u 1) ≤ timeMeasure :=
  Measure.restrict_mono (Ioc_subset_Ioc hu le_rfl) le_rfl

omit [Fintype ι] in
lemma coef_int (ha : 0<a) (hu : 0≤u) (hb : 0<b) (hw : ∀ t ∈ Ioc u 1,b ≤ P.ω t)
    (j : ι) : IntegrableOn (P.coefficient j) (Ioc u 1) := by
  have hm := (P.omega_int.mono_measure (tail_le hu)).aemeasurable
  have hn : Measurable (P.W j) := (P.law j).monotone.measurable
  have h : AEStronglyMeasurable (P.coefficient j) (volume.restrict (Ioc u 1)) :=
    (hn.aemeasurable.div (aemeasurable_const.mul hm)).aestronglyMeasurable
  apply (integrable_const (P.U j/(a*b))).mono' h
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hω := hw t ht
  have hz := hb.trans_le hω
  have hp : 0≤P.W j t := (P.law j).density_pos t
  rw [Real.norm_eq_abs,coefficient,abs_of_nonneg (by positivity)]
  exact div_le_div₀ (P.law j).total_pos ((P.law j).density_le t)
    (by positivity) (mul_le_mul_of_nonneg_left hω ha.le)

omit [CompleteSpace E] in
lemma proj_ac (H : Speed R X) (y : E) : AbsolutelyContinuousOnInterval (fun r => ⟪y,X r⟫) 0 1 := by
  have h := H.ac (⟨y,‖y‖^2/2,y⟩ : Site E)
  unfold plane Site.test Site.y Site.rest at h
  simpa using h

omit [CompleteSpace E] in
lemma integral_control (H : Speed R X) (ha : 0<a) (hr : a*R^2/2=A)
    (hu : u ∈ Icc (0:ℝ) 1) (hb : 0<b) (hw : ∀ t ∈ Ioc u 1,b ≤ P.ω t) (y : E) :
    a*b*⟪P.err d X u,y⟫ ≤ (∫ t, P.rest d A X t ∂timeMeasure) + (a*b/2)*‖y‖^2 := by
  have hp := (proj_ac H y).mono (c:=u) (d:=1) (by
    rw [uIcc_of_le hu.2,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hu.1 le_rfl)
  have hd := hp.intervalIntegrable_deriv.1
  have hm (j) : IntegrableOn (fun t => P.coefficient j t * ⟪(d j).g,y⟫) (Ioc u 1) :=
    (P.coef_int ha hu.1 hb hw j).mul_const _
  have he : IntegrableOn (fun t => ∑ j,P.coefficient j t * ⟪(d j).g,y⟫) (Ioc u 1) :=
    integrable_finsetSum _ (fun j _ => hm j)
  have hh := P.rest_int d H A
  have hi := hh.mono_measure (tail_le hu.1)
  have hc := (P.control d H ha hr hb y).filter_mono (ae_mono (tail_le hu.1))
  have hb' := integral_mono_ae ((hd.sub he).const_mul (a*b))
    (hi.add (integrable_const (a*b/2*‖y‖^2))) (show ∀ᵐ t ∂volume.restrict (Ioc u 1),
      a*b*(deriv (fun r => ⟪y,X r⟫) t-∑ j,P.coefficient j t * ⟪(d j).g,y⟫) ≤
      P.rest d A X t + a*b/2*‖y‖^2 from by
        filter_upwards [hc,ae_restrict_mem measurableSet_Ioc] with t ht ht'
        exact ht (hw t ht'))
  simp only [Pi.add_apply,Pi.sub_apply] at hb'
  have hft := hp.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hu.2] at hft
  rw [integral_const_mul,integral_sub hd he,hft,integral_finsetSum Finset.univ (fun j _ => hm j),
    integral_add hi (integrable_const _),setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hu.2),smul_eq_mul] at hb'
  simp_rw [integral_mul_const] at hb'
  rw [err,inner_sub_left,inner_sub_left,sum_inner,real_inner_comm y (X 1),real_inner_comm y (X u)]
  simp only [real_inner_smul_left,ψ]
  apply hb'.trans
  refine add_le_add (setIntegral_mono_set hh (P.rest_pos d H ha hr)
    (Eventually.of_forall (fun _ h => Ioc_subset_Ioc hu.1 le_rfl h))) ?_
  exact mul_le_of_le_one_left (by positivity) (by linarith only [hu.1])

omit [CompleteSpace E] in
theorem error_bound (H : Speed R X) (ha : 0<a) (hr : a*R^2/2=A)
    (hu : u ∈ Icc (0:ℝ) 1) (hb : 0<b) (hw : ∀ t ∈ Ioc u 1,b ≤ P.ω t) :
    a*b/2*‖P.err d X u‖^2 ≤ ∫ t, P.rest d A X t ∂timeMeasure := by
  have h := P.integral_control d H ha hr hu hb hw (P.err d X u)
  rw [real_inner_self_eq_norm_sq] at h
  linarith only [h]

end Gauge
end TwoQuery.Dual
end PL01.Family
