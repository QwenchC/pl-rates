import Papers.SpruceEnvelope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

lemma odds_an (hp : p<1) : AnalyticAt ℝ odds p :=
  analyticAt_id.div (analyticAt_const.sub analyticAt_id) (sub_pos.mpr hp).ne'
lemma sqrt_analytic {f : ℝ → ℝ} (h : AnalyticAt ℝ f p) (hp : 0<f p) :
    AnalyticAt ℝ (fun t => √(f t)) p := by
  have he := ((h.log hp).mul (analyticAt_const (v:=(1/2:ℝ)))).rexp
  apply he.congr
  filter_upwards [continuousAt_const.eventually_lt h.continuousAt hp] with t ht
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ht]
  rfl
lemma coordinate_an (hp : p∈Ioo (0:ℝ) 1) : AnalyticAt ℝ coordinate p :=
  sqrt_analytic (odds_an hp.2) (div_pos hp.1 (sub_pos.mpr hp.2))

lemma coord_slope (hp : p∈Ioo (0:ℝ) 1) :
    HasDerivAt coordinate ((1+odds p)^2/(2*coordinate p)) p :=
  (odds_deriv hp.2).sqrt (div_pos hp.1 (sub_pos.mpr hp.2)).ne'
lemma coord_up (hp : p∈Ioo (0:ℝ) 1) : 0<deriv coordinate p := by
  rw [(coord_slope hp).deriv]
  have h₁ := coordinate_pos hp.1 hp.2
  have h₂ : 0<odds p := div_pos hp.1 (sub_pos.mpr hp.2)
  positivity

lemma coord_ratio (he : 0≤e) : coordinate (ratio e)=e := by
  rw [coordinate,ratio_inv,Real.sqrt_sq he]
lemma coordinate_strict : StrictMonoOn coordinate (Ioo (0:ℝ) 1) := by
  intro x hx y hy he
  by_contra! hu
  have hh : ratio (coordinate y)≤ratio (coordinate x) := by
    rcases hu.eq_or_lt with h₀|h₀
    · exact le_of_eq (congrArg ratio h₀)
    exact (ratio_mono (coordinate_pos hy.1 hy.2).le h₀).le
  rw [inverse hx.1.le hx.2,inverse hy.1.le hy.2] at hh
  exact he.not_ge hh

end PL01.Family.TwoQuery.Slate
