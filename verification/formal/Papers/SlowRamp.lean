import Family.Corridor
/-! A smooth transition applied to the slow cutoff. It is flat at the outer join. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Remote
open ContinuousLinearMap
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [CompleteSpace E] [CompleteSpace V]
variable {q p p' ℓ t s δ a b r : ℝ} {x y : E}

def ramp (a t : ℝ) := smoothTransition (a*t-1)

lemma ramp_smooth (a : ℝ) : ContDiff ℝ ∞ (ramp a) :=
  smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => a*t-1))

@[simp] lemma ramp_zero (a : ℝ) : ramp a 0=0 := smoothTransition.zero_of_nonpos (by simp)
lemma ramp_one (ha : 2 ≤ a) : ramp a 1=1 := smoothTransition.one_of_one_le (by linarith)
lemma ramp_lt (ht : t < 1) : ramp 2 t < 1 := smoothTransition.lt_one_of_lt_one (by linarith)
lemma ramp_le (a t : ℝ) : ramp a t ≤ 1 := smoothTransition.le_one _

omit [CompleteSpace E] in
lemma ramp_slow (a δ : ℝ) : ContDiff ℝ ∞ (fun x : E => ramp a (slow δ x)) := by
  let f := fun x : E => 1-δ*log (size x)
  have hc : ContDiff ℝ ∞ f := by
    have hh : ContDiff ℝ ∞ (size (E:=E)) := contDiff_const.add (contDiff_id.norm_sq ℝ)
    exact contDiff_const.sub (contDiff_const.mul (hh.log (fun x => (positive x).ne')))
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_or_ge 0 (f x) with hx|hx
  · apply ((ramp_smooth a).comp (hc.pow 2)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hc.continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    change ramp a ((max (f y) 0)^2) = ramp a ((f y)^2)
    rw [max_eq_left hy.le]
  have hs : Continuous (slow δ (E:=E)) := (hc.continuous.max continuous_const).pow 2
  have hb : a*slow δ x < 1 := by
    change a*(max (f x) 0)^2 < 1
    simp [max_eq_right hx]
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(continuous_const.mul hs).continuousAt.eventually (gt_mem_nhds hb)] with y hy
  exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hy))

namespace Tilt
variable (T : Tilt E V)
def adapted (a b : ℝ) : Motion E V where
  W t := T.carried b (ramp a t)
  D t := weight b (ramp a t)
  wreg := (T.motion b).wreg.comp ((ramp_smooth a).of_le (by simp))
  dreg := (T.motion b).dreg.comp ((ramp_smooth a).of_le (by simp))
  pos t := (T.motion b).pos _
  iso t z := (T.motion b).iso _ _

lemma adapted_smooth {F : Smooth V} (hf : ContDiff ℝ ∞ F.f) (a b δ : ℝ) :
    ContDiff ℝ ∞ ((T.adapted a b).fn F δ) := by
  have hc := ramp_slow (E:=E) a δ
  have hW : ContDiff ℝ ∞ (T.carried b) := by unfold carried mix angle; fun_prop
  have hD : ContDiff ℝ ∞ (weight b) := by unfold weight; fun_prop
  exact (hD.comp hc).mul (hf.comp ((hW.comp hc).clm_apply contDiff_id))
end Tilt

end PL01.Family.Remote
