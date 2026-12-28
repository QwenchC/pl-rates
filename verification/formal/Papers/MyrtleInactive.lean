import Papers.MyrtleLink
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {P : Sample Y} {s t u v : ℝ}
variable {F : ℝ → Sample Y} {q : ℝ → ℝ}
namespace Linked
variable (H : Y.Good) (T : (Y.row off).Root) (M : Linked off F)
include H T M

lemma lift_near (h₀ : q 0=0) (hq : ContinuousAt q 0) :
    (fun t => (F t).compare (q t)) =ᶠ[𝓝 0] (fun t => (trace F t).comparison (Y.row off) (q t)) := by
  have ht : ContinuousAt (fun t => (F t).lifted (q t)) 0 := by
    have hk := M.k_cont T
    unfold Sample.lifted Sample.L
    fun_prop
  have hs : 0<(F 0).lifted (q 0) := by
    rw [Sample.lifted,Sample.L,M.start T,h₀,mul_zero,add_zero,← sq,Real.sqrt_sq H.k.le,
      add_sub_cancel_right,Raw.alpha_eq]
    exact H.alpha
  filter_upwards [M.check,continuousAt_const.eventually_lt ht hs] with t hu he
  exact hu.compare H off he

omit M T in
lemma rise_free (T : (Y.row true).Root) (N : Linked true F)
    (hr : Plane.Rise (fun t => (F t).free) s) : 0≤(F s).free := by
  apply hr
  · exact ((N.free_near H).eq_of_nhds.trans (N.along.free_init T rfl)).ge
  exact (N.along.free_deriv T rfl rfl).congr_of_eventuallyEq (N.free_near H)

omit M T in
lemma rise_compare (T : (Y.row true).Root) (N : Linked true F)
    (h₀ : q 0=0) (hq : DifferentiableAt ℝ q 0)
    (hr : Plane.Rise (fun t => (F t).compare (q t)) s) : 0≤(F s).compare (q s) := by
  have he := N.lift_near H T h₀ hq.continuousAt
  apply hr
  · exact (he.eq_of_nhds.trans (N.along.compare_init T rfl h₀)).ge
  exact (N.along.compare_deriv T rfl rfl h₀ hq).congr_of_eventuallyEq he
end Linked

end PL01.Family.TwoQuery.Slate.Motion
