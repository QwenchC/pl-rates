import Papers.CedarFacts
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}
variable {D E : Patch A} {F : System} {P : List Rule} {x y b : ℝ}
variable {v : ℝ → Point A} {e : Expr}

lemma Patch.Tested.analytic_val (H : D.Tested F) (h : (D.obs e).ok=true)
    (hs : |s|<1) : AnalyticAt ℝ (D.val F e) s := by
  have hd : DifferentiableOn ℂ (D.cfun F e) (ball 0 1) :=
    fun z hz => (H.hol h (mem_ball_zero_iff.mp hz)).differentiableWithinAt
  have hx : (s:ℂ)∈ball 0 1 := mem_ball_zero_iff.mpr (by simpa using hs)
  have h₁ := (hd.analyticAt (isOpen_ball.mem_nhds hx)).restrictScalars (𝕜:=ℝ)
  apply ((Complex.reCLM.analyticAt _).comp (h₁.comp (Complex.ofRealCLM.analyticAt s))).congr
  filter_upwards [continuous_abs.continuousAt.eventually_lt
    continuousAt_const hs] with r hr
  change (D.cfun F e r).re=_
  rw [H.real_obs h (le_of_lt hr),Complex.ofReal_re]
lemma Follows.analytic_obs (H : Follows A F P v x) {k : Test} (hr : (⟨e,k⟩ : Rule)∈P) :
    AnalyticAt ℝ (Slate.observe v e) x := by
  obtain ⟨D,hD,hx,hv⟩ := H
  have hc : k.run A (D.obs e)=true := hD.rule _ hr
  have hy : AnalyticAt ℝ (D.val F e) (D.coord x) := hD.analytic_val (Test.valid hc) hx.nh
  apply (hy.comp (D.coord_an x)).congr
  filter_upwards [hv] with t ht
  rw [observe,Function.comp_apply,Patch.val,hD.time_coord,ht];rfl

end PL01.Family.TwoQuery.Slate
