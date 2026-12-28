import Papers.YarrowFields
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

namespace Germ
lemma beta : AnalyticAt ℝ (fun e => (low e).β) Delta.mark := by
  have h := ((analyticAt_const (v:=(1:ℝ))).div germ_C solved.C.ne').add (germ_t.mul germ_t)
  exact sqrt_analytic (f:=fun e => 1/(low e).C+(low e).t*(low e).t)
    h (Real.sqrt_pos.mp solved.beta)
lemma X : AnalyticAt ℝ (fun e => (low e).x) Delta.mark := base.germ_x
lemma t₁ : AnalyticAt ℝ (fun e => (params e).t) Delta.mark := by
  have x : AnalyticAt ℝ (fun e => (params e).x) Delta.mark := X
  have o : AnalyticAt ℝ (fun e => (params e).o) Delta.mark := germ_o
  have z : AnalyticAt ℝ (fun e => (params e).z) Delta.mark := germ_z
  have t : AnalyticAt ℝ (fun e => (params e).beta) Delta.mark := beta
  have hp := side.jump_sq
  rw [sq,sq] at hp
  have h₁ := sqrt_analytic ((o.mul o).sub ((x.mul t).mul (x.mul t))) (sub_pos.mpr hp)
  exact (x.mul t).div (z.mul h₁) (mul_pos side.z (Real.sqrt_pos.mpr (sub_pos.mpr hp))).ne'

lemma params_an (i : Fin Gamma.cfg.n) :
    AnalyticAt ℝ (fun e => (params e).v i) Delta.mark := by
  change Fin 6 at i
  fin_cases i
  · exact X
  · exact germ_B
  · exact germ_C
  · exact germ_S
  · exact beta
  exact analyticAt_const
end Germ

open PL01.Family.TwoQuery.Slate.Boundary.Germ in
lemma positive : ∀ᶠ e in 𝓝 Delta.mark,OpenSide (params e) := by
    filter_upwards [continuousAt_const.eventually_lt X.continuousAt solved.x,
      continuousAt_const.eventually_lt germ_B.continuousAt solved.B,
      continuousAt_const.eventually_lt germ_y.continuousAt solved.y,
      continuousAt_const.eventually_lt germ_C.continuousAt solved.C,
      continuousAt_const.eventually_lt t₁.continuousAt side.t,
      continuousAt_const.eventually_lt germ_tau.continuousAt solved.tau,
      continuousAt_const.eventually_lt beta.continuousAt solved.beta]
      with e a b c d f g h
    exact ⟨a,b,c,d,f,g,h⟩

lemma transform :
    (fun x => Gamma.system.real Gamma.cfg.n x (params x).v) =ᶠ[𝓝 Delta.mark]
      (fun x => (key x).system (params x).t) := by
  filter_upwards [along,positive] with u hu hp
  have h := hp.formula (cast_t _)
  rw [show (params u).e=u from rfl,show project ((params u).row true)=key u from cast_key hu] at h
  exact h

end PL01.Family.TwoQuery.Slate.Boundary
