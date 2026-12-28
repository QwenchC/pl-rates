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
variable (H : Y.Good) (T : (Y.row false).Root) (M : Linked false F)
include H T M

omit T M in
lemma live : (Y.row false).g≠0 := (div_pos H.y H.k).ne'
lemma rise (h₀ : q 0=Y.s) (hq : DifferentiableAt ℝ q 0)
    (hb : Y.s=0 ∨ HasDerivAt (fun t => (trace F t).balance (Y.row false) (q t)) 0 0)
    (hr : Plane.Rise (fun t => (F t).merit (q t)) s) : 0≤(F s).merit (q s) := by
  have he := M.margin_near (q:=q) H
  have ht := M.along.stationary T rfl (live H) h₀ hq hb
  exact hr (he.eq_of_nhds.trans (M.along.init T h₀)).ge (ht.congr_of_eventuallyEq he)

variable {p : ℝ → ℝ → ℝ} {d a : ℝ}

lemma fixed_balance (h₀ : ∀ r,p r 0=Y.s) (hp : ∀ r, HasDerivAt (p r) (d*r) 0)
    (hc : Chosen (fun r t => (F t).balance (p r t)) a) :
    HasDerivAt (fun t => (trace F t).balance (Y.row false) (p a t)) 0 0 := by
  have he := hc.congr (g:=fun r t => (trace F t).balance (Y.row false) (p r t))
    (fun r => M.balance_near H T (by rw [h₀];exact H.s) (hp r).continuousAt)
  exact M.along.lock T h₀ hp he

lemma price (h₀ : q 0=Y.s) (hq : ContinuousAt q 0)
    (hb : HasDerivAt (fun t => (trace F t).balance (Y.row false) (q t)) 0 0)
    (hr : Plane.Rise (fun t => (F t).balance (q t)) s) : 0≤(F s).balance (q s) := by
  have he := M.balance_near H T (by rw [h₀];exact H.s) hq
  exact hr (le_trans (M.along.start T h₀) he.eq_of_nhds.symm.le) (hb.congr_of_eventuallyEq he)
end Linked

end PL01.Family.TwoQuery.Slate.Motion
