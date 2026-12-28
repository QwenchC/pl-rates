import Papers.SpruceMatch
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Upper
def rawRate (w : ℝ) := (atE path w).rate
lemma trend (hw : w∈Ioc (0:ℝ) (1/2)) :
    AnalyticAt ℝ grossRate w ∧ 0<grossRate w ∧ 0<deriv grossRate w := by
  have h := regular (s:=w) ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have h₀ : 1<rawRate w := sub_pos.mp (show 0<(atE path w).rate1 from h.rate1_pos)
  have hv : AnalyticAt ℝ rawRate w := h.germ_rate
  have h₁ : 0<deriv ((fun r => r)+rawRate) w := h.trend_up
  rw [((hasDerivAt_id' w).add hv.differentiableAt.hasDerivAt).deriv] at h₁
  have hu : AnalyticAt ℝ (fun r : ℝ => r) w := analyticAt_id
  have he := (hu.pow 3).mul hv
  have ht : 0<w := hw.1
  have hr : 0<rawRate w := by linarith
  refine ⟨he,mul_pos (pow_pos ht _) hr,?_⟩
  change 0<deriv ((fun u => u^3)*rawRate) w
  have hd : HasDerivAt (fun u : ℝ => u^3) (3*w^2) w := by simpa using! (hasDerivAt_id' w).pow 3
  rw [(hd.mul hv.differentiableAt.hasDerivAt).deriv]
  have hh : 0<3*rawRate w+w*deriv rawRate w := by nlinarith [hw.2]
  linarith only [mul_pos (sq_pos_of_pos ht) hh]

lemma reverse_an (s : ℝ) : AnalyticAt ℝ (fun p : ℝ => 1-p) s := analyticAt_const.sub analyticAt_id
theorem panel : Panel (1/2) 1 (fun p => shape (1-p)) (fun p => grossRate (1-p)) := by
  refine ⟨by norm_num,by norm_num,le_rfl,fun p h => (smooth (uBound h)).comp (reverse_an p),
    fun _ h => (solve (uBound h)).1,?_,fun _ h => congrArg Chart.Q (lastMatch h),
    fun _ h => (congrArg Chart.decay (lastMatch h)).trans (gross (uBound h)),
    fun _ h => gross (uBound h),
    fun p h => (trend (uBound h)).1.comp (reverse_an p),fun _ h => (trend (uBound h)).2.1,?_⟩
  · intro p _
    change (1-(1-p))/(1-p)=_
    rw [sub_sub_cancel];rfl
  intro p hp
  have hh := trend (uBound hp)
  have hr := hh.1.differentiableAt.hasDerivAt.comp p ((hasDerivAt_id' p).const_sub 1)
  exact (show deriv (fun p => grossRate (1-p)) p=_ from hr.deriv).trans_lt
    (mul_neg_of_pos_of_neg hh.2.2 (by norm_num))
end Upper

end PL01.Family.TwoQuery.Slate
