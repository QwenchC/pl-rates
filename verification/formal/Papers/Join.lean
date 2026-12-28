import Papers.Plateau
/-! Glue local models through an open annulus of exact agreement. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Remote
open ContinuousLinearMap
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [CompleteSpace E] [CompleteSpace V]
variable {q p p' ℓ t s δ a b r : ℝ} {x y : E}

def joinAt {Y : Type*} (R : ℝ) (f h : E → Y) (x : E) := if ‖x‖ ≤ R+3 then f x else h x

lemma join_models {R : ℝ} {f h : E → ℝ} {g k : E → E}
    (A : Local p ℓ 1 f g) (B : Local p ℓ 1 h k)
    (he : ∀ x, R < ‖x‖ → ‖x‖ < R+6 → f x=h x) :
    Local p ℓ 1 (joinAt R f h) (joinAt R g k) := by
  have hg (x : E) (h1 : R < ‖x‖) (h2 : ‖x‖ < R+6) : g x=k x := by
    apply (A.grad _).unique
    apply (B.grad _).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt h1,
      continuous_norm.continuousAt.eventually_lt continuousAt_const h2] with z hz hz'
    exact he _ hz hz'
  apply local_cover
  intro x
  rcases le_or_gt ‖x‖ (R+3) with hx|hx
  · refine ⟨f,g,A,fun y hxy => ?_⟩
    have hy : ‖y‖ < R+6 := by linarith [norm_le_norm_sub_add y x,norm_sub_rev x y]
    unfold joinAt
    split_ifs with h
    · exact ⟨rfl,rfl⟩
    exact ⟨(he y (by linarith) hy).symm,(hg y (by linarith) hy).symm⟩
  refine ⟨h,k,B,fun y hxy => ?_⟩
  have hy : R < ‖y‖ := by linarith [norm_le_norm_sub_add x y]
  unfold joinAt
  split_ifs with h
  · exact ⟨he y hy (by linarith),hg y hy (by linarith)⟩
  exact ⟨rfl,rfl⟩

end PL01.Family.Remote
