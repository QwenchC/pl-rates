import Papers.NerineContinuous
import Papers.NerineRules
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}
open Trails.Arc.Shield
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] {p : ℝ}

structure Valid (q : Plan) : Prop where
  ready : Ready q
  margin : 0 < Interval.margin q
  cap : q.D*q.k ≤ 1

namespace Valid
variable (v : Valid q)
include v
lemma risks [MeasurableSpace Z] [BorelSpace Z] (hp : p=q.D/(1+q.D)) (hn : 0 < n) :
    bound q (mesh q n) ∈ atomRisks Z p (n+2) := by
  have g := v.ready
  refine ⟨?_,family q n,weights q n,family_regular q,weights_nn g,weights_sum q hn,?_⟩
  · unfold bound
    linarith only [v.cap,mul_nonneg (mul_nonneg g.hp.le (sq_nonneg q.W))
      (add_nonneg (g.cost v.margin) (mesh_nn g n))]
  intro F hF hf
  rw [weighted]
  rw [hp] at hF
  exact finite g v.margin hF hf hn

theorem finite_game (hp : p=q.D/(1+q.D)) (hn : 0 < n) :
    atoms p (n+2) ≤ bound q (mesh q n) :=
  at_most (fun _ => v.risks hp hn)

theorem game (hp : p=q.D/(1+q.D)) : Trails.Arc.Shield.full p ≤ bound q 0 := by
  apply ge_of_tendsto (bound_limit q)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (unrestricted p (j:=n+2) (by omega)).trans (v.finite_game hp hn)

variable [CompleteSpace E] {F : Smooth E}
theorem midpoints (hp : p=q.D/(1+q.D)) (h : ConvexPL p F) (hf : F.f 0=1) (hn : 0 < n) :
    finiteLoss q F n ≤ bound q (mesh q n) := by
  rw [hp] at h
  exact finite v.ready v.margin h hf hn

theorem uniform (hp : p=q.D/(1+q.D)) (h : ConvexPL p F) (hf : F.f 0=1) :
    continuousLoss q F ≤ bound q 0 := by
  rw [hp] at h
  exact continuous v.ready v.margin h hf
end Valid

end PL01.Family.Coin.Seeds.Interval
