import Papers.NerineRiemann
import Papers.NerinePolicy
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
variable [CompleteSpace E] {F : Smooth E} {A B P H C U V X : E}

def continuousLoss (q : Plan) (F : Smooth E) :=
  q.mean (score q F q.h q.c₀ q.b₀) (score q F q.d q.c₁ q.bf)
    (∫ s in (0:ℝ)..1, intervalScore q F s)

lemma score_continuous (q : Plan) (F : Smooth E) : Continuous (intervalScore q F) := by
  have hc : Continuous F.f := continuous_iff_continuousAt.mpr
    (fun _ => (F.grad _).hasFDerivAt.continuousAt)
  have hg := F.cont
  unfold intervalScore
  by_cases he : cutoff q ≤ ‖negGrad F 0‖
  · simp only [score_eq,ite_eq_left he]
    exact continuous_const
  simp only [score_eq,ite_eq_right he]
  simp only [negGrad,inc]
  fun_prop

lemma finite_limit (q : Plan) (F : Smooth E) :
    Tendsto (finiteLoss q F) atTop (𝓝 (continuousLoss q F)) := by
  unfold finiteLoss continuousLoss Plan.mean
  exact tendsto_const_nhds.add
    (tendsto_const_nhds.mul (convergence (score_continuous q F)))

lemma bound_limit (q : Plan) :
    Tendsto (fun n => bound q (mesh q n)) atTop (𝓝 (bound q 0)) := by
  have ht : Tendsto (mesh q) atTop (𝓝 0) := by
    have h := tendsto_natCast_atTop_atTop.const_div_atTop (q.L*diam q^2/4)
    simpa only [div_div,show mesh q=(fun n : ℕ => q.L*diam q^2/(4*n)) from rfl]
      using h
  exact (show Continuous (bound q) by unfold bound; fun_prop).continuousAt.tendsto.comp ht

theorem continuous (g : Ready q) (h : 0 < margin q) (m : Model q.D F) (f : F.f 0=1) :
    continuousLoss q F ≤ bound q 0 :=
  le_of_tendsto_of_tendsto (finite_limit q F) (bound_limit q)
    ((eventually_gt_atTop (0:ℕ)).mono fun _ hn => finite g h m f hn)

end PL01.Family.Coin.Seeds.Interval
