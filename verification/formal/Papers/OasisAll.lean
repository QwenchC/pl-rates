import Papers.OasisStationary
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {x : ℝ} {v : ℝ → Point Upper.cfg} {Y : Upper.Data}

open PL01.Family.TwoQuery.Dual
universe u
/-- The e-chart at the low end, the regular charts, and the compact chart. -/
def chosen (p : ℝ) := if p≤1/2 then lowChart p else Upper.shape (1-p)
variable {p : ℝ}
theorem solution_all (hp : 0<p) (hp' : p<1) : (chosen p).Working ∧ (chosen p).a=p/(1-p) := by
  rw [chosen]
  split
  next h => exact ⟨low_work hp h,(first_cost _).trans (coordinate_sq hp.le hp')⟩
  next h =>
    refine ⟨Upper.solve ⟨by linarith,by linarith⟩,?_⟩
    change (1-(1-p))/(1-p)=_
    rw [sub_sub_cancel]
theorem guaranteed (hp : 0<p) (hp' : p<1) :
    ∃ b δ : ℝ,PolicyBound.{u} p (chosen p).Q (chosen p).d b δ := by
  obtain ⟨h,ha⟩ := solution_all hp hp'
  exact ⟨_,_,h.bound hp hp' ha⟩
theorem coin (hp : 0<p) (hp' : p<1) :
    ∃ b d₁ δ₁ d₂ δ₂ ε : ℝ,0<ε ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
      ∀ F : Smooth V,Lift.convexPL p F → 0<F.f 0 →
      (F.f (Oracle.query F (policy d₁ b δ₁) 2)+F.f (Oracle.query F (policy d₂ b δ₂) 2))/2 ≤
        ((chosen p).Q-ε)*F.f 0 := by
  obtain ⟨b,_,_,_,_,_,_,hc⟩ := guaranteed.{u} hp hp'
  exact ⟨b,hc⟩

end PL01.Family.TwoQuery.Slate
