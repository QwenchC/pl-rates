import Papers.RiverSlope
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Chart
variable (Q : Chart)
def duration :=
  Q.g*(Q.s*Pattern.angle Q.W (1/Q.z) Q.s+Q.L*Pattern.angle 1 Q.L Q.α)+
  Q.γ*(Q.t*Pattern.angle Q.w Q.τ Q.t+Q.l*Pattern.angle Q.b Q.l Q.β)

def decay := (1+Q.a)^2*Q.duration/(Q.a*(Q.a+Q.R2)*Q.inv)

lemma Root.measure (H : X.Root) :
    H.fit.dur₀+H.fit.dur₁=X.duration/X.inv := by
  simp only [Fit.dur₀,Fit.dur₁,Fit.A,Fit.N,Fit.B,Fit.J,pairA,pairB,tailA,tailB,
    Lens.duration,Root.fit,duration]
  ring
lemma Root.decay_energy (H : X.Root) :
    X.decay=(1+X.a)^2*(X.Q+X.z^2+2*(1/X.inv)*X.y^2)/(X.a+X.R2) := by
  have he := H.fit.total_price
  rw [H.measure] at he
  change X.duration/X.inv=X.a*(X.Q+X.z^2+2*(1/X.inv)*X.y^2) at he
  have hm := H.inv_gt
  have ha := H.pos
  have hr : 0<X.a+X.R2 := H.pos.trans_le
    (le_add_of_nonneg_right ((sq_nonneg _).trans_eq H.Rsq))
  rw [decay]
  field_simp at he ⊢
  exact he
end Chart

end PL01.Family.TwoQuery.Slate
