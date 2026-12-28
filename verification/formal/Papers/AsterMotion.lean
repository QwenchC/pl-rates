import Papers.AsterTravel
import Papers.AsterDirections
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

def raw₀ (i : Fin 3) := X.A.displacement i+X.N.displacement i
def raw₁ (i : Fin 3) := X.B.displacement i+X.J.displacement i
def fx (v : Vec) := v 0+X.x*v 1
def fy (v : Vec) := X.x*X.fx v+X.y^2*v 1

lemma motion₀ (G : Space) :
    ⟪G,move X.x X.y X.z X.A+move X.x X.y X.z X.N⟫=
    (X.R^2-X.V^2)/2-loss (way₀ X.k X.ρ X.s X.L) G X.V X.R := by
  refine join_motion (I:=X.A) (J:=X.N) X.first.entry X.first.exit X.first.left
    X.first.finish.symm X.first.mid.symm X.first.run.cont ?_ ?_ _
  · rw [X.iA]
    exact fun _ ht => (join_left ht.2).symm
  rw [X.iN]
  intro t ht
  rw [way₀,join_right X.first.joint (X.first.mid.ge.trans ht.1)]
lemma motion₁ (G : Space) :
    ⟪G,move X.x X.y X.z X.B+move X.x X.y X.z X.J⟫=
    (X.r^2-X.V^2)/2-loss (way₁ X.x X.y X.b X.z X.o X.w X.t X.l) G X.V X.r := by
  refine join_motion (I:=X.B) (J:=X.J) X.next.entry X.next.exit X.next.left
    X.next.finish.symm X.next.mid.symm X.next.run.cont ?_ ?_ _
  · rw [X.iB]
    exact fun _ ht => (join_left ht.2).symm
  rw [X.iJ]
  intro t ht
  rw [way₁,join_right X.next.joint (X.next.mid.ge.trans ht.1)]

lemma see₀ (I J : Lens) : ⟪g₀,move X.x X.y X.z I+move X.x X.y X.z J⟫=
    X.fx (fun i => I.displacement i+J.displacement i) := by
  simp [dot₀,move,realize,Planar.point,fx]
  ring
lemma see₁ (I J : Lens) : ⟪g₁ X.x X.y,move X.x X.y X.z I+move X.x X.y X.z J⟫=
    X.fy (fun i => I.displacement i+J.displacement i) := by
  simp [dot₁,move,realize,Planar.point,fy,fx]
  ring
lemma x₀ : X.fx X.raw₀=(X.R^2-X.V^2)/2 := by
  have h := X.motion₀ g₀
  rw [X.see₀,loss_flat X.first.run.order (fun t _ => X.first.dx₀ t),sub_zero] at h
  exact h
lemma x₁ : X.fx X.raw₁=(X.r^2-X.V^2)/2-X.J₀ := (X.see₀ X.B X.J).symm.trans
  ((X.motion₁ _).trans (congrArg (fun a => (X.r^2-X.V^2)/2-a) X.next.pay₀.val))
lemma y₀ : X.fy X.raw₀=(X.R^2-X.V^2)/2-X.F₀ := (X.see₁ X.A X.N).symm.trans
  ((X.motion₀ _).trans (congrArg (fun a => (X.R^2-X.V^2)/2-a) X.first.pay₁.val))
lemma y₁ : X.fy X.raw₁=(X.r^2-X.V^2)/2 := by
  have h := X.motion₁ (g₁ X.x X.y)
  rw [X.see₁,loss_flat X.next.run.order (fun t _ => X.next.own_y t),sub_zero] at h
  exact h
end Fit

end PL01.Family.TwoQuery.Pattern
