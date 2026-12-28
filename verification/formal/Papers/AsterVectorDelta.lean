import Papers.AsterMotion
import Papers.AsterPrice
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

lemma x_delta : X.fx X.raw₀-X.fx X.raw₁=X.a*(X.d+X.x) := by
  rw [X.x₀,X.x₁,X.jpay]
  ring
lemma y_delta : X.fy X.raw₀-X.fy X.raw₁=X.a*(X.d*X.x+(X.x^2+X.y^2)) := by
  rw [X.y₀,X.y₁,X.fpay]
  ring
lemma next_delta : X.raw₀ 1-X.raw₁ 1=X.a := by
  apply mul_left_cancel₀ (pow_ne_zero 2 X.hy.ne')
  have h := X.y_delta
  rw [fy,fy] at h
  linear_combination (norm:=ring) h-X.x*X.x_delta
lemma first_delta : X.raw₀ 0-X.raw₁ 0=X.a*X.d := by
  have h := X.x_delta
  rw [fx,fx] at h
  linear_combination (norm:=ring) h-X.x*X.next_delta

lemma last_delta (h : X.P.U 2≠0) : X.raw₀ 2=X.raw₁ 2 := by
  have h₀ := X.motion₀ (g₂ X.z)
  have h₁ := X.motion₁ (g₂ X.z)
  have p : loss (way₀ X.k X.ρ X.s X.L) (g₂ X.z) X.V X.R=X.F₂ := X.first.pay₂.val
  have q : loss (way₁ X.x X.y X.b X.z X.o X.w X.t X.l) (g₂ X.z) X.V X.r=X.J₂ :=
    X.next.pay₂.val
  have he : X.F₂=X.R^2/2-X.q := mul_left_cancel₀ h X.mass_F
  have hj : X.J₂=X.r^2/2-X.q := by rw [J₂,X.q_eq];ring
  rw [p,he] at h₀
  rw [q,hj] at h₁
  simp [move,realize,Planar.point] at h₀ h₁
  apply mul_left_cancel₀ (pow_ne_zero 2 X.hz.ne')
  unfold raw₀ raw₁
  linear_combination (norm:=ring) h₀ - h₁
end Fit

end PL01.Family.TwoQuery.Pattern
