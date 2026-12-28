import Papers.SpruceAnalytic
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Chart
variable (Z : Chart)
def component :=
  (m₁ Z.w Z.τ Z.t+m₁ Z.b Z.l Z.β)/Z.B-Z.x/(Z.b*Z.y)*Z.n
def pairCoeff := m₂ Z.w Z.τ Z.t/Z.B-Z.x/(Z.b*Z.y)*m₁ Z.w Z.τ Z.t
def tailCoeff :=
  Z.t*Z.pairCoeff+m₁ Z.b Z.l Z.β/Z.B-Z.x*Z.t/(Z.b*Z.y*Z.l)*m₀ Z.b Z.l Z.β
def separation :=
  Z.d-(Z.γ/Z.C*Z.tailCoeff+Z.g*Z.s/Z.z*Z.component)/(Z.a*Z.inv)
namespace Root
variable (H : X.Root)
include H
lemma component_eq : H.fit.raw₁ 1=X.component := by
  simp only [Fit.raw₁,Fit.B,Fit.J,Lens.displacement,pairB,tailB,totalStep,Root.fit,
    component,Chart.n,Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [H.orient,← H.b2]
  have hb := H.base
  have hy := H.side
  have hl := H.last
  field_simp
  ring

lemma fee_eq : 2*H.fit.T.L 1 2=X.γ/X.C*X.tailCoeff/(X.a*X.inv) := by
  rw [Fit.T,EastLaw.L_eq]
  simp [pairB,tailB,Lens.mat,form,Root.fit,tailCoeff,pairCoeff]
  rw [H.orient,← H.b2,← H.z2]
  have hb := H.base
  have hy := H.side
  have hl := H.last
  have ha := H.pos
  have hz := H.height
  have hi := H.inv_gt
  field_simp
  ring
lemma actual : 1+X.d-H.fit.out=X.separation := by
  have he := H.fit.out_eq
  rw [H.component_eq,H.fee_eq,H.fit.u₂] at he
  change H.fit.out-1=1/X.inv*X.g*X.s/X.z*(X.component/X.a)+_ at he
  rw [separation]
  linear_combination (norm:=ring) -he
end Root
end Chart

lemma separation_eq (hp : p∈Ioo (0:ℝ) 1) :
    firstStep p-nextStep p=(chosen p).separation := by
  rw [firstStep,(parameters hp.1 hp.2).1]
  exact (solution_all hp.1 hp.2).1.1.actual

end PL01.Family.TwoQuery.Slate
