import Papers.AcornScore
import Papers.TansyRescaled
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open PL01.Family.TwoQuery.Pattern

def adjoint (X : Chart) := 1/X.inv*X.g*X.s/X.z*((X.P10-X.x*X.P11/X.y)/X.a)+
    1/X.inv*X.x*(X.P12/X.z/X.a)

section
variable {X : Chart} (H : X.Root)
include H

lemma coord₀ : H.fit.raw₁ 0=X.P10-X.x*X.P11/X.y := by
  have ht : H.fit.raw₁ 0=X.n/X.o := by
    simp only [Fit.raw₁,Fit.B,Fit.J,Lens.displacement,pairB,tailB,totalStep,Chart.Root.fit,
      Chart.n,Matrix.cons_val_zero]
    have hb := H.base
    have hy := H.side
    have hl := H.last
    rw [H.orient]
    field_simp
    ring
  have hb := H.base
  have hy := H.side
  have hp := H.Bpos
  have he := H.b2.trans H.ellipse
  rw [ht,Chart.P10,Chart.P11,H.orient]
  field_simp
  linear_combination (norm:=ring) X.n * X.B * he

lemma coord₂ : H.fit.raw₁ 2=X.P12/X.z := by
  simp [Fit.raw₁,Fit.B,Fit.J,Lens.displacement,pairB,tailB,totalStep,Chart.Root.fit,Chart.P12]
  have hl := H.last
  have hz := H.height
  field_simp

lemma adjoint_eq : H.fit.adj=adjoint X := by
  rw [Fit.adj_eq,Fit.u₂,Fit.v₀,coord₀ H,coord₂ H]
  rfl
end

lemma retained_eq {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) : retained p=adjoint (chosen p) := by
  rw [(parameters hp.1 hp.2).2]
  exact adjoint_eq (solution_all hp.1 hp.2).1.1

lemma rescaled {Y : Upper.Data} (H : Y.Good) : adjoint Y.row=Y.e^5*scaledCarry Y := by
  rw [adjoint,H.P10,H.P11,H.P12]
  simp only [Upper.Data.row,Upper.Data.Good.x_eq,scaledCarry]
  have he := H.pos
  have hy := H.y
  have hz := H.Z
  have hp := H.p
  have hi : 0<Y.iv := by
    have hm : 0<Y.iv/Y.e^2 := H.root.inv_gt
    simpa using (lt_div_iff₀ (sq_pos_of_pos he)).mp hm
  field_simp

end PL01.Family.TwoQuery.Slate.Expansion
