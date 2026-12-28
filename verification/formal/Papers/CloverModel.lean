import Papers.CloverCheck
import Papers.TansyOrder
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Decimals
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open PL01.Family.TwoQuery.Pattern

def fromChart (X : Chart) : Numbers :=
  ⟨1+X.d,1+X.d-X.separation,Expansion.adjoint X,X.Q⟩

lemma chosen_values {p : ℝ} (hp : p∈Ioo (0:ℝ) 1) : numbers p=fromChart (chosen p) := by
  have he : nextStep p=firstStep p-(chosen p).separation := by
    rw [← separation_eq hp,sub_sub_cancel]
  rw [numbers,he,Expansion.retained_eq hp];rfl

lemma carry {X : Chart} (H : X.Root) :
    Expansion.adjoint X=1/X.inv*X.g*X.s/X.z*(X.n/X.o/X.a)+
      1/X.inv*X.x*((m₁ X.w X.τ X.t+m₀ X.b X.l X.β/X.l)/X.C/X.a) := by
  rw [← Expansion.adjoint_eq H,Fit.adj_eq,Fit.u₂,Fit.v₀,Expansion.coord₂ H]
  have h : H.fit.raw₁ 0=X.n/X.o := by
    simp only [Fit.raw₁,Fit.B,Fit.J,Lens.displacement,pairB,tailB,totalStep,Chart.Root.fit,
      Chart.n,Matrix.cons_val_zero]
    have hb := H.base
    have hy := H.side
    have hl := H.last
    rw [H.orient]
    field_simp
    ring
  have hz := H.height
  have hl := H.last
  have hm : X.P12/X.z=(m₁ X.w X.τ X.t+m₀ X.b X.l X.β/X.l)/X.C := by
    rw [Chart.P12,← H.z2];field_simp
  rw [h,hm]
  rfl

def delta (Y : Delta.Data) : Numbers :=
  ⟨1+Y.d,1+Y.d-Y.sep,Y.X*Y.m1/(Y.C*Y.inv),(1-Y.x)/Y.inv⟩

lemma delta_eq {Y : Delta.Data} (H : Y.Solved) : fromChart Y.row=delta Y := by
  rw [fromChart,H.separation,carry H.root]
  simp only [Delta.Data.row,H.m1,same_m₀,zero_mul,mul_zero,zero_div,zero_add,add_zero]
  have he := H.pos
  have hc := H.C
  have hi : 0<Y.inv := H.root.inv_gt
  have ht : 1/Y.inv*Y.x*(Y.e*Y.m1/Y.C/Y.e^2)=Y.X*Y.m1/(Y.C*Y.inv) := by
    rw [Delta.Data.x];field_simp
  rw [ht];rfl

def midT (Y : Alpha.Data) := (1/2)*((1/((Y.t*Y.t)+(1/(Y.w*Y.w))))-(1/((1/(Y.w*Y.w))+(Y.tau*Y.tau))))
def midN (Y : Alpha.Data) := (1/2)*(((Y.b*(Real.arctan ((Y.b*Y.post)/(1+(Y.beta*(Y.l*(Y.b*Y.b)))))))+(Y.beta*(1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))))-(Y.l*(1/((1/(Y.b*Y.b))+(Y.l*Y.l)))))
def middle (Y : Alpha.Data) : Numbers :=
  ⟨1+Y.d,1+Y.d-Y.sep,1/(Y.inv false)*(Y.y/Y.k)*Y.s/Y.z*(Y.term247/Y.o/(Y.e*Y.e))+
   1/(Y.inv false)*Y.x*((midT Y+midN Y/Y.l)/Y.C/(Y.e*Y.e)),Y.score⟩

lemma middle_eq {Y : Alpha.Data} (H : Y.Good) (K : (Y.row false).Root) :
    fromChart (Y.row false)=middle Y := by
  have ha : m₁ Y.w Y.tau Y.t=midT Y := by
    rw [H.rightA.2.1];simp only [midT,moment1,len];ring
  have hn : m₀ Y.b Y.l Y.beta=midN Y := by
    rw [H.rightN.1];simp only [midN,Alpha.Data.post,moment0,ang,len];ring
  rw [fromChart,H.separation,carry K,H.base_n,Y.score_eq]
  simp only [Alpha.Data.row,ha,hn,Alpha.Data.g,Bool.false_eq_true,↓reduceIte,sq]
  rfl

end PL01.Family.TwoQuery.Slate.Decimals
