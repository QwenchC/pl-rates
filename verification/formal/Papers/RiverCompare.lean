import Papers.RiverSlack
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
open PL01.Family.TwoQuery.Dual
open Interp Planar
variable {a b c d e f h k l m p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {P T : Law a} {g : Data Space} {i : Fin 3}
variable {X Y : Fit}

namespace Fit
def offsetBill (X Y : Fit) :=
  Planar.cost Y.a Y.R*volumeRate X.P+Planar.cost Y.a Y.r*volumeRate X.T

/-- Freeze the reference weights at X; the sites and both feasible paths come
from Y. No smoothness of the weights as functions of the parameter is used. -/
theorem Stationary.compare (HX : X.Stationary) (HY : Y.Stationary) :
    (Y.Q-X.Q)*initial Y.a Y.R+(Y.d-X.d)*(X.u*Y.x-X.u*X.x) ≤
      (X.a/Y.a-1)*X.offsetBill Y := by
  let u := -(1+Y.d)-X.out*Y.x-X.adj
  let v := -X.out*Y.y
  let G := table Y.a Y.R Y.r (1+Y.d) Y.x Y.y Y.z Y.radius u v
  have he₀ : (G 0).rest=Planar.cost Y.a Y.R := tableE 0
  have he₁ : (G 1).rest=Planar.cost Y.a Y.r := tableE 1
  have hb := HY.base
  have h₀ : Travel Y.a (G 0) (fun t => Y.path₀ (t*Y.R)) :=
    travel_rescale Y.pos hb.Rpos he₀ (hb.tipX.trans tableY.1.symm) hb.fst
  have h₁ : Travel Y.a (G 1) (fun t => Y.path₁ (t*Y.r)) :=
    travel_rescale Y.pos hb.rpos he₁ (hb.tipY.trans tableY.2.1.symm) hb.snd
  have hl := variation X.P X.pos Y.pos h₀ (by
    intro t ht i
    rw [he₀]
    dsimp only [G]; rw [slack_rescale,sub_nonneg]
    exact hb.capX _ ⟨mul_nonneg ht.1 hb.Rpos,mul_le_of_le_one_left hb.Rpos ht.2⟩ i)
  have hr := variation X.T X.pos Y.pos h₁ (by
    intro t ht i
    rw [he₁]
    dsimp only [G]; rw [slack_rescale,sub_nonneg]
    exact hb.capY _ ⟨mul_nonneg ht.1 hb.rpos,mul_le_of_le_one_left hb.rpos ht.2⟩ i)
  have hi : (G 0).val=initial Y.a Y.R := by
    change Planar.cost Y.a Y.R+‖ax 0‖^2/2=_
    rw [axis_norm,one_pow];rfl
  have hz : (G 2).val=Y.Q*initial Y.a Y.R := by
    change Planar.cost Y.a Y.radius+‖Y.z • ax 2‖^2/2=_
    rw [norm_smul,Real.norm_eq_abs,axis_norm,mul_one,sq_abs];exact HY.terminal.symm
  have ho : ⟪(G 0).g,(G 2).g⟫=0 := by
    change ⟪ax 0,Y.z • ax 2⟫=0
    rw [EuclideanSpace.basisFun_inner];simp [ax]
  have hx : ⟪(G 0).g,(G 1).g⟫=Y.x := by
    change ⟪ax 0,Y.x • ax 0+Y.y • ax 1⟫=Y.x
    rw [EuclideanSpace.basisFun_inner];simp [ax]
  have hs : Probes G X.d X.out X.adj (Y.d-X.d) 0 :=
    table_probe Y.a Y.R Y.r X.d Y.x Y.y Y.z Y.radius Y.d X.out X.adj
  have hh := HX.certificate.original hs
  rw [sumBill,hz,hi,changeTerm,ho,hx,show ‖(G 0).g‖=1 from axis_norm 0,X.u₁,X.v₀] at hh
  rw [he₀] at hl
  rw [he₁] at hr
  rw [he₀,he₁] at hh
  rw [offsetBill]
  linarith only [hh,hl,hr]
end Fit

end PL01.Family.TwoQuery.Pattern
