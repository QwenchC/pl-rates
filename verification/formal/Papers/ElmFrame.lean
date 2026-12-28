import Papers.ElmTable
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Chart.Frame
variable {Y : Chart} (H : Y.Frame)
include H

lemma steep : 0<Y.k := pos_of_mul_pos_right
  (by linarith [H.cent,H.xB,H.B1] : 0<Y.y*Y.k) H.side.le
lemma begin : 0<Y.V := reach_pos H.pW _
lemma radius : 1/Y.V^2=1+Y.k^2+1/Y.z^2 := by
  rw [Chart.V,reach_sq H.pW,one_div_one_div,div_pow,one_pow,H.left]
lemma hub : Hub Y.x Y.y Y.z Y.k Y.V :=
  ⟨H.side,H.height,H.steep.le,H.cent,H.begin,H.radius⟩
lemma Rsq : Y.R^2=Y.R2 := by
  rw [Chart.R,reach_sq one_pos,H.large,one_pow,div_one]
lemma rsq : Y.r^2=Y.r2 := by
  rw [Chart.r,reach_sq H.base,H.b2,H.small]
lemma sc : scale Y.a Y.R Y.r=Y.S := by
  rw [scale,H.Rsq,H.rsq,H.total]
  have ha := H.pos
  field_simp
  ring
lemma east : East Y.x Y.y Y.z Y.k Y.V Y.b Y.o Y.w Y.τ Y.t Y.l Y.β Y.r := by
  refine ⟨H.hub,H.base,H.b2.trans H.ellipse,H.orient,by rw [H.b2,H.angle],
    H.pw,by rw [H.b2,H.z2,H.right],H.tap.le,H.before.le,H.last,by rw [H.z2,H.single],
    H.beta.le,H.order,rfl⟩
lemma west (L : Y.Leave) : West Y.x Y.y Y.z Y.k Y.V Y.W Y.s Y.L Y.α Y.R :=
  ⟨H.hub,H.pW,H.left,L.head,L.top.le,H.alpha.trans_le L.long,L.length,H.alpha.le,L.long,rfl⟩
lemma unit : Y.b<1 := by nlinarith [H.base,H.b2,H.B1]
lemma Bpos : 0<Y.B := H.x0.trans H.xB
lemma Cpos : 0<Y.C := H.z2 ▸ sq_pos_of_pos H.height
lemma front : 0<Y.o := by rw [H.orient];exact div_pos H.side H.base
lemma weight (M : Y.Mass) : 0<Y.γ := by rw [M.second]; exact div_pos (mul_pos H.x0 H.front) H.tap
lemma weight₀ (M : Y.Mass) : 0≤Y.g := by
  rcases M.first with h|h
  · exact h.1.ge
  exact (div_pos H.side H.steep).le.trans_eq h.symm
lemma inv_pos (M : Y.Mass) (L : Y.Leave) : 0<Y.inv := by
  rw [M.norm]
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (div_nonneg (mul_nonneg (H.weight₀ M) L.head) H.height.le)
    (div_pos (H.weight M) H.Cpos)) M.atom
end Chart.Frame

end PL01.Family.TwoQuery.Slate
