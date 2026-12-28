import Papers.OasisMatrices
import Papers.OasisContact
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {x : ℝ} {v : ℝ → Point Upper.cfg} {Y : Upper.Data}
namespace Upper.Data.Good
variable (H : Y.Good)
include H

lemma xy : Y.row.xy=Y.row.a*(Y.row.d+Y.row.x) := by
  have he : Ry Y.row.x Y.row.y Y.row.b Y.row.w Y.row.t Y.row.τ Y.row.l Y.row.β=Y.row.P11 := by
    rw [Ry,Chart.P11,Chart.n,H.frame.b2,H.frame.outer_one]
  rw [Chart.xy,he,H.step,Lyx,ite_eq_right H.g_pos.ne',H.a0m2,
    ← H.frame.outer_zero H.leave,H.a0m1,H.eastYY,H.P11,H.P10]
  simp only [row]
  rw [x_eq]
  have h := H.e5
  rw [Data.eq5] at h
  have hp := H.pos
  have hy := H.y
  rw [show Y.e^3*Y.X*(Y.e*Y.H11)/(Y.e*Y.y)^2=Y.e^2*(Y.X*Y.H11/Y.y^2) by field_simp,
    show Y.e^3*Y.X*(Y.e*Y.P11)/(Y.e*Y.y)=Y.e^2*(Y.e*Y.X*Y.P11/Y.y) by field_simp]
  linear_combination (norm:=ring) Y.e^2*h

theorem root : Y.row.Root :=
  ⟨H.frame,H.leave,H.mass,H.contact,H.value,H.yy,H.zz,H.xy⟩
theorem solve : Y.row.Working := ⟨H.root,.inr H.tail_open⟩
end Upper.Data.Good

namespace Upper
def shape (w : ℝ) := (atE path w).row
theorem solve (hx : x∈Ioc (0:ℝ) (1/2)) : (shape x).Working := (good hx).solve
lemma recovery (hx : x∈Ioc (0:ℝ) (1/2)) : (shape x).Q=x^4*(atE path x).score :=
  (good hx).qrat
end Upper

end PL01.Family.TwoQuery.Slate
