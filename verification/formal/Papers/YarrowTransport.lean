import Papers.YarrowAlgebra
import Papers.SpruceGlobal
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

local instance : NeZero Gamma.cfg.n := ⟨by decide +kernel⟩
def transport (Y : Delta.Data) : Alpha.Data := ⟨Y.e,![Y.x,Y.B,Y.C,Y.S,Y.β,0]⟩
def low (e : ℝ) := Delta.atE Delta.path e
def params (e : ℝ) := transport (low e)
def key (e : ℝ) := project (low e).row

variable {Y : Delta.Data}
lemma cast_t (Y : Delta.Data) : (transport Y).s=0 := rfl
lemma cast_w (Y : Delta.Data) : (transport Y).w=Y.w := by
  change 1/√(1/Y.B+1/Y.C)=√(1/(1/Y.B+1/Y.C))
  rw [Real.sqrt_div one_pos.le,Real.sqrt_one]
lemma cast_r (h : Y.Base) : (transport Y).r2=Y.r2 := by
  change 1/(1/Y.B+Y.β*Y.β)=Y.r2
  have ht := Real.sqrt_pos.mpr (add_pos (one_div_pos.mpr h.C) (mul_pos h.t h.t))
  rw [← sq,Delta.Data.β,Real.sq_sqrt (Real.sqrt_pos.mp ht).le,Y.r_eq];ring
lemma cast_R (h : Y.Base) : (transport Y).R2=Y.R2 := by
  rw [Alpha.Data.R2,cast_r h]
  rfl
lemma cast_key (h : Y.Base) :
    project ((transport Y).row true)=project Y.row := by
  unfold project
  simp only [Alpha.Data.row,cast_R h,cast_r h,cast_w,Delta.Data.row]
  rfl

lemma same_at : params Delta.mark=JoinThree.image := by
  have hh : (params Delta.mark).v=JoinThree.image.v := by
    funext i
    change Fin 6 at i
    fin_cases i
    · exact JoinThree.transfer_x.symm
    · exact JoinThree.transfer_B.symm
    · exact JoinThree.transfer_C.symm
    · exact JoinThree.transfer_S.symm
    · exact JoinThree.transfer_beta.symm
    exact JoinThree.transfer_s.symm
  change Alpha.Data.mk Delta.mark (params Delta.mark).v=_
  rw [hh];rfl

lemma same_point : (params Delta.mark).v=Gamma.path Delta.mark := by rw [same_at,JoinThree.same]
lemma same_t : (params Delta.mark).t=(low Delta.mark).t := by
  rw [same_at,JoinThree.echo.t];rfl

lemma at_joint :
    Joint (key Delta.mark).b (key Delta.mark).w (key Delta.mark).z
      (key Delta.mark).β (low Delta.mark).t := by
  have H := JoinThree.endData
  refine ⟨H.b,H.w,H.z,H.t,?_,Root.length H.root⟩
  change 1/JoinThree.data.w^2=1/JoinThree.data.b^2+1/JoinThree.data.z^2
  rw [H.b2,H.z2,H.winv]

end PL01.Family.TwoQuery.Slate.Boundary
