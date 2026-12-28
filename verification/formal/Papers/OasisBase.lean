import Papers.OasisTerms
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {x : ℝ} {v : ℝ → Point Upper.cfg} {Y : Upper.Data}
namespace Upper.Data
variable (Y : Data)

structure Base : Prop where
  X : 0<Y.X
  B : 0<Y.B
  Z : 0<Y.Z
  U : 0<Y.U
  K : 0<Y.K
  V : 0<Y.V
  T : 0<Y.T
  p : 0<Y.p
  side : 0<Y.side
  loss : 0<Y.loss
  before : 0<Y.before
  tail : 0<Y.tail
  d : 0<Y.d
  start : 0<Y.start
  post : 0<Y.post
  e0 : Y.eq0=0
  e1 : Y.eq1=0
  e2 : Y.eq2=0
  e3 : Y.eq3=0
  e4 : Y.eq4=0
  e5 : Y.eq5=0
  hA : |Y.A|<1
  hH : |Y.H|<1
  hG : |Y.G|<1
  hJ : |Y.J|<1
structure Good : Prop extends Y.Base where
  pos : 0<Y.e
end Upper.Data

namespace Upper.Runs
variable (H : Runs v x)
include H
lemma base : (atE v x).Base := by
  refine ⟨H.X_pos,H.B_pos,H.Z_pos,H.U_pos,H.K_pos,H.V_pos,H.T_pos,H.p_pos,H.side_pos,
    H.loss_pos,H.before_pos,H.tail_pos,H.d_pos,H.start_pos,H.post_pos,
    (Data.expose_eq0 _).symm.trans H.eq0,(Data.expose_eq1 _).symm.trans H.eq1,
    (Data.expose_eq2 _).symm.trans H.eq2,(Data.expose_eq3 _).symm.trans H.eq3,
    (Data.expose_eq4 _).symm.trans H.eq4,(Data.expose_eq5 _).symm.trans H.eq5,?_,?_,?_,?_⟩
  · apply small_of_square;exact (Follows.phi_eq H ⟨1,by decide⟩ [false,false,true,false,true,true,true])
  · apply small_of_square;exact (Follows.phi_eq H ⟨1,by decide⟩ [false,true,true,true,true])
  · apply small_of_square;exact (Follows.phi_eq H ⟨1,by decide⟩ [true,true,false,true,true,true])
  apply small_of_square;exact (Follows.phi_eq H ⟨1,by decide⟩ [true,true,true,true,true,true])
end Upper.Runs
lemma Upper.good (hx : x∈Ioc (0:ℝ) (1/2)) : (atE path x).Good :=
  ⟨(regular (s:=x) ⟨by linarith [hx.1],by linarith [hx.2]⟩).base,hx.1⟩

end PL01.Family.TwoQuery.Slate
