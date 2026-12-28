import Papers.OasisAll
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {x : ℝ} {v : ℝ → Point Upper.cfg} {Y : Upper.Data}

namespace JoinHalf
def data := Upper.atE Upper.path (1/2)
def image : Alpha.Data :=
  ⟨1,transfer (A:=Upper.cfg) Alpha.cfg convert (1/2) (Upper.path (1/2))⟩
lemma endData : data.Good := Upper.good ⟨by norm_num,le_rfl⟩
lemma param : data.e=1/2 := rfl
lemma physical : data.row.a=1 := by
  change (1-data.e)/data.e=_
  rw [param];norm_num
lemma transfer_x : image.x=data.row.x := by
  change data.X*(data.e*(data.e*data.e))=data.e*data.e*(data.e*data.X)
  ring
lemma transfer_B : image.B=data.row.B := by
  change (data.e*data.B)*(data.e*data.B)=(data.e*data.B)^2
  rw [sq]
lemma transfer_C : image.C=data.row.C := by
  change data.Z*(data.e*data.e)*(data.Z*(data.e*data.e))=(data.e^2*data.Z)^2
  ring
lemma transfer_S : image.S=data.row.S := by
  change Expr.eval exactR (args (1/2) (Upper.path (1/2))) (convert 3)=_
  rw [← numeric_eq]
  change 1/2*(data.R2-data.e*data.e*data.r2)=
    data.e*(data.R2-data.e^2*data.r2)/(2*(1-data.e))
  rw [param];ring
lemma transfer_beta : image.beta=data.row.β := rfl
lemma transfer_s : image.s=data.row.s := by
  change data.V*(data.e*data.e)=data.e^2*data.V
  ring
lemma echo : Echo data.row image :=
  ⟨endData.root,one_pos,by rw [physical];exact one_pow _,transfer_x,transfer_B,transfer_C,
    transfer_S,transfer_beta,rfl⟩
lemma image_good : image.Good := echo.established endData.loss_pos
  (endData.head_open.le.trans_eq transfer_s.symm) (transfer_s.trans_lt endData.leave.top)
lemma identity : image.row false=data.row := echo.long transfer_s endData.g_pos.ne'
lemma mapped : Alpha.system.real Alpha.cfg.n 1 image.v=0 :=
  image_good.full_system (identity.symm ▸ endData.root) (endData.head_open.trans_eq transfer_s.symm)
theorem same : image.v=Alpha.path 1 := identify mapped
theorem same_shape : Alpha.shape 1=Upper.shape (1/2) := by
  have h : Alpha.atE Alpha.path 1=image := by rw [Alpha.atE,← same];rfl
  rw [Alpha.shape,h]
  exact identity
end JoinHalf

end PL01.Family.TwoQuery.Slate
