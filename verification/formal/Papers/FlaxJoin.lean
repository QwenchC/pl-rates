import Papers.FlaxReverse
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace Delta
def shape (e : ℝ) := (atE path e).row
theorem solve {e : ℝ} (he : e∈Ioc (0:ℝ) mark) : (shape e).Working :=
  ⟨(solved he).root,.inl rfl⟩
end Delta

namespace JoinThree
def data : Delta.Data := Delta.atE Delta.path Delta.mark
def image : Alpha.Data :=
  ⟨Delta.mark,transfer (A:=Delta.cfg) Gamma.cfg convert Delta.mark (Delta.path Delta.mark)⟩
lemma endData : data.Solved :=
  Delta.solved (s:=Delta.mark) ⟨ordered.1,le_rfl⟩
lemma transfer_x : image.x=data.x := by
  change Expr.eval exactR (args Delta.mark (Delta.path Delta.mark)) (convert 0)=_
  rw [← numeric_eq];rfl
lemma transfer_B : image.B=data.B := rfl
lemma transfer_C : image.C=data.C := rfl
lemma transfer_S : image.S=data.S := by
  change Expr.eval exactR (args Delta.mark (Delta.path Delta.mark)) (convert 3)=_
  rw [← numeric_eq];rfl
lemma transfer_beta : image.beta=data.β := by
  change Expr.eval exactR (args Delta.mark (Delta.path Delta.mark)) (convert 4)=_
  rw [← numeric_eq];rfl
lemma transfer_s : image.s=0 := by
  change Expr.eval exactR (args Delta.mark (Delta.path Delta.mark)) (convert 5)=_
  rw [← numeric_eq];rfl
lemma echo : Echo data.row image :=
  ⟨endData.root,ordered.1,rfl,transfer_x,transfer_B,transfer_C,transfer_S,transfer_beta,
    Delta.vanishes⟩
lemma image_good : image.Good := echo.established endData.S transfer_s.ge
  (transfer_s.trans_lt (one_div_pos.mpr endData.z))
lemma identity : image.row true=data.row := echo.short rfl rfl
lemma mapped : Gamma.system.real Gamma.cfg.n Delta.mark image.v=0 :=
  image_good.short_system (identity.symm ▸ endData.root) transfer_s
theorem same : image.v=Gamma.path Delta.mark := identify mapped
lemma at_switch : Gamma.Runs.common Gamma.path Delta.mark=image := by
  rw [Gamma.Runs.common,← same];rfl
theorem same_shape : Gamma.shape Delta.mark=Delta.shape Delta.mark := by
  rw [Gamma.shape,at_switch]
  exact identity
lemma vanished : Gamma.readpost Delta.mark=0 := by
  change (Gamma.Runs.common Gamma.path Delta.mark).l-
    (Gamma.Runs.common Gamma.path Delta.mark).beta=0
  rw [at_switch,echo.l,echo.beta]
  exact sub_self _
theorem crosses : Switch Gamma.readpost (1816/16384) (3696/16384) Delta.mark :=
  Gamma.post_oneWay.switch (Gamma.domain ⟨le_rfl,ordered.2.1.le⟩) vanished
end JoinThree

theorem Gamma.solve {e : ℝ} (he : e∈Icc Delta.mark mark) : (shape e).Working :=
  solve_if he (JoinThree.crosses.after (domain he) he.1)

end PL01.Family.TwoQuery.Slate
