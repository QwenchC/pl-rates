import Papers.RillBatch
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

lemma radial : D.rad^2=(ofSeq D.η)^2+D.noise := by
  apply lift_eq (u:=fun n => (D.R n).r^2) (v:=fun n => D.η n^2+D.ε n)
  intro n
  have := (D.live n).nn
  rw [(D.live n).mag,sq_sqrt (by positivity)]

lemma kstep : D.step^2=(ofSeq D.η)^3 := by
  apply lift_eq (u:=fun n => (D.R n).δ^2) (v:=fun n => D.η n^3)
  intro n
  rw [(D.live n).step,mul_pow,sq_sqrt (D.live n).input.le]
  ring

lemma rad_lim : Lim (D.rad/D.S) := by
  apply Lim.of_sq ((D.refBound.pow 2).add D.level.lim)
  change (D.rad/D.S)^2≤(ofSeq D.η/D.S)^2+D.noise/D.S^2
  rw [div_pow,div_pow,D.radial,add_div]

lemma rnd : Near D.rad 0 := by
  have h := D.rad_lim.small' D.Sn
  rwa [div_mul_cancel₀ _ D.Spos.ne'] at h

lemma tiny_step : Near (D.step^2/D.S^2) 0 := by
  have h := D.refBound.pow 3 |>.small' D.Sn
  rw [D.kstep]
  apply h.also
  change (ofSeq D.η/D.S)^3*D.S=_
  have := D.Spos
  field_simp

lemma rat_lim : Lim (D.rad^2/D.S^2) := by rw [←div_pow];exact D.rad_lim.pow 2
lemma coarsen : D.coarse≤((1+Growth.factor:ℝ):ℝ*)*D.rad :=
  lift_le (u:=fun n => (D.R n).coarse) (v:=fun n => (1+Growth.factor)*(D.R n).r)
    (fun n => (D.ref n).close_scale)
lemma gross : Lim (D.coarse/D.S) := by
  have he : 0<D.coarse := ofSeq_lt_ofSeq.mpr (Eventually.of_forall fun i => (D.ref i).cp)
  refine ((const (1+Growth.factor)).lim.mul D.rad_lim).of_nn (div_pos he D.Spos).le ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right D.coarsen D.Spos.le

lemma first : Lim (len D.A) :=
  (const 8).lim.of_nn (len_nn D.A) (lift_le (u:=fun i => ‖(D.R i).A‖) (v:=fun _ => 8)
    fun i => (D.ref i).first)
lemma last : Lim (len D.C) :=
  (const 14).lim.of_nn (len_nn D.C) (lift_le (u:=fun i => ‖(D.R i).C‖) (v:=fun _ => 14)
    fun i => (D.ref i).gc)
lemma middle : Lim (len D.B) := by
  have hm : Lim (len D.mid) := (const referenceCost).lim.of_nn (len_nn D.mid)
    (lift_le (u:=fun i => ‖(D.R i).mid‖) (v:=fun _ => referenceCost)
      fun i => (D.ref i).control.normD)
  have ha : Lim (len (a • D.A)) := by
    apply Lim.from_dot
    rw [smul_left,smul_right]
    exact (const a).lim.mul ((const a).lim.mul (D.first.dot D.first))
  simpa only [D.mid_eq,add_sub_cancel_left] using hm.minus_vec ha
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
