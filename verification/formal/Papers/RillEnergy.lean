import Papers.RillBeam
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

lemma midLim : Lim (len D.mid) :=
  (const referenceCost).lim.of_nn (len_nn D.mid)
    (lift_le (u:=fun i => ‖(D.R i).mid‖) (v:=fun _ => referenceCost)
      fun i => (D.ref i).control.normD)

lemma zLim : Lim (len D.z) := by
  rw [D.z_eq]
  apply D.midLim.plus_vec
  apply Lim.from_dot
  rw [smul_left,smul_right]
  exact (const a).lim.mul ((const a).lim.mul (D.last.dot D.last))

lemma backLim (I : Tag) : Lim (len (D.back I)) := by
  rw [D.leg]
  apply Lim.from_dot
  rw [smul_left,smul_right]
  have h := (D.midLim.plus_vec ((D.offset_lim I).erase D.Sn D.Spos).lim).plus_vec (D.pTiny I).lim
  exact (const I.t).lim.mul ((const I.t).lim.mul (h.dot h))

lemma diff_height (I : Tag) : D.height (D.site I)-D.base=
    -(D.A ⬝ D.A)/2-I.t*D.loss I-D.grad I ⬝ D.back I := by
  rw [D.mul_loss,D.fee_eq,D.height_zero,D.at_tag,D.spot_a,
    show D.back I=D.spot (D.site I)-D.A from rfl,sub_dot,sub_dot]
  ring

lemma heightLim (I : Tag) : Lim (D.height (D.site I)-D.base) := by
  rw [D.diff_height]
  have ht := ((D.loss_lim I).down D.Sn D.Spos).lim.erase D.Sn D.Spos
  exact (((D.first.dot D.first).near.neg.div two (by norm_num)).lim.sub
    ((const I.t).lim.mul ht.lim)).sub ((D.gradLim I).dot (D.backLim I))

lemma en_small (r : ℝ) : Near ((D.energy r-1)/D.S^2) 0 := by
  have he : D.energy r-1=D.step^2*(D.height (D.site (bend r))-D.base) := by
    rw [mul_sub,D.initial,energy]
  rw [he,mul_div_right_comm]
  exact (D.heightLim _).small D.tiny_step

lemma en_one (r : ℝ) : Near (D.energy r) 1 := by
  have h := ((D.en_small r).lim.down D.Sn D.Spos).lim.erase D.Sn D.Spos
  simpa only [sub_add_cancel,zero_add] using h.add one

lemma marked (r v : ℝ) : Near ((D.mark r v-M)/D.S^2) (-(W*(D.g*v))) := by
  have h := ((const M).mul (D.en_small r)).sub
    (((const W).mul (D.en_one r)).mul (D.faded.mul (const v)))
  rw [mul_zero,mul_one,zero_sub] at h
  apply h.also
  rw [mark]
  have := D.Spos
  field_simp
  ring
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
