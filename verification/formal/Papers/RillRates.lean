import Papers.RillToll
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable {D : Batch} (F : D.Beam r v)

namespace Beam

lemma unbox {U : D.Vector} {s : ℝ*} (hs : Lim (s/D.S)) (hu : Lim (F.charge U s)) :
    Lim (F.rate U) := by
  refine ((hu.add (D.marked r v).lim).sub ((D.taxLimit F.pos).lim.mul hs)).also ?_
  rw [charge]
  ring

lemma rateA (h : D.Safe r) : Lim (F.rate D.A) := F.unbox h.a₁ (F.bounded h).1
lemma rateB (h : D.Safe r) : Lim (F.rate D.B) := F.unbox h.b₁ (F.bounded h).2.1
lemma rateC (h : D.Safe r) : Lim (F.rate D.C) := F.unbox h.c₁ (F.bounded h).2.2.1
lemma motion_lim (h : D.Safe r) : Lim (len F.drift) := (F.bounded h).2.2.2
lemma tally_lim (h : D.Safe r) : Lim F.tally := by
  rw [tally]
  exact ((((const a).lim.mul (F.rateA h)).add (F.rateB h)).add ((const a).lim.mul (F.rateC h)))

lemma near (h : D.Safe r) {U : D.Vector} (hu : Lim (len U)) (he : Lim (F.rate U)) :
    Lim ((D.z ⬝ U-M)/D.S) := by
  refine ((he.down D.Sn D.Spos).lim.sub ((F.motion_lim h).dot hu)).also ?_
  rw [F.drift_eq]
  ring
end Beam

variable (D : Batch)
lemma nearA : Lim ((D.z ⬝ D.A-M)/D.S) := by
  obtain ⟨F⟩ := D.beam 0 zero_lt_one
  exact F.near D.anchor D.first (F.rateA D.anchor)
lemma nearB : Lim ((D.z ⬝ D.B-M)/D.S) := by
  obtain ⟨F⟩ := D.beam 0 zero_lt_one
  exact F.near D.anchor D.middle (F.rateB D.anchor)
lemma nearC : Lim ((D.z ⬝ D.C-M)/D.S) := by
  obtain ⟨F⟩ := D.beam 0 zero_lt_one
  exact F.near D.anchor D.last (F.rateC D.anchor)

def sigma := D.z ⬝ (D.A-D.B)/D.S
lemma sigma_lim : Lim D.sigma := by
  apply (D.nearA.sub D.nearB).also
  rw [sigma,sub_dot]
  ring

lemma limit_z : Lim ((len D.z^2-K)/D.S^2) := by
  obtain ⟨F⟩ := D.beam 0 zero_lt_one
  have hl := (two.lim.mul (F.tally_lim D.anchor)).sub ((const K).lim.mul (D.en_small 0).lim)
  refine hl.between ((const 250000).lim.mul D.rat_lim) ?_ ?_
  · linarith only [F.step,sq_nonneg (len F.drift)]
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by push_cast;linarith only [D.upper]) (sq_nonneg _)
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
