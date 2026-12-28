import Papers.RillReply
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)
variable (I : Tag)

lemma upgraded (X : D.Vector) :
    D.gapAt X (D.normal I)=D.gapAt X D.C+D.dev I ⬝ (D.spot X-D.C)-len (D.dev I)^2/2 := by
  have e : D.normal I=D.C+D.dev I := by rw [dev,add_sub_cancel]
  rw [e]
  exact lift_eq (u:=fun i => Growth.gap (D.R i).F (D.R i).h (D.C i+D.dev I i) (X i))
    (v:=fun i => Growth.gap (D.R i).F (D.R i).h (D.C i) (X i)+
      ⟪D.dev I i,tip (D.R i).F (X i)-D.C i⟫-‖D.dev I i‖^2/2)
    (fun _ => change_gap _ _ _ _ _)

lemma transfer (r : ℝ) :
    Near ((D.gapAt (D.site (bend r)) (D.normal I)-D.cFee (bend r))/D.S) 0 := by
  have he : D.spot (D.site (bend r))-D.C =
      D.mid+D.offset (bend r)+D.pert (bend r)+D.A-D.C := by
    have e := D.leg (bend r)
    rw [Tag.bend_t,one_smul,←D.diff] at e
    rw [←e,sub_add_cancel]
  have hm : Lim (D.mid ⬝ D.dev I/D.S^2) := by
    rw [D.mid_eq,dot_add,smul_left,add_div,mul_div_assoc]
    exact ((const a).lim.mul (D.aqLim I)).add (D.bqLim I)
  have hw := (D.qLim I).pairdiv (D.pLim (bend r))
  have hv := (D.qLim I).pairdiv (D.offset_lim (bend r))
  have hh := (((((hm.add hv).add hw).add (D.aqLim I)).sub (D.cqLim I))).sub
    (((D.qLim I).square.near.div two (by norm_num)).lim)
  apply Lim.down _ D.Sn D.Spos
  apply hh.also
  rw [D.upgraded,cFee,he]
  simp only [add_dot,sub_dot,dot_sym D.mid (D.dev I),dot_sym D.A (D.dev I),dot_sym D.C (D.dev I)]
  ring

lemma transfer_input (r : ℝ) :
    Near ((D.feeAt (D.site (bend r)) (D.site I)-
       ((1-(I.t:ℝ*))*D.aFee (bend r)+I.t*D.bFee (bend r)))/D.S) 0 := by
  have h := (D.loss_lim I).sub D.l_lim |>.add (D.P_cost I (bend r)).lim
  apply Lim.down _ D.Sn D.Spos
  apply ((const I.t).lim.mul h).also
  rw [D.compare,aFee,bFee,D.diff]
  ring
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
