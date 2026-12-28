import Papers.RillTransfer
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
variable (I : Tag)

def wP := st (F.drift ⬝ D.perp I)
def wQ := st (F.drift ⬝ D.vecQ I)
def wSq := st (len F.drift)^2
def sA := st F.first
def sB := st F.second
def sC := st F.third

lemma snA : 0≤F.sA := (F.bounded (D.safe r)).1.near.nn F.first_nn
lemma snB : 0≤F.sB := (F.bounded (D.safe r)).2.1.near.nn F.second_nn
lemma snC : 0≤F.sC := (F.bounded (D.safe r)).2.2.1.near.nn F.third_nn

lemma sq_w : Near (F.drift ⬝ F.drift) F.wSq := by
  rw [dot_sq];exact (F.motion_lim (D.safe r)).near.pow 2

lemma orth : Near (F.drift ⬝ D.dir) (-st D.sigma/M) := by
  have h := (F.rateA (D.safe r)).sub (F.rateB (D.safe r))
  have he : Near (F.ray ⬝ (D.A-D.B)/D.S) 0 := by
    refine Lim.down (h.also ?_) D.Sn D.Spos
    rw [sub_dot,rate,rate];ring
  have hv := (he.sub D.sigma_lim.near).div (const M) mp.ne'
  rw [zero_sub] at hv
  apply hv.also
  rw [dir,smul_right,F.drift_eq,sigma,Hyperreal.coe_div,Hyperreal.coe_one]
  ring

lemma actualP :
    Near (F.ray ⬝ D.pert I/D.S^2) (D.principal I+a*D.cp₁ I+F.wP I) := by
  have hw := ((F.motion_lim (D.safe r)).dot (D.perp_lim I)).near
  have h := (((D.raw_lim I).add ((const a).mul (D.cp₁_lim I))).add hw).add
    ((const (D.depth I)).mul F.orth)
  apply (h.also (show _=F.ray ⬝ D.pert I/D.S^2 by
    rw [perp,sub_dot,smul_right,vecP,vec_dot,F.drift_eq,D.z_eq,dot_add,smul_left]
    ring)).reval
  rw [wP,principal]
  ring

lemma actualQ :
    Near (F.ray ⬝ D.dev I/D.S^2) (D.bq I+a*D.cq I+F.wQ I) := by
  have hw := ((F.motion_lim (D.safe r)).dot (D.vecQ_lim I)).near
  have h := (((D.bq_lim I).add ((const a).mul (D.cq_lim I))).add hw).plus
    ((const a).lim.small (D.q_a I))
  apply h.also
  rw [vecQ,vec_dot,F.drift_eq,D.z_eq,D.mid_eq,dot_add,dot_add,smul_left,smul_left]
  ring
end Beam
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
