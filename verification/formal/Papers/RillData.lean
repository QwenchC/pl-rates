import Papers.RillObserve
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

def amt (I : Tag) := Growth.constant (max I.size referenceCost)

lemma pLim : Lim (len (D.pert I)/D.S) := by
  have h : len (D.pert I)≤(amt I:ℝ*)*D.rad :=
    lift_le (u:=fun i => ‖D.pert I i‖) (v:=fun i => amt I*(D.R i).r)
      fun i => (D.estimates I i).rP
  apply ((const (amt I)).lim.mul D.rad_lim).of_nn (div_nonneg (len_nn _) D.Spos.le)
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right h D.Spos.le

lemma qLim : Lim (len (D.dev I)/D.S) := by
  have h : len (D.dev I)≤(amt I:ℝ*)*D.rad :=
    lift_le (u:=fun i => ‖D.dev I i‖) (v:=fun i => amt I*(D.R i).r)
      fun i => (D.estimates I i).rQ
  apply ((const (amt I)).lim.mul D.rad_lim).of_nn (div_nonneg (len_nn _) D.Spos.le)
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right h D.Spos.le

lemma mpLim : Lim (D.mid ⬝ D.pert I/D.S^2) := by
  have h : |D.mid ⬝ D.pert I|≤(amt I:ℝ*)*D.rad^2 :=
    lift_le (u:=fun i => |⟪D.mid i,D.pert I i⟫|) (v:=fun i => amt I*(D.R i).r^2)
      fun i => (D.estimates I i).dp
  apply ((const (amt I)).lim.mul D.rat_lim).of_abs
  rw [abs_div,abs_of_nonneg (sq_nonneg D.S),←mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma cpLim : Lim (D.C ⬝ D.pert I/D.S^2) := by
  have h : |D.C ⬝ D.pert I|≤(amt I:ℝ*)*D.rad^2 :=
    lift_le (u:=fun i => |⟪D.C i,D.pert I i⟫|) (v:=fun i => amt I*(D.R i).r^2)
      fun i => (D.estimates I i).cp
  apply ((const (amt I)).lim.mul D.rat_lim).of_abs
  rw [abs_div,abs_of_nonneg (sq_nonneg D.S),←mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma aqLim : Lim (D.A ⬝ D.dev I/D.S^2) := by
  have h : |D.A ⬝ D.dev I|≤(amt I:ℝ*)*D.rad^2 :=
    lift_le (u:=fun i => |⟪D.A i,D.dev I i⟫|) (v:=fun i => amt I*(D.R i).r^2)
      fun i => (D.estimates I i).aq
  apply ((const (amt I)).lim.mul D.rat_lim).of_abs
  rw [abs_div,abs_of_nonneg (sq_nonneg D.S),←mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma bqLim : Lim (D.B ⬝ D.dev I/D.S^2) := by
  have h : |D.B ⬝ D.dev I|≤(amt I:ℝ*)*D.rad^2 :=
    lift_le (u:=fun i => |⟪D.B i,D.dev I i⟫|) (v:=fun i => amt I*(D.R i).r^2)
      fun i => (D.estimates I i).bq
  apply ((const (amt I)).lim.mul D.rat_lim).of_abs
  rw [abs_div,abs_of_nonneg (sq_nonneg D.S),←mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma cqLim : Lim (D.C ⬝ D.dev I/D.S^2) := by
  have h : |D.C ⬝ D.dev I|≤(amt I:ℝ*)*D.rad^2 :=
    lift_le (u:=fun i => |⟪D.C i,D.dev I i⟫|) (v:=fun i => amt I*(D.R i).r^2)
      fun i => (D.estimates I i).cq
  apply ((const (amt I)).lim.mul D.rat_lim).of_abs
  rw [abs_div,abs_of_nonneg (sq_nonneg D.S),←mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

lemma pTiny : Near (len (D.pert I)) 0 := (D.pLim I).erase D.Sn D.Spos
lemma qTiny : Near (len (D.dev I)) 0 := (D.qLim I).erase D.Sn D.Spos
lemma eTiny : Near (len D.e) 0 := (D.e_lim.down D.Sn D.Spos).lim.erase D.Sn D.Spos
lemma fTiny : Near (len D.f) 0 := (D.f_lim.down D.Sn D.Spos).lim.erase D.Sn D.Spos

lemma genLim : Lim (len D.gen) := by rw [D.gen_eq];exact D.first.plus_vec D.eTiny.lim
lemma gradLim : Lim (len (D.grad I)) := by
  rw [D.moves]
  have h (t : ℝ) {u : D.Vector} (hu : Lim (len u)) : Lim (len (t • u)) := by
    apply Lim.from_dot
    rw [smul_left,smul_right]
    exact (const t).lim.mul ((const t).lim.mul (hu.dot hu))
  exact (h _ D.first).plus_vec (h _ (D.middle.plus_vec (D.pTiny I).lim))

lemma reLim : Lim (len (D.rError I)/D.S^2) := by
  apply (D.noise_scale.lim.mul (D.gradLim I)).of_nn (div_nonneg (len_nn _) (sq_nonneg _))
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (lift_le (u:=fun i => ‖D.rError I i‖) (v:=fun i => D.ε i*‖D.grad I i‖) (D.error I)) (sq_nonneg _)
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
