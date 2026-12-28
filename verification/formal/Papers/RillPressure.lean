import Papers.RillScalar
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

lemma depth_lim (I : Tag) : Near (D.axis I) (D.depth I) := (D.axis_lim I).near
lemma pressure_lim (t : ℝ) : Near (D.E t) (D.pressure t) := (D.eLim t).near
lemma pressure_nn (t : ℝ) : 0≤D.pressure t := (D.pressure_lim _).nn (D.eNonneg t)
lemma supports (t r : ℝ) :
    D.pressure t+(r-t)*D.depth (bend t)≤D.pressure r :=
  ((D.pressure_lim t).add ((const (r-t)).mul (D.u_near t))).le (D.pressure_lim r)
    ((le_add_of_nonneg_right (div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two)).trans
      (D.bend_comparison r t))

lemma tends_nn (t : ℝ) : 0≤ st D.tilt+D.depth (bend t) :=
  (D.Cscale t).nn (div_nonneg (D.cFee_nn _) D.Spos.le)

lemma no_tilt : st D.tilt=0 := by
  apply le_antisymm D.drop_tilt
  by_contra! h
  let r := (D.pressure 0+1)/(-st D.tilt)
  have hp : 0<r := div_pos (by linarith only [D.pressure_nn 0]) (neg_pos.mpr h)
  have he : r*(-st D.tilt)=D.pressure 0+1 := div_mul_cancel₀ _ (neg_pos.mpr h).ne'
  linarith only [he,D.supports (-r) 0,D.pressure_nn (-r),
    mul_le_mul_of_nonneg_left (D.tends_nn (-r)) hp.le]

lemma c_bend (t : ℝ) :
    Near (D.cFee (bend t)/D.S) (D.depth (bend t)) := by
  simpa only [D.no_tilt,zero_add] using D.Cscale t

lemma depth_nn (t : ℝ) : 0≤D.depth (bend t) :=
  (D.c_bend t).nn (div_nonneg (D.cFee_nn _) D.Spos.le)

def lenP (I : Tag) := st (len (D.pert I)/D.S)
lemma length_lim (I : Tag) : Near (len (D.pert I)/D.S) (D.lenP I) := (D.pLim I).near
lemma energy_lim (t : ℝ) : D.lenP (bend t)^2/2≤D.pressure t := by
  apply (((D.length_lim _).pow 2).div two (by norm_num)).le (D.pressure_lim _)
  rw [div_pow,E]
  exact le_add_of_nonneg_left (div_nonneg (D.bFee_nn _) (sq_nonneg _))

def sep (I J : Tag) := st (len (D.pert I-D.pert J)/D.S)
lemma sep_lim (I J : Tag) :
    Near (len (D.pert I-D.pert J)/D.S) (D.sep I J) := by
  apply Lim.near
  have h₀ := D.pLim I
  have h₁ := D.pLim J
  refine ((((h₀.square.add h₁.square).sub (two.lim.mul (h₀.pairdiv h₁)))).of_sq ?_)
  rw [div_pow,norm_sub,sub_div,add_div,mul_div_assoc]

lemma close (t r : ℝ) :
    D.pressure t+(r-t)*D.depth (bend t)+D.sep (bend r) (bend t)^2/2≤D.pressure r := by
  apply (((D.pressure_lim t).add ((const (r-t)).mul (D.u_near t))).add
    (((D.sep_lim (bend r) (bend t)).pow 2).div two (by norm_num))).le (D.pressure_lim r)
  rw [div_pow]
  exact D.bend_comparison r t
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
