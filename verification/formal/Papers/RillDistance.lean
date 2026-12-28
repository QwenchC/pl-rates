import Papers.RillSlopes
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

lemma normA : Near (len D.A) X :=
  Near.of_sq (by rw [←dot_sq];exact D.aa) (len_nn _) xp.le
lemma normB : Near (len D.B) Y :=
  Near.of_sq (by rw [←dot_sq];exact D.bb) (len_nn _) yp.le
lemma normC : Near (len D.C) X :=
  Near.of_sq (by rw [←dot_sq];exact D.cc) (len_nn _) xp.le

lemma span (I J : Tag) : |D.depth I-D.depth J|≤a*X*D.sep I J := by
  apply ((D.depth_lim I).sub (D.depth_lim J)).abs.le
    (((const a).mul D.normA).mul (D.sep_lim I J))
  rw [axis,axis,←sub_div,←mul_sub,←sub_dot,abs_div,abs_mul,
    abs_of_pos (Hyperreal.coe_pos.mpr ap),abs_of_pos D.Spos,←mul_div_assoc,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (dot_le _ _)
    (Hyperreal.coe_nonneg.mpr ap.le)) D.Spos.le

lemma sep_sq (I J : Tag) : D.sep I J^2=D.sep J I ^2 := by
  apply (((D.sep_lim I J).pow 2).uniq)
  rw [div_pow,norm_sub,dot_sym (D.pert I),add_comm,←norm_sub,←div_pow]
  exact (D.sep_lim J I).pow _

lemma width (r t : ℝ) :
    D.sep (bend r) (bend t)^2≤(r-t)*(D.depth (bend r)-D.depth (bend t)) := by
  have h := D.close r t
  rw [D.sep_sq] at h
  linarith only [h,D.close t r]

lemma depth_cont : Continuous (fun t => D.depth (bend t)) := by
  let C := (a*X)^2
  apply LipschitzWith.continuous (K:=⟨C,sq_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro r t
  rw [Real.dist_eq,Real.dist_eq]
  change |D.depth (bend r)-D.depth (bend t)|≤C*|r-t|
  have h := pow_le_pow_left₀ (abs_nonneg _) (D.span (bend r) (bend t)) 2
  rw [mul_pow] at h
  have hs := (D.width r t).trans (le_abs_self _)
  rw [abs_mul] at hs
  have hv := h.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  rcases (abs_nonneg (D.depth (bend r)-D.depth (bend t))).eq_or_lt with ht|ht
  · rw [←ht];unfold C;positivity
  apply le_of_mul_le_mul_right _ ht
  rw [←sq,mul_assoc]
  exact hv

def delay (r : ℝ) := r-st D.sigma/M

lemma a_bend (r : ℝ) : Near (D.aFee (bend r)/D.S) (W*D.depth (bend r)-M*D.delay r) := by
  apply (D.a_scale _).reval
  rw [Tag.time_b,Tag.bend_t,one_mul,delay,mul_sub,mul_div_cancel₀ _ mp.ne']
  ring

lemma b_bend (r : ℝ) : Near (D.bFee (bend r)/D.S) 0 := (D.b_lim _).down D.Sn D.Spos
lemma safe (r : ℝ) : D.Safe r := ⟨(D.a_bend r).lim,(D.b_bend r).lim,(D.c_bend r).lim⟩
lemma front (r : ℝ) : M*D.delay r≤W*D.depth (bend r) :=
  sub_nonneg.mp ((D.a_bend r).nn (div_nonneg (D.aFee_nn _) D.Spos.le))
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
