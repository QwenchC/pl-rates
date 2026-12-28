import Papers.RillRead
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

lemma bias_eq {Z : D.Vector} :
    Z ⬝ D.noiseAt I/D.S^2=Z ⬝ D.rError I/D.S^2/(I.t:ℝ*)-
    (I.idx:ℝ*)*(Z ⬝ D.e/D.S^2)-Z ⬝ D.f/D.S^2 := by
  rw [noiseAt,sub_dot,smul_right,sub_dot,smul_right,I.ratio,
    Hyperreal.coe_inv,Hyperreal.coe_mul]
  have := Hyperreal.coe_pos.mpr I.pos
  have := D.Spos
  field_simp

lemma bias_eq_limit :
    Near (D.C ⬝ D.noiseAt I/D.S^2) (st (D.C ⬝ D.rError I/D.S^2)/I.t-
      I.idx*(-(X^2*D.u₂))-(-(X*Y*D.u₃))) := by
  rw [D.bias_eq]
  exact ((((D.last.divdot (D.reLim I) (sq_nonneg _)).near).div (const I.t) I.pos.ne').sub
    ((const I.idx).mul D.u₂_lim)).sub D.u₃_lim

lemma bias_lim : Near (D.C ⬝ D.noiseAt I/D.S^2) (D.bias I) := (D.bias_eq_limit I).lim.near

lemma noise_le : D.law I.idx-D.refund≤a*D.bias I := by
  rw [law,refund,bias,(D.bias_eq_limit I).val]
  linarith only [mul_le_mul_of_nonneg_left (D.reading_value I) ap.le]

lemma noise_vanish :
    Near (D.dev I ⬝ (D.noiseAt I+D.f)/D.S^2) 0 := by
  have h {u : D.Vector} (hu : Lim (len u/D.S^2)) :
      Near (D.dev I ⬝ u/D.S^2) 0 := by
    apply tiny _ (hu.small (D.qTiny I))
    rw [abs_div,abs_of_nonneg (sq_nonneg D.S),←mul_div_assoc]
    exact div_le_div_of_nonneg_right (dot_le _ _) (sq_nonneg _)
  rw [add_dot,add_div,D.bias_eq]
  have he := ((h (D.reLim I)).div (const I.t) I.pos.ne').sub
    ((const I.idx).mul (h D.e_lim))
  exact (((he.sub (h D.f_lim)).add (h D.f_lim))).reval (by ring)

lemma q_e : Near (D.dev I ⬝ D.e/D.S^2) 0 := by
  apply tiny _ (D.e_lim.small (D.qTiny I))
  rw [abs_div,abs_of_nonneg (sq_nonneg D.S),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (dot_le _ _) (sq_nonneg _)

lemma q_a : Near (D.A ⬝ D.dev I/D.S^2) 0 := by
  have he : D.dev I ⬝ D.gen=0 := by rw [dev,dot_sub,D.perpendicular,D.origin,sub_self]
  rw [D.gen_eq,add_dot,dot_sym _ D.A] at he
  rw [eq_neg_of_add_eq_zero_left he,neg_div]
  simpa only [neg_zero] using (D.q_e I).neg
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
