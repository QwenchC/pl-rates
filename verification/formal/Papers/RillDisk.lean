import Papers.RillCross
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

def u₁ := -st (D.B ⬝ D.e/D.S^2)/(X*Y)
def u₂ := -st (D.C ⬝ D.e/D.S^2)/X^2
def u₃ := -st (D.C ⬝ D.f/D.S^2)/(X*Y)

lemma u₁_lim : Near (D.B ⬝ D.e/D.S^2) (-(X*Y*D.u₁)) := by
  apply (D.middle.divdot D.e_lim (sq_nonneg _)).near.reval
  rw [u₁,mul_div_cancel₀ _ (mul_pos xp yp).ne',neg_neg]
lemma u₂_lim : Near (D.C ⬝ D.e/D.S^2) (-(X^2*D.u₂)) := by
  apply (D.last.divdot D.e_lim (sq_nonneg _)).near.reval
  rw [u₂,mul_div_cancel₀ _ (sq_pos_of_pos xp).ne',neg_neg]
lemma u₃_lim : Near (D.C ⬝ D.f/D.S^2) (-(X*Y*D.u₃)) := by
  apply (D.last.divdot D.f_lim (sq_nonneg _)).near.reval
  rw [u₃,mul_div_cancel₀ _ (mul_pos xp yp).ne',neg_neg]

lemma third_le : D.u₃≤D.c := by
  have h := D.u₃_lim.neg.le (D.normC.mul (D.noise_scale.mul D.normB)) (by
    rw [←neg_div,div_mul_eq_mul_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right ((neg_le_abs _).trans ((dot_le _ _).trans
      (mul_le_mul_of_nonneg_left D.smallB (len_nn _)))) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (mul_pos xp yp)
  linarith only [h]

lemma disk_test (s t : ℝ) :
    0≤(D.c*X)^2+s^2*Y^2+t^2*X^2+2*(s*(-(X*Y*D.u₁))+t*(-(X^2*D.u₂))) := by
  have hu := ((D.noise_scale.mul D.normA).pow 2).add
    (((const s).pow 2).mul D.bb) |>.add (((const t).pow 2).mul D.cc)
  have hv := two.mul ((((const s).mul D.u₁_lim).add ((const t).mul D.u₂_lim)).plus
    (((const s).lim.mul (const t).lim).small D.cb_zero))
  apply (hu.add hv).nn
  have h : 0≤(D.noise/D.S^2*len D.A)^2-((D.S^2)⁻¹)^2*len D.e^2 := by
    rw [div_mul_eq_mul_div,div_pow]
    apply sub_nonneg.mpr
    rw [inv_pow,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (len_nn _) D.smallA _) (sq_nonneg _)
  let Z := (D.S^2)⁻¹ ◂ D.e+s • D.B+t • D.C
  have he := dot_nn Z
  unfold Z at he
  simp only [dot_add,add_dot,smul_left,smul_right,dot_vec,vec_dot,dot_sym D.e D.B,
    dot_sym D.e D.C,dot_sym D.B D.C] at he
  simp only [dot_sq] at he ⊢
  linear_combination h+he

lemma disk : D.u₁^2+D.u₂^2≤D.c^2 := by
  have h := D.disk_test (X*D.u₁/Y) D.u₂
  have hh : 0≤X^2*(D.c^2-(D.u₁^2+D.u₂^2)) := by
    exact h.trans_eq (by have := yp; field_simp;ring)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (sq_pos_of_pos xp))
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
