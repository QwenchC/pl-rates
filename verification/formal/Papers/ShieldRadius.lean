import Papers.ShieldArena
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}

omit [CompleteSpace E]
lemma cap_bound (he : 0 < ε) (hR : 0 < R) (hM : 4/ε ≤ R)
    (hu : u ∈ Icc (0:ℝ) 1) (hb : ‖Y-A‖ ≤ R)
    (hv : ‖ε • (X-Y)‖^2 ≤ (1-u)^2*2)
    (hd : R/2 ≤ ‖Y-A‖ → ⟪Y-A,ε • (X-Y)⟫ ≤ -(1-u)/ε) :
    ‖X-A‖ ≤ R := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he,mul_pow] at hv
  rcases le_total ‖Y-A‖ (R/2) with hn|hn
  · have hx : ε*‖X-Y‖ ≤ 2 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow]
      linarith only [hv,pow_le_pow_left₀ (sub_nonneg.mpr hu.2) (sub_le_self 1 hu.1) 2]
    have hk : ‖X-Y‖ ≤ 2/ε := (le_div_iff₀ he).mpr (by linarith only [hx])
    linarith only [hn,hM,hk,show 2*(2/ε)=4/ε by ring,norm_sub_le_norm_sub_add_norm_sub X Y A]
  have hm := hd hn
  rw [real_inner_smul_right,le_div_iff₀ he] at hm
  have hj : (1-u)^2 ≤ 1-u := by nlinarith only [hu.1,hu.2]
  have hx : ‖X-A‖^2=‖Y-A‖^2+2*⟪Y-A,X-Y⟫+‖X-Y‖^2 := by
    rw [←norm_add_sq_real,show Y-A+(X-Y)=X-A by abel]
  apply le_of_sq_le_sq _ hR.le
  rw [hx]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos he)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    (sq_nonneg ε),hm,hv,hj]

lemma motion_rate {e : ℝ} (h : Motion ε d e A v B) (he : e ≤ 1)
    (hu : u ∈ Icc (0:ℝ) 1) (Y : E) :
    ‖ε • (line ε d e Y v B u-Y)‖^2 ≤ (1-u)^2*2 := by
  have hv := h.travel u hu 1 (right_mem_Icc.mpr zero_le_one) Y
  rw [line_end h.time.1,sub_sq_comm] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (by linarith only [he]) (sq_nonneg _))

end Arc.Shield

end Coin.Trails
end PL01.Family
