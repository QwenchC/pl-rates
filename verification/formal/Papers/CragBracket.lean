import Papers.CragBefore
import Papers.CragRange
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

open Finset
namespace Deck
variable {D : Deck} {ρ : D.Id → ℝ}

namespace AtBend
variable (h : AtBend ρ x)
include h

lemma paired (Y : D.Z) :
    D.meanK ρ+(D.S.strength-1)*D.variance ρ/2 ≤
      D.S.k Y.val+Y.val.slope*(D.clock ρ-Y.val.time) :=
  (le_add_of_nonneg_right (div_nonneg (mul_nonneg D.S.pos.le (sq_nonneg _)) zero_le_two)).trans
    (h.upper Y)
lemma tag_low (Y : D.Z) :
    D.S.k Y.val≤D.meanK ρ+x*(Y.val.time-D.clock ρ) :=
  (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) zero_le_two)).trans (h.lower Y)

lemma bracket :
    D.S.goal≤D.clock ρ+M*x ∧ (D.S.strength-1)*D.variance ρ/2≤D.S.tol := by
  have he := D.clock_mem h.prob
  have hs := mul_nonneg (sub_nonneg.mpr D.S.stiff.le) h.var_nn
  rcases he.2.eq_or_lt with ht|ht
  · have h₁ := h.paired ⟨_,D.chain.right⟩
    have h₂ := h.tag_low ⟨_,D.chain.right⟩
    dsimp only at h₁ h₂
    rw [ht,sub_self,mul_zero,add_zero] at h₁ h₂
    exact ⟨(D.chain.large.trans ht.ge).trans (le_add_of_nonneg_right (mul_nonneg mp.le h.nonneg)),
      by linarith only [h₁,h₂,D.S.tp]⟩
  obtain ⟨X,hX,Y,hY,hx,hy,hs₀,hk⟩ := D.chain.cover (D.clock ρ) ⟨he.1,ht⟩
  have h₁ := h.paired ⟨_,hY⟩
  have h₂ := h.tag_low ⟨_,hY⟩
  have h₃ := h.tag_low ⟨_,hX⟩
  dsimp only at h₁ h₂ h₃
  have h₄ : Y.slope≤x := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hy)
    linarith only [h₁,h₂,hs]
  have hl := hs₀.trans h₄
  rw [κ,one_div,inv_mul_eq_div,div_le_iff₀' mp] at hl
  exact ⟨by linarith only [hl],by linarith only [h₁,h₃,hk,
    mul_nonpos_of_nonneg_of_nonpos h.nonneg (sub_nonpos.mpr hx),
    mul_nonpos_of_nonneg_of_nonpos (D.chain.pos _ hY).le (sub_nonpos.mpr hy.le)]⟩

lemma variance_control : β*D.variance ρ≤D.ε := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr D.S.stiff)
  linarith only [mul_le_mul_of_nonneg_left h.bracket.2 bp.le,D.fit]

theorem success : D.worked ρ := by
  have hl := h.prob.ge (f:=fun i => D.P i+β*D.R₀ i ^2)
    (fun i hi => D.tip_good (h.full i hi))
  rw [avg_add,avg_scale,h.tag_price] at hl
  have he := h.variance_control
  rw [variance] at he
  rw [worked,threshold,h.value,one_target,div_one]
  linarith only [hl,he]
end AtBend
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
