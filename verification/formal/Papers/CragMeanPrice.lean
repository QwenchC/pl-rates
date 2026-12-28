import Papers.CragMoments
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

open Finset
namespace Deck
variable {D : Deck} {ρ : D.Id → ℝ}

namespace Ordinary
variable (h : Ordinary ρ x) (hb : 0<D.b₀ ρ)
include h hb

omit h in
lemma enlarged {i : D.Id} (hi : D.J i≤D.meanIdx ρ) (hh : i≠D.head) :
    D.b₀ ρ≤D.weight i := by
  rw [meanIdx] at hi
  have he := (le_div_iff₀ hb).mp (le_sub_iff_add_le.mp hi)
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg zero_lt_one (D.Jnn i))
  rw [D.weight_id i hh]
  linarith only [he]

lemma priced {i : D.Id} (hi : D.J i≤D.meanIdx ρ) (hh : i≠D.head) :
    avg ρ D.slow+D.b₀ ρ*avg ρ D.pay+D.Rbar ρ^2 ≤
    D.b₀ ρ*D.fee i+D.b₀ ρ^2*D.P i+D.b₀ ρ*D.Rbar ρ*D.R₀ i := by
  have h₁ := h.minimum D.head
  rw [D.head_score] at h₁
  have h₂ := mul_le_mul_of_nonpos_right (enlarged hb hi hh) h₁
  have hw := h₂.trans (mul_le_mul_of_nonneg_left (h.minimum i) hb.le)
  rw [D.score_center,score,slow,pay,alt] at hw
  apply le_of_mul_le_mul_left _ (hb.trans_le (enlarged hb hi hh))
  linarith only [hw]

lemma optimal : D.menu.Optimal D.rows (D.meanIdx ρ) (D.center ρ) := by
  refine ⟨center_mem h.prob hb,mean_bound h.prob hb,?_⟩
  intro q hq hi
  obtain ⟨i,rfl,hh⟩ := D.all_hit hq
  have he := h.priced hb hi hh
  rw [objective,objective,meanIdx,D.height_center,D.price_center,D.rad_center]
  change (1+(1/D.b₀ ρ-1))*(avg ρ D.slow/D.b₀ ρ)+_+_≤
    (1+(1/D.b₀ ρ-1))*D.fee i+D.P i+D.R₀ i ^2/2
  rw [add_sub_cancel]
  field_simp
  linarith only [he,sq_nonneg (D.Rbar ρ-D.b₀ ρ*D.R₀ i)]
end Ordinary
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
