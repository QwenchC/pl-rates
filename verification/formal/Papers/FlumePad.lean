import Papers.FlumeAngle
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean Micro
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open Finset
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

namespace Deck
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}

namespace Box
variable (G : Box D)
def room := (G.bound+β*G.bound^2)/a
def limit := W*G.bound
def arena := Icc (-G.limit) G.limit ×ˢ Icc (0:ℝ) G.room

lemma q_le (h : Prob ρ) : |D.qVal ρ|≤G.limit := by
  rw [qVal,abs_mul,abs_neg,abs_of_pos wp,limit]
  apply mul_le_mul_of_nonneg_left _ wp.le
  rcases (D.avg_weight h).1.eq_or_lt with hb|hb
  · rw [←hb,div_zero,abs_zero];exact G.pos.le
  rw [abs_div,abs_of_pos hb,div_le_iff₀' hb]
  exact bound_sum h G.radii

lemma r_le (h : Prob ρ) : D.rVal ρ≤G.room := by
  have hp := G.pos
  have ha := ap
  have hx := bp
  rw [rVal,room]
  refine max_le (by positivity) ?_
  rcases (D.avg_weight h).1.eq_or_lt with hb|hb
  · rw [←hb,div_zero];positivity
  rw [div_le_iff₀' hb,at_zero]
  have hr : |D.Rbar ρ|≤D.b₀ ρ*G.bound := bound_sum h G.radii
  have hu : D.Rbar ρ^2/D.b₀ ρ≤D.b₀ ρ*G.bound^2 := by
    rw [div_le_iff₀ hb]
    have hy := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs,mul_pow] at hy
    linarith only [hy]
  have he : D.Pbar ρ≤D.b₀ ρ*G.bound := (le_abs_self _).trans (bound_sum h G.benefit)
  have ht : D.threshold ρ≤D.b₀ ρ*(G.bound+β*G.bound^2) := by
    rw [threshold,mul_div_assoc]
    linarith only [he,mul_le_mul_of_nonneg_left hu hx.le]
  rw [←mul_div_assoc]
  linarith only [head_cost h,div_le_div_of_nonneg_right ht ha.le]

lemma inside (h : Prob ρ) : (D.qVal ρ,D.rVal ρ)∈G.arena :=
  ⟨abs_le.mp (G.q_le h),le_max_left _ _,G.r_le h⟩
lemma compact : IsCompact G.arena := isCompact_Icc.prod isCompact_Icc

end Box

lemma angular (h : Prob ρ) (ht : D.worked ρ) (he : D.ε<ε*a*X) :
    |D.reading ρ (D.qVal ρ) (D.rVal ρ)|<(D.S.c+ε)*X*baseNorm (D.b₀ ρ) := by
  have hl := (div_lt_iff₀ ap).mpr (show D.ε<ε*X*a by linarith only [he])
  have hp := D.ep
  have hu := div_pos hp ap
  have hw := mul_le_mul_of_nonneg_left (min_norm (D.b₀ ρ)) (hu.trans hl).le
  exact abs_lt.mpr ⟨by linarith only [low h,hl,hu,hw],by linarith only [high h ht,hl,hw]⟩
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
