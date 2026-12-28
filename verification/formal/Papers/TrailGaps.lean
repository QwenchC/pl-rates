import Papers.TrailConstants
import Papers.TrailLow6000
import Papers.TrailLow9999
import Papers.SeedTop6000
import Papers.SeedTop9999
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Seeds Coin.Finite
variable {p η : ℝ}
def actual (η : ℝ) := (Seeds.tri a₀ K₃ η).plan

namespace Band
variable (h : Band p η)
include h
lemma lower : benchmark a₀ η (shortKit a₀ K₂ η).coeff ≤ finiteValue p 2 2 :=
  two_lower a_pos.le a_sq k₂pos.le k₂cube h.pos h.small h.rep
lemma upper : finiteValue p 2 2 ≤ benchmark a₀ η (bi a₀ K₂ η).top := by
  exact (bi_accepted a_pos.le a_sq k₂pos.le k₂cube h.pos h.small).two_upper h.rep
    (by simp [Plan.β,Recipe.plan,bi])

lemma usable : Accepted (Seeds.tri a₀ K₃ η) (three (actual η)) :=
  tri_accepted a_pos.le a_sq k₃pos.le k₃cube h.pos h.small

lemma three_risk : finiteValue p 3 2 ≤ (actual η).value :=
  risk_bound fun _ => h.usable.three_risk h.rep

lemma computed : (actual η).value=benchmark a₀ η (Seeds.tri a₀ K₃ η).top :=
  h.usable.safe.value h.usable.good

lemma spread {c : ℝ} (hc : 0 ≤ c)
    (hg : c+(Seeds.tri a₀ K₃ η).top ≤ (shortKit a₀ K₂ η).coeff) :
    (actual η).value+c*p^(5/3:ℝ) ≤ dimensional p 2 2 9 ∧
    finiteValue p 3 2+c*p^(5/3:ℝ) ≤ finiteValue p 2 2 := by
  have hd : (actual η).value+c*p^(5/3:ℝ) ≤ benchmark a₀ η (shortKit a₀ K₂ η).coeff := by
    rw [h.computed,benchmark,benchmark]
    linarith only [mul_le_mul_of_nonneg_left h.cost hc,mul_le_mul_of_nonneg_left hg (pow_nonneg h.pos.le 5)]
  exact ⟨hd.trans (two_dim a_pos.le a_sq k₂pos.le k₂cube h.pos h.small h.rep le_rfl),
    (add_le_add h.three_risk le_rfl).trans (hd.trans h.lower)⟩
end Band

theorem separation (hp : 0<p) (ht : p ≤ 1/216000000001) :
    (actual (eta p)).value+0.17*p^(5/3:ℝ) ≤ dimensional p 2 2 9 ∧
    finiteValue p 3 2+0.17*p^(5/3:ℝ) ≤ finiteValue p 2 2 := by
  have h := band hp ht
  apply h.spread (by norm_num)
  linarith only [bi_low_6000 a_pos.le a_sq k₂pos.le k₂cube h.pos h.small,
    tri_top_6000 a_pos.le a_sq k₃pos.le k₃cube h.pos h.small]

theorem separation_fine (hp : 0<p) (ht : p ≤ 1/1000000000000) :
    (actual (eta p)).value+0.87*p^(5/3:ℝ) ≤ dimensional p 2 2 9 ∧
    finiteValue p 3 2+0.87*p^(5/3:ℝ) ≤ finiteValue p 2 2 := by
  have h := band hp (by linarith only [ht])
  have hs := band_fine hp ht
  apply h.spread (by norm_num)
  linarith only [bi_low_9999 a_pos.le a_sq k₂pos.le k₂cube h.pos hs,
    tri_top_9999 a_pos.le a_sq k₃pos.le k₃cube h.pos hs]

end PL01.Family.Coin.Trails
