import Papers.DuneChange
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
variable {q : ℝ}
open Micro

variable (H₀ : Trails.Band p η) (he : 0≤ε)
include H₀ he
lemma scaled_payout :
    pass p ε≤η^3*test η ε ∧ η^3*test η ε≤(1+η^3)^2*pass p ε := by
  have hp := H₀.hp
  have ht := H₀.pos
  obtain ⟨h₁,h₂⟩ := param_power H₀
  have hr : 0≤H (ε/η^2) := Hnn (by positivity)
  have hs : H (ε/η^2)≤H (ε/p^(2/3:ℝ)) :=
    strict.monotoneOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
      (div_le_div_of_nonneg_left he (by positivity) h₁)
  rw [pass,split_power hp,mul_assoc,Micro.test]
  constructor
  · exact mul_le_mul (param_up H₀) (perspective (by positivity) h₁ he)
      (mul_nonneg (by positivity) (hr.trans hs)) (by positivity)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul h₂ hs hr (by positivity))
    (pow_nonneg ht.le 3)
  exact h.trans_eq (by linear_combination ((1+η^3)*p^(2/3:ℝ)*H (ε/p^(2/3:ℝ)))*step_param H₀)

lemma charge_up : η^3*(η^2+ε)≤4*unit p ε := by
  have hp := H₀.hp
  have ht := H₀.pos
  have hh : 1+η^3≤2 := by linarith only [pow_le_one₀ ht.le (by linarith only [H₀.small]) (n:=3)]
  have h₁ := (param_power H₀).2.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  have h₂ := (step_param H₀).trans_le (mul_le_mul_of_nonneg_left hh hp.le)
  rw [unit,split_power hp]
  exact (mul_le_mul h₂ (show η^2+ε≤2*(p^(2/3:ℝ)+ε) by linarith only [h₁,he])
    (by positivity) (by positivity)).trans_eq (by ring)

lemma transfer_upper (hq : 0≤q) (hh : K-game η ε≤ test η ε+q*(η^2+ε)) :
    V p ε-benchmark p ε ≤ (((1+η^3)^2-1)*(B+C)+4*q)*unit p ε := by
  have hn := H₀.pos
  have hu : 0≤(1+η^3)^2-1 := by nlinarith only [pow_nonneg hn.le 3,sq_nonneg (η^3)]
  have hr := mul_le_mul_of_nonneg_left (price_cap H₀.hp he) hu
  have hb := mul_le_mul_of_nonneg_left hh (pow_nonneg hn.le 3)
  rw [game_eq H₀,benchmark,←show pass p ε=p^(5/3:ℝ)*H (ε/p^(2/3:ℝ)) from rfl]
  linarith only [hb,hr,mul_le_mul_of_nonneg_left (charge_up H₀ he) hq,
    (scaled_payout H₀ he).2,mul_le_mul_of_nonneg_left (param_up H₀) Growth.Kp.le]

lemma transfer_lower (hq : 0≤q) (hh : test η ε-q*(η^2+ε)≤K-game η ε) :
    benchmark p ε-V p ε ≤ K*p*η^3+4*q*unit p ε := by
  have hn := H₀.pos
  have hb := mul_le_mul_of_nonneg_left hh (pow_nonneg hn.le 3)
  rw [game_eq H₀,benchmark,←show pass p ε=p^(5/3:ℝ)*H (ε/p^(2/3:ℝ)) from rfl]
  linarith only [hb,mul_le_mul_of_nonneg_left (charge_up H₀ he) hq,
    (scaled_payout H₀ he).1,congrArg (K*·) (step_param H₀)]

end PL01.Family.Coin.Noise.OracleGame
