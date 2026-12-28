import Papers.BasilSpan
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Uniform
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
variable {q : Plan} {j : Jet} {a K η p : ℝ}

namespace Costs
variable (h : Costs q) (g : Ready q)
include h g

lemma positive (hl : q.L=1-q.a) : 0.09 ≤ margin q := by
  rw [margin]
  linarith only [hl,g.a.2,h.high,h.t]

lemma price (hl : q.L=1-q.a) : cost q ≤ 220*q.t^3 := by
  have ht := g.t
  have hd := h.diam
  have hx := g.diam
  have hq : 0 ≤ quad q := abs_nonneg _
  have hp := g.linear
  have hm := h.positive g hl
  have hb := mul_le_mul h.high hd hx (by positivity)
  have hw : linear q+2*quad q*Interval.diam q ≤ 28*q.t^2 := by linarith only [hb,h.lin]
  have H : (linear q+2*quad q*Interval.diam q)^2/(4*margin q) ≤ 60*q.t^3 := by
    rw [div_le_iff₀ (by linarith only [hm] : 0 < 4*margin q)]
    have h₁ := pow_le_pow_left₀ (by positivity) hw 2
    have h₂ := mul_le_mul_of_nonneg_left hm (pow_nonneg ht.le 3)
    have h₃ := mul_le_mul_of_nonneg_right h.t (pow_nonneg ht.le 3)
    linarith only [h₁,h₂,h₃,pow_nonneg ht.le 3]
  have h₁ := mul_le_mul h.lin hd hx (by positivity)
  have h₂ := mul_le_mul h.high (pow_le_pow_left₀ hx hd 2) (sq_nonneg _) (by positivity)
  rw [cost]
  linarith only [h₁,h₂,H,h.base,pow_nonneg ht.le 3]

lemma cells {n : ℕ} (hn : 0 < n) (hl : 1/q.t ≤ (n:ℝ)) : mesh q n ≤ q.t^3 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := g.t
  have hu := (div_le_iff₀ ht).mp hl
  rw [mesh,div_le_iff₀ (by positivity)]
  have hh := (mul_le_of_le_one_left (sq_nonneg (Interval.diam q)) g.L.2).trans
    (pow_le_pow_left₀ g.diam h.diam 2)
  linarith only [hh,mul_le_mul_of_nonneg_left hu (sq_nonneg q.t)]
end Costs

end PL01.Family.Coin.Seeds.Interval.Uniform
