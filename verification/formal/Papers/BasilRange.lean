import Papers.BasilBounds
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Uniform
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
variable {q : Plan} {j : Jet} {a K η p : ℝ}

open Table
def count (p : ℝ) := ⌈1/(sample p).t⌉₊
def excess := 3536*W a₀^2*K₃^3
def rate (p : ℝ) := (sample p).value+excess*p^2

lemma size (hp : 0 < p) (hl : p ≤ 1/1000000) :
    Valid (sample p) ∧ Costs (sample p) ∧ (sample p).D ≤ 2*p ∧
    p=(sample p).D/(1+(sample p).D) := by
  have ht : p < 1 := by linarith only [hl]
  have he := eta_data hp ht
  have hz : eta p ≤ 1/99 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num)
    change (sample p).D ≤ _
    rw [he.2.1,div_le_iff₀ (sub_pos.mpr ht)]
    linarith only [hl]
  obtain ⟨_,h,hc,hk⟩ := span a_pos.le a_sq k₃pos.le k₃cube he.1 hz
  refine ⟨⟨h,lt_of_lt_of_le (by norm_num) (hc.positive h rfl),hk⟩,
    hc,?_,he.2.2⟩
  rw [he.2.1,div_le_iff₀ (sub_pos.mpr ht)]
  linarith only [mul_le_mul_of_nonneg_left hl hp.le,hp]

lemma compare (g : Ready (sample p)) (hc : Costs (sample p))
    (hs : (sample p).D ≤ 2*p) {z : ℝ} (hz : z ≤ (sample p).t^3) :
    bound (sample p) z ≤ rate p := by
  let q := sample p
  have ht : 0 < q.t := g.t
  have hd : 0 < q.D := g.hp
  have hk := g.k
  have hy : 0 ≤ q.cost := by
    change 0 ≤ q.t^3*32
    positivity
  have hi : q.k*q.D/(1+2*q.cost) ≤ q.k*q.D :=
    div_le_self (mul_nonneg hk hd.le) (by linarith only [hy])
  have h₁ : cost q+z ≤ 221*q.t^3 := by
    have hh : cost q ≤ 220*q.t^3 := hc.price g rfl
    change z ≤ q.t^3 at hz
    linarith only [hh,hz]
  have he : q.t^3=K₃^3*q.D := mul_pow K₃ (eta p) 3
  have h₂ : q.D*(4*q.W^2*(cost q+z)) ≤ excess*p^2 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
      (by positivity : 0 ≤ 4*q.W^2)) hd.le).trans
    rw [he,show q.W=W a₀ from rfl,excess]
    have hh : q.D^2 ≤ (2*p)^2 := pow_le_pow_left₀ hd.le hs 2
    linarith only [mul_le_mul_of_nonneg_left hh
        (mul_nonneg (sq_nonneg (W a₀)) (pow_nonneg k₃pos.le 3))]
  change 1-q.D*(q.k-4*q.W^2*(cost q+z)) ≤ 1-q.k*q.D/(1+2*q.cost)+excess*p^2
  linarith only [h₂,hi]

end PL01.Family.Coin.Seeds.Interval.Uniform
