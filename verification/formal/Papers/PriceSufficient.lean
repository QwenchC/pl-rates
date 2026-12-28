import Papers.PriceRic
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

def term (B : Seed p ℓ β L) (T : ℝ → ℝ) (t : ℝ) :=
  T t-t+(1-t*T t)/B.v
def bulk (B : Seed p ℓ β L) (T : ℝ → ℝ) (t : ℝ) :=
  (T t*B.term T t+(1-t/B.v)*Ω p ℓ T t)/rwgt ℓ t+(1-ℓ)*t/B.v

namespace Room
variable (H : B.Room T c t)
include H
lemma returns (hΩ : 0≤Ω p ℓ T t) (hx : B.back T c t≤B.j T t) :
    0≤B.drop T c t := by
  have h1 : B.back T c t≤B.help T t :=
    hx.trans (le_add_of_nonneg_left (div_nonneg hΩ H.hu.le))
  rw [back,div_le_iff₀ (sub_pos.mpr H.sl)] at h1
  rw [drop,sub_nonneg,out,div_le_iff₀ H.cp]
  linarith only [h1]

lemma trim {a : ℝ} (he : B.term T t*B.F t+B.bulk T t*B.S t≥1-ℓ)
    (ha : a=t*B.S t/B.v) :
    (1-ℓ)*rwgt ℓ t*(1-a) ≤ B.U T t*B.term T t + (B.S t-a)*Ω p ℓ T t := by
  rw [bulk] at he
  rw [ha,U,rv]
  have h1 := mul_le_mul_of_nonneg_left he H.hr.le
  have h2 := H.hr
  have h3 := B.vp'
  field_simp at h1 ⊢
  linarith only [h1]

lemma sum_eq (a : ℝ) (ha : a<1) :
    B.U T t*(B.out T c t+B.j T t-a/(1-a)*B.drop T c t)*(1-a)=
    B.U T t*((T t-t)/c+(1-a)*B.j T t)+
    (B.S t/c-a)*(Ω p ℓ T t+B.U T t*B.j T t) := by
  have := H.cp
  have := H.hu
  have := sub_pos.mpr ha
  rw [drop,out,help]
  field_simp
  ring
end Room
end Seed
end PL01.Family.PG.Transfer
