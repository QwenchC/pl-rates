import Papers.PriceEdges
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

namespace Room
variable (H : B.Room T c t)
include H

lemma factor_eq (k : ℝ) (hs : 0<B.S t) :
    (B.flow k).K t*B.S t^2/((1-ℓ)*(B.flow k).l t)*B.scaleM T k t=
    B.charge T k t^2*B.S t^2*B.U T t/((1-ℓ)*rwgt ℓ t) := by
  rw [scale B T hs]
  have hf := H.hf
  have hw := H.hw
  have hr := H.hr
  have hu := H.hu
  have h := sub_pos.mpr B.run.lt
  have he : (B.flow k).l t=B.S t/(B.F t*w t) := rfl
  rw [he,charge,coin,rv]
  field_simp

lemma matrix (k : ℝ) (hs : 0<B.S t) (he : B.good T c t) :
    (B.flow k).K t*B.S t^2/((1-ℓ)*(B.flow k).l t)*
    ((B.book T c k).G t+(B.book T c k).J t-
     (B.flow k).t t/(1-(B.flow k).t t)*(B.book T c k).D t)≥
    (B.book T c k).M t^2*B.S t^2 := by
  let v := B.out T c t+B.j T t-(B.flow k).t t/(1-(B.flow k).t t)*B.drop T c t
  have h : (B.book T c k).G t+(B.book T c k).J t-
      (B.flow k).t t/(1-(B.flow k).t t)*(B.book T c k).D t=B.scaleM T k t*v := by
    simp only [book,v]
    ring
  rw [h,← mul_assoc,H.factor_eq k hs,div_mul_eq_mul_div]
  change B.charge T k t^2*_ ≤ _
  rw [le_div_iff₀ (mul_pos (sub_pos.mpr B.run.lt) H.hr),mul_assoc _ (B.U T t) v]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg _) (sq_nonneg _))
end Room
end Seed
end PL01.Family.PG.Transfer
