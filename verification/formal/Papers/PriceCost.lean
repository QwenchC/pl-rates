import Papers.PriceSlope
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

lemma coin_d (k : ℝ) (hs : 0<B.S t) :
    HasDerivAt (B.coin T) ((p*(B.flow k).l t+(B.flow k).u t)*B.coin T t-
      (B.flow k).u t-B.S t*B.coin T t*Ω p ℓ T t/B.U T t/w t) t := by
  convert! H.dcoin using 1
  have he : rwgt ℓ t*B.S t/B.rv t=B.S t/B.F t := by
    have := H.hr
    have := H.hf
    rw [rv]
    field_simp
  have hx : (B.flow k).u t*(B.coin T t-1)= -B.rv t*T t/B.U T t/w t := by
    have h : B.coin T t-1= -B.S t*T t/B.U T t := by
      rw [coin,div_sub_one H.hu.ne']
      congr 1
      rw [U]
      ring
    rw [h]
    have := H.hw
    have := H.hn
    simp only [flow,rv,rwgt]
    field_simp
  rw [show p*rwgt ℓ t*B.S t/B.rv t=p*(rwgt ℓ t*B.S t/B.rv t) by ring,he,
    show (B.flow k).l t=B.S t/B.F t/w t by simp only [flow,div_div]]
  linear_combination hx

lemma cost (k : ℝ) (hs : 0<B.S t) :
    HasDerivAt (B.book T c k).M
      ((B.book T c k).J t-(B.book T c k).G t-(B.book T c k).D t-(B.flow k).w t) t := by
  have hx : B.scaleM T k t=(B.flow k).K t*B.coin T t*B.S t/w t := scale B T hs k
  convert! (B.dK k H.mem hs).mul (H.coin_d k hs) using 1
  simp only [book,drop,help,Action.Modes.w,hx]
  ring
end Room
end Seed
end PL01.Family.PG.Transfer
