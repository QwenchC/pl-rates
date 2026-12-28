import Papers.PriceSlope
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

lemma uc : ContinuousAt (B.U T) t :=
  H.dv.continuousAt.add (H.ds.continuousAt.mul H.smooth.continuousAt)
lemma cc : ContinuousAt (B.coin T) t := H.dcoin.continuousAt
lemma sc (k : ℝ) : ContinuousAt (B.scaleM T k) t :=
  (((B.dflux k H.mem).continuousAt.mul H.cc).div (cont_w t) H.hw.ne')
lemma jc : ContinuousAt (B.j T) t :=
  (continuousAt_const.sub (continuousAt_id.mul H.smooth.continuousAt)).div
    (continuousAt_const.sub (continuousAt_id.mul H.ds.continuousAt)) (sub_pos.mpr H.angle).ne'
lemma bc : ContinuousAt (B.back T c) t :=
  (H.smooth.continuousAt.sub continuousAt_id).div
    (continuousAt_const.sub H.ds.continuousAt) (sub_pos.mpr H.sl).ne'
lemma oc (h : ContinuousAt (Ω p ℓ T) t) : ContinuousAt (B.out T c) t :=
  ((H.smooth.continuousAt.sub continuousAt_id).add
    (H.ds.continuousAt.mul ((h.div H.uc H.hu.ne').add H.jc))).div_const c

lemma ratio_end (h : 0<B.S t) (hk : 0<k) :
    0<(B.book T c k).M t ∧ (B.book T c k).M t≤(B.flow k).K t := by
  have e : 0<(B.flow k).K t := div_pos (B.flux_pos hk H.mem) h
  exact ⟨mul_pos e H.coin_pos,mul_le_of_le_one_right e.le H.coin_le⟩
lemma strict (hs : 0<B.S t) (ht : 0<T t) (hk : 0<k) :
    (B.book T c k).M t<(B.flow k).K t := by
  have e : 0<(B.flow k).K t := div_pos (B.flux_pos hk H.mem) hs
  apply mul_lt_of_lt_one_right e
  apply (div_lt_iff₀ H.hu).mpr
  rw [one_mul,U]
  exact lt_add_of_pos_right _ (mul_pos hs ht)

lemma gamma_cont (k : ℝ) : ContinuousAt (fun t => (B.flow k).t t) t :=
  (continuousAt_id.mul H.ds.continuousAt).div_const B.v
end Room
end Seed
end PL01.Family.PG.Transfer
