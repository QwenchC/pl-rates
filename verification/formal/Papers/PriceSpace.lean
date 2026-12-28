import Papers.PriceArc
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

lemma dω (t : ℝ) : HasDerivAt w (-2*t) t := by
  unfold w
  convert! (((hasDerivAt_id' t).pow 2).const_sub 1) using 1
  ring
lemma dν (ℓ t : ℝ) : HasDerivAt (n ℓ) (-2*ℓ*t) t := by
  unfold n
  convert! ((((hasDerivAt_id' t).pow 2).const_mul ℓ).const_sub 1) using 1
  ring

namespace Room
variable (H : B.Room T c t)
include H
lemma hw : 0<w t := wpos (B.run.inside_arc H.mem)
lemma hn : 0<n ℓ t := npos B.run.lt (B.run.inside_arc H.mem)
lemma hr : 0<rwgt ℓ t := div_pos H.hw H.hn
lemma hf : 0<B.F t := B.f_pos H.mem
lemma rv_pos : 0<B.rv t := mul_pos H.hr H.hf
lemma hs : 0≤B.S t := (B.run.nn _ H.mem).1
lemma hu : 0<B.U T t := add_pos_of_pos_of_nonneg H.rv_pos (mul_nonneg H.hs H.pos)
lemma coin_pos : 0<B.coin T t := div_pos H.rv_pos H.hu
lemma coin_le : B.coin T t≤1 :=
  (div_le_iff₀ H.hu).mpr (by rw [one_mul,U];exact le_add_of_nonneg_right (mul_nonneg H.hs H.pos))
lemma j_pos : 0≤B.j T t :=
  div_nonneg (sub_nonneg.mpr H.low) (sub_nonneg.mpr H.angle.le)
lemma pos_scale (hk : 0<k) : 0<B.scaleM T k t :=
  div_pos (mul_pos (B.flux_pos hk H.mem) H.coin_pos) H.hw
lemma pos_out (hd : 0≤B.drop T c t) : 0≤B.out T c t := by
  have e : (c-B.S t)*B.out T c t = T t-t+B.S t*B.drop T c t := by
    rw [drop,out]
    have := H.cp
    field_simp
    ring
  exact nonneg_of_mul_nonneg_right (e.symm ▸ add_nonneg (sub_nonneg.mpr H.high)
    (mul_nonneg H.hs hd)) (sub_pos.mpr H.sl)
lemma rc : (B.flow 1).t t<1 := by
  change t*B.S t/B.v<1
  rw [div_lt_iff₀ B.vp',one_mul]
  exact H.angle
omit H in
lemma scale (B : Seed p ℓ β L) (T : ℝ → ℝ) (hs : 0<B.S t) (k : ℝ) :
    B.scaleM T k t = B.charge T k t*B.S t/w t := by
  simp only [scaleM,charge,flow]
  field_simp
lemma scale_eq (k : ℝ) :
    B.scaleM T k t*B.U T t = B.flux k t*B.F t/n ℓ t := by
  have := H.hw
  have := H.hn
  rw [scaleM,coin,div_mul_eq_mul_div, mul_assoc,div_mul_cancel₀ _ H.hu.ne',
    rv,rwgt]
  field_simp
end Room
end Seed
end PL01.Family.PG.Transfer
