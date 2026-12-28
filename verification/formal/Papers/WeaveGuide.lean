import Papers.WeaveDisc
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma disc_cost (H : Scope B c) (ht : t∈B.arcSet)
    (hs : Polys.Side (t/B.z) d) (hi : 0≤Tile.rise (t/B.z) a)
    (hj : Tile.rise (t/B.z) a≤Tile.slide (B.z^2) (t/B.z) a)
    (hd : 0≤Tile.disc (B.z^2) ℓ (width ℓ (B.z^2)) (t/B.z) a (d/5)) :
    B.S t*(Tile.slide (B.z^2) (t/B.z) a-B.z^2*(t/B.z)*Tile.rise (t/B.z) a)≤
    c*Tile.slide (B.z^2) (t/B.z) a-B.z*B.v*Tile.rise (t/B.z) a := by
  let i := Tile.rise (t/B.z) a
  let j := Tile.slide (B.z^2) (t/B.z) a
  let x := width ℓ (B.z^2)
  have hx : 0≤x := (sq_nonneg B.z).trans (xp ℓ _ (sq_nonneg B.z))
  have hx1 : 0≤j-B.z^2*i :=
    sub_nonneg.mpr ((mul_le_of_le_one_left hi (zp B).le).trans hj)
  have hx2 : 0≤j-B.z^2*(t/B.z)*i := by
    linarith only [hx1,mul_nonneg (mul_nonneg (sq_nonneg B.z)
      (sub_nonneg.mpr (yp ht).2)) hi]
  have hv := disc_sqrt B.run.lt B.run.right (B.run.inside_arc ht) (arg B t)
    hx hx1 (i:=i) (j:=j) (d:=d/5) hd
  apply le_trans _ (first_cost H hi hj)
  have hr := Rp B.run.lt (B.run.inside_arc ht)
  have hr' := B.s_pos
  apply le_of_mul_le_mul_left _ (show 0<R ℓ t*(1+x) by positivity)
  linear_combination (j-B.z^2*(t/B.z)*i)*restored H ht hs+B.S B.z*hv

lemma guide (H : Scope B c) (ht : t∈B.arcSet) (hs : Polys.Side (t/B.z) d)
    (ha : 0<a) (hi : 0≤Tile.rise (t/B.z) a)
    (hj : Tile.rise (t/B.z) a≤Tile.slide (B.z^2) (t/B.z) a)
    (hd : 0≤Tile.disc (B.z^2) ℓ (width ℓ (B.z^2)) (t/B.z) a (d/5))
    (he : T t=B.z*(1+t/B.z)/a) :
    B.back T c t≤B.j T t := by
  have h := disc_cost H ht hs hi hj hd
  have e := room ht H.hr
  rw [back,j,div_le_div_iff₀ (sub_pos.mpr ((B.run.s_max ht).trans_lt H.hc))
    (sub_pos.mpr e.angle),he]
  have hz := B.run.hz
  unfold Tile.rise Tile.slide at h
  field_simp at h ⊢
  linarith only [h]

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
