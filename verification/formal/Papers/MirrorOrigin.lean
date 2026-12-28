import Papers.MirrorRound
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
lemma margin {q d L : ℝ} (hl : 0≤ℓ) (h1 : ℓ<1) (hq : 0≤q) (ht : q<1)
    (hd : 0<d) (ha : 0<α)
    (hΔ : (1+q)*d+(1+ℓ)*α=1-ℓ)
    (hp : d+ℓ*α≤L*d-ℓ*ρ)
    (hs : ρ+L*α=1)
    (hr : 2*q*(d+ℓ*α)≤(1-ℓ*q)*(ρ-α)) :
    α+q*d≤d+ℓ*α := by
  have hn := sub_pos.mpr (show ℓ*q<1 by nlinarith only [h1,hq,ht])
  have hp' : (ρ+α)*(d+ℓ*α)≤d := by
    linear_combination α*hp+d*hs
  have hr' : 2*(α+q*d)≤(1-ℓ*q)*(ρ+α) := by
    linear_combination hr
  have e : 2*(α+q*d)*(d+ℓ*α)≤(1-ℓ*q)*d :=
    calc
      _ ≤ (1-ℓ*q)*(ρ+α)*(d+ℓ*α) :=
        mul_le_mul_of_nonneg_right hr' (add_pos_of_pos_of_nonneg hd (mul_nonneg hl ha.le)).le
      _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hp' hn.le
  have he : (1-ℓ)*α≤(1-q)*d := by
    apply le_of_mul_le_mul_right _ (show 0<2*ℓ*α+(1+ℓ*q)*d by positivity)
    have := sub_pos.mpr h1
    linear_combination (1-ℓ)*e-(1-ℓ*q)*d*hΔ
  linarith only [he]

lemma half_radial (D : B.Radial) : 1-β≤β-ℓ := by
  rcases le_total ℓ 0 with hl|hl
  · have hq := B.run.end_Q
    rw [Q,Q,D.endF] at hq
    have hx := B.first
    rw [Q] at hx
    have h₁ := mul_le_mul_of_nonneg_right B.hl.le (show 0≤1-β by linarith only [B.high])
    linarith only [h₁,hq,D.stopX,hx,hl,congrArg (fun x => L*x) hx]
  let d := B.F (-B.z)/B.z
  have hd : 0<d := div_pos B.fp B.run.hz
  have hd' : B.F (-B.z)=B.z*d := (mul_div_cancel₀ _ B.run.hz.ne').symm
  have he : P ℓ B.S B.F (-B.z)=B.z*(d+ℓ*B.S (-B.z)) := by rw [P,hd'];ring
  have hs := B.first
  rw [Q,hd'] at hs
  have hb := B.second
  rw [D.v,he,mul_comm (β-ℓ)] at hb
  have hb' := mul_left_cancel₀ B.run.hz.ne' hb
  have hq : B.z^2<1 := by nlinarith only [B.run.hz,B.run.ht]
  suffices hh : B.S (-B.z)+B.z^2*d≤d+ℓ*B.S (-B.z) by linarith only [hh,hs,hb']
  apply margin hl B.run.lt (sq_nonneg B.z) hq hd D.pos _ _ D.stopX
  · have hr := B.run.lower (show 0≤P ℓ B.S B.F (-B.z) by
      rw [he];exact mul_nonneg B.run.hz.le (add_nonneg hd.le (mul_nonneg hl D.pos.le)))
    rw [he,n] at hr
    linarith only [hr]
  · linarith only [hb',hs]
  have hp := B.run.end_P B.last_mem
  rw [he,P,D.endF,hd'] at hp
  apply le_of_mul_le_mul_left _ B.run.hz
  linarith only [hp]


lemma zv_straight (D : B.Straight) : B.z*B.v≤1 := by
  rw [← D.stopY]
  nlinarith only [D.stopX,mul_le_of_le_one_left B.s_pos.le
    (show B.z^2≤1 by nlinarith only [B.run.hz,B.run.ht])]

lemma half_straight (D : B.Straight) : 1-β≤β-ℓ := by
  have h := B.first
  have hp := B.second
  rw [Q,D.zero] at h
  rw [P,D.zero,mul_zero,sub_zero] at hp
  have hb : 0<β-ℓ := pos_of_mul_pos_left (hp ▸ B.fp) B.vp'.le
  linarith only [h,congrArg (fun x => B.z*x) hp,
    mul_le_of_le_one_right hb.le (zv_straight D)]

lemma half (D : B.Radial ∨ B.Straight) : 1-β≤β-ℓ :=
  D.elim half_radial half_straight

def origin (B : Seed p ℓ β L) := P ℓ B.S B.F (-B.z)

lemma origin_ge (D : B.Radial ∨ B.Straight) : (1-ℓ)*B.z/2≤origin B := by
  have h := sub_pos.mpr B.run.lt
  rw [origin,B.second]
  linarith only [mul_le_mul_of_nonneg_right (half D) B.vp'.le,
    mul_le_mul_of_nonneg_left B.hv h.le]

lemma origin_pos (D : B.Radial ∨ B.Straight) : 0<origin B :=
  lt_of_lt_of_le (div_pos (mul_pos (sub_pos.mpr B.run.lt) B.run.hz) (by norm_num))
    (origin_ge D)

end PL01.Family.PG.Transfer.Seed.Mirror
