import Papers.WeaveInitial
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma radial_cost (D : B.Radial) :
    B.S B.z*(1-B.z^2)≤gate B-B.z*B.v := by
  let Q := mark B/B.U (fun _ => mark B) B.z
  have hm := mark_pos B
  have hy := room B.last_mem D.unit
  have hu : 0<B.U (fun _ => mark B) B.z := add_pos hy.rv_pos (mul_pos B.s_pos hm)
  have hq : 0<Q := div_pos hm hu
  have hs : B.S B.z*Q≤1 := by
    rw [show Q=mark B/B.U (fun _ => mark B) B.z from rfl,← mul_div_assoc,div_le_one hu,U]
    exact le_add_of_nonneg_left hy.rv_pos.le
  have hr := grow_radius D
  have h₁ : B.S (-B.z)*(1+B.z^2)*Q≤1-B.z^2 := by
    refine (mul_le_mul_of_nonneg_right hr hq.le).trans ?_
    have he : 0≤1-B.z^2 := (wpos B.run.right).le
    linarith only [mul_le_mul_of_nonneg_left hs he]
  have h₂ : 2*((1-B.S B.z)*Q)≤(1-B.z^2)*(L+(1-B.S B.z)*Q) := by
    rw [show 1-B.S B.z=L*B.S (-B.z) by linarith only [D.stopX]]
    have := B.lp
    linear_combination L*h₁
  rw [D.v,le_sub_iff_add_le]
  have hk := mul_pos (sub_pos.mpr D.unit) hq
  change _ ≤ (L+B.S B.z*((1-B.S B.z)*Q))/(L+(1-B.S B.z)*Q)
  rw [le_div_iff₀ (add_pos B.lp hk)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr D.unit).le,
    mul_pos (sub_pos.mpr D.unit) hk]

lemma right_cost (H : Scope B c) :
    B.S B.z*(1-B.z^2)≤c-B.z*B.v := by
  rcases H.branch with ⟨D,rfl⟩|⟨D,rfl⟩
  · exact radial_cost D
  linarith only [D.stopX,congrArg (fun x => B.z*x) D.stopY]

lemma first_cost (H : Scope B c) (hi : 0≤ i) (hj : i≤j) :
    B.S B.z*(j-B.z^2*i)≤c*j-B.z*B.v*i := by
  have := sub_pos.mpr H.hc
  linear_combination i*right_cost H+(c-B.S B.z)*hj

lemma restored (H : Scope B c) (ht : t∈B.arcSet) {d : ℝ}
    (hs : Polys.Side (t/B.z) d) :
    R ℓ t*B.S t*(1+width ℓ (B.z^2)) ≤
      R ℓ B.z*B.S B.z*(1+width ℓ (B.z^2)-d/5*width ℓ (B.z^2)*(1-t/B.z)) := by
  have D : Orbit.Profile B.run := ⟨(origin_pos H.kind).le,H.g⟩
  have h1 := D.fraction ht hs
  rw [Orbit.level,Orbit.level,Orbit.level,R_even] at h1
  have h2 := mul_le_mul_of_nonneg_left H.radius (Rp B.run.lt B.run.right).le
  have h3 : 0≤d := by rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have h4 := sub_nonneg.mpr (yp ht).2
  have hx := (sq_nonneg B.z).trans (xp ℓ _ (sq_nonneg B.z))
  linear_combination (1+width ℓ (B.z^2))/2*h1+d/10*(1-t/B.z)*h2

lemma disc_sqrt (hl : ℓ<1) (hz : |z|<1) (ht : |t|<1) (hh : z*y=t)
    (hx : 0≤x) (hj : 0≤j-z^2*i)
    (hd : 0≤(j-z^2*i)^2*(1+x)^2*(1-z^2*y^2)*(1-ℓ*z^2*y^2)-
      (j-z^2*y*i)^2*(1+x-d*x*(1-y))^2*(1-z^2)*(1-ℓ*z^2)) :
    (j-z^2*y*i)*(1+x-d*x*(1-y))*R ℓ z≤(j-z^2*i)*(1+x)*R ℓ t := by
  have hr := Rp hl ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow _ (R ℓ t),Cutoff.R_sq hl hz,Cutoff.R_sq hl ht,
    mul_pow (j-z^2*y*i),mul_pow (j-z^2*i)]
  unfold w n
  rw [← hh]
  linarith only [hd]

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
