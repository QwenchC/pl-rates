import Papers.BankFare
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

lemma exit_floor (D : B.Radial) (hl : 3/4≤ℓ) :
    B.z*(1+ℓ)*B.S (-B.z)≤w B.z*B.F B.z := by
  have h₀ := B.run.end_P B.last_mem
  change Mirror.origin B≤P ℓ B.S B.F B.z at h₀
  rw [P] at h₀
  have hw := wpos B.run.right
  have hp : 0≤ℓ := by linarith
  have hz := B.run.hz
  have h1 := Mirror.grow_radius D
  have h2 := zq D
  unfold w n at *
  linarith only [mul_le_mul_of_nonneg_left h₀ hw.le,h2,
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hp hz.le)]

lemma exit_pay (D : B.Radial) (hl : 3/4≤ℓ) :
    B.S (-B.z)*B.tiltMap B.z*fare (B.z^2)≤B.U B.tiltMap B.z := by
  have hw := wpos B.run.right
  have hn := npos B.run.lt B.run.right
  have he := tilt_end B
  have ht := tilt_pos B
  have hh := compare_fare (sq_nonneg _) (zp B) hl B.run.lt
  apply le_trans (mul_le_mul_of_nonneg_left hh (mul_pos D.pos ht).le)
  have hr := Mirror.grow_radius D
  have hf := exit_floor D hl
  change _*( (1+B.z^2)/w B.z+(1+ℓ)*(9+7*B.z^2)/(16*n ℓ B.z)) ≤ _
  rw [U,rv,rwgt]
  have h1 : B.S (-B.z)*B.tiltMap B.z*((1+B.z^2)/w B.z)≤B.S B.z*B.tiltMap B.z := by
    field_simp
    rw [show 1-B.z^2=w B.z from rfl] at hr
    linarith only [hr,mul_le_mul_of_nonneg_right hr ht.le]
  have h2 : B.S (-B.z)*B.tiltMap B.z*((1+ℓ)*(9+7*B.z^2)/(16*n ℓ B.z))≤
      w B.z/n ℓ B.z*B.F B.z := by
    field_simp
    linarith only [hf,congrArg (fun x => B.S (-B.z)*(1+ℓ)*x) he]
  linarith only [h1,h2]

lemma cap_by (D : B.Radial) (hl : 3/4≤ℓ) (ha : 0≤a) (he : 1≤a*fare (B.z^2)) :
    tax B≤a := by
  rw [tax,div_le_iff₀ (end_pos B)]
  linarith only [mul_le_mul_of_nonneg_left (exit_pay D hl) ha,
    mul_le_mul_of_nonneg_left he (mul_pos D.pos (tilt_pos B)).le]

lemma cap_small (D : B.Radial) (hl : 3/4≤ℓ) (hq : B.z^2≤5/8) :
    tax B≤fee (B.z^2) := cap_by D hl (by unfold fee;linarith only [hq]) (fare_pay (sq_nonneg _) hq)
lemma cap_large (D : B.Radial) (hl : 3/4≤ℓ) (hq : 5/8≤B.z^2) :
    tax B≤1/6 := cap_by D hl (by norm_num) (fare_high hq (zp B))

end PL01.Family.PG.Transfer.Seed.Bank
