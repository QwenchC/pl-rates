import Papers.ReedCash
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

variable (D : B.Radial)
include D

lemma gate_fee :
    (1-gate B)*(B.U (fun _ => mark B) B.z+B.S (-B.z)*mark B)=
      (1-B.S B.z)*B.S (-B.z)*mark B := by
  let T := fun _ : ℝ => mark B
  have hm := mark_pos B
  have hu : 0<B.U T B.z := add_pos (Mirror.room B.last_mem D.unit).rv_pos (mul_pos B.s_pos hm)
  have he : 0<B.exitCost T :=
    mul_pos (sub_pos.mpr D.unit) (div_pos hm hu)
  have hx : B.exitCost T*B.U T B.z=L*B.S (-B.z)*mark B := by
    rw [exitCost,mul_assoc,div_mul_cancel₀ _ hu.ne',show 1-B.S B.z=L*B.S (-B.z) by linarith only [D.stopX]]
  have hc : gate B*(L+B.exitCost T)=L+B.S B.z*B.exitCost T :=
    div_mul_cancel₀ _ (add_pos B.lp he).ne'
  apply mul_left_cancel₀ B.lp.ne'
  change L*((1-gate B)*(B.U T B.z+B.S (-B.z)*mark B))=_
  linear_combination -B.U T B.z*hc+(gate B-B.S B.z)*hx

lemma gate_cash :
    (1-gate B)*cash (B.z^2) ℓ (B.S B.z) (B.S (-B.z)) (B.F B.z/B.z)=
      2*(1-B.S B.z)*initial B := by
  have hn : 0<1-ℓ*B.z^2 := npos B.run.lt B.run.right
  have hz := B.run.hz
  have h₁ :
      (1+B.z^2)*n ℓ B.z*(B.U (fun _ => mark B) B.z+B.S (-B.z)*mark B)=
      B.z*cash (B.z^2) ℓ (B.S B.z) (B.S (-B.z)) (B.F B.z/B.z) := by
    unfold U rv rwgt mark cash w n
    generalize 1-ℓ*B.z^2=d at hn ⊢
    field_simp
    ring
  have h₂ : (1+B.z^2)*mark B=2*B.z := mul_div_cancel₀ _ (by positivity)
  apply mul_left_cancel₀ hz.ne'
  unfold initial
  linear_combination (1+B.z^2)*n ℓ B.z*gate_fee D-(1-gate B)*h₁+
    n ℓ B.z*(1-B.S B.z)*B.S (-B.z)*h₂

lemma gate_floor : top (B.z^2) ℓ (initial B)≤gate B*bottom (B.z^2) ℓ (initial B) := by
  have hh : 0≤1-gate B := sub_nonneg.mpr (D.small (T:=fun _ => mark B) (mark_pos _)).le
  have hr := (radial_range D).1
  have hn := npos B.run.lt B.run.right
  have he := mul_le_mul_of_nonneg_left (cash_le D) hh
  rw [gate_cash D] at he
  rw [radial_top D,radial_bottom D]
  linear_combination (1+B.z^2)*n ℓ B.z*he+
    2*(1+B.z^2)*n ℓ B.z*initial B*radius_le D

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
