import Papers.ReedScene
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

def radiusLow (B : Seed p ℓ β L) := B.S (-B.z)+2*B.z*origin B/n ℓ B.z
def cash (q ℓ r s f : ℝ) := (1+q)*(1-q)*f+2*(1-ℓ*q)*(r+s)

lemma rate_ge (h : B.Radial ∨ B.Straight) : (1-ℓ)/2≤originRate B := by
  rw [originRate,le_div_iff₀ B.run.hz]
  linarith only [origin_ge h]
lemma radial_scale (B : Seed p ℓ β L) :
    n ℓ B.z*(radiusLow B-B.S (-B.z))=2*B.z*origin B := by
  rw [radiusLow,add_sub_cancel_left,mul_div_cancel₀ _ (npos B.run.lt B.run.right).ne']

variable (D : B.Radial)
include D

lemma radius_pos : 0<radiusLow B := by
  exact add_pos D.pos (div_pos (mul_pos (mul_pos (by norm_num) B.run.hz)
    (origin_pos (Or.inl D))) (npos B.run.lt B.run.right))

lemma radius_le : radiusLow B≤B.S B.z := by
  have h := B.run.lower (origin_pos (Or.inl D)).le
  apply le_of_mul_le_mul_left _ (npos B.run.lt B.run.right)
  have he := radial_scale B
  unfold origin at he
  linarith only [h,he]

lemma radial_balance : (1+B.z^2)*originRate B=1-ℓ-initial B := by
  simpa only [rz D] using balance B

lemma radial_rn : rn (B.z^2) ℓ (initial B)=(1+B.z^2)*n ℓ B.z*radiusLow B := by
  have e : 1-ℓ=(1+B.z^2)*originRate B+initial B := by
    linarith only [radial_balance D]
  rw [rn,e]
  have u : B.z*originRate B=origin B := mul_div_cancel₀ _ B.run.hz.ne'
  unfold initial
  linear_combination -(1+B.z^2)*radial_scale B+2*B.z*(1+B.z^2)*u

lemma low_state : 0≤originRate B+ℓ*radiusLow B := by
  have h := rate_ge (Or.inl D)
  have hu := (radius_le D).trans D.unit.le
  rcases le_total ℓ 0 with hl|hl
  · linarith only [B.run.hl,h,mul_le_mul_of_nonpos_left hu hl]
  linarith only [h,B.run.lt,mul_nonneg hl (radius_pos D).le]

lemma cash_pos :
    0<cash (B.z^2) ℓ (radiusLow B) (B.S (-B.z)) (originRate B+ℓ*radiusLow B) := by
  have hn : 0<1-ℓ*B.z^2 := npos B.run.lt B.run.right
  have hr := radius_pos D
  have ha := D.pos
  have hw := sub_pos.mpr (Weave.zp B)
  have he := low_state D
  unfold cash
  positivity

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
