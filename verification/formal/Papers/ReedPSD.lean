import Papers.ReedView
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

namespace View
variable (H : View B c T t x a b)
include H

lemma ps (K : Three (B.z^2) ℓ x a b (Weave.ratio B) (initial B)) :
    (1-ℓ)*rwgt ℓ t≤B.U T t*(B.back T c t+B.j T t) := by
  have Z := H.toScene
  have hb := H.den
  have hz := B.run.hz
  have hs := sub_pos.mpr (H.apt.sl.trans_le H.scope.hu)
  have hd := Z.drive
  have hn := npos B.run.lt (B.run.inside_arc Z.mem)
  have hu := H.apt.hu
  have hl := K.collapse (by rw [Z.div_eq];exact major_pos Z.mem) Z.np Z.lower Z.upper
  have h := unpack (add_pos_of_pos_of_nonneg (Weave.rp B) (sq_nonneg _)) (balance B) hl
  have h1 := mul_le_mul_of_nonneg_left h hz.le
  have h2 := mul_le_mul_of_nonneg_right H.light H.pair_nn
  have h3 := mul_le_mul_of_nonneg_left H.pair_bound (show 0≤ n ℓ t*a*B.U T t by positivity)
  apply le_of_mul_le_mul_left _
    (show 0<B.z*n ℓ t*a^2*(1-B.S t)*(1+Weave.ratio B*x*B.S t) by positivity)
  have e : n ℓ t*rwgt ℓ t=1-B.z^2*x^2 := by
    rw [rwgt,mul_div_cancel₀ _ hn.ne',Z.wval]
  linear_combination h1+h2+h3+B.z*a^2*(1-B.S t)*(1+Weave.ratio B*x*B.S t)*(1-ℓ)*e
end View

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
