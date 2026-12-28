import Papers.PriceLow
import Papers.PricePaid
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}


namespace Radial
variable (D : B.Radial)
include D
lemma positive_exit (ht : 0<T B.z) : 0<B.exitCost T := by
  have e := B.f_pos B.last_mem
  have h : 0<B.U T B.z :=
    add_pos (mul_pos (div_pos (wpos B.run.right) (npos B.run.lt B.run.right)) e)
      (mul_pos B.s_pos ht)
  exact mul_pos (sub_pos.mpr D.unit) (div_pos ht h)

lemma large (ht : 0<T B.z) : B.S B.z<B.blend T := by
  rw [blend,lt_div_iff₀ (add_pos B.lp (D.positive_exit ht))]
  linarith only [mul_lt_of_lt_one_left B.lp D.unit]

lemma small (ht : 0<T B.z) : B.blend T<1 := by
  rw [blend,div_lt_iff₀ (add_pos B.lp (D.positive_exit ht))]
  linarith only [mul_lt_of_lt_one_left (D.positive_exit ht) D.unit]

theorem of_ric (H : B.Ric T (B.blend T)) :
    ∃ A c,Legal B A c := by
  have hh := D.large (B.run.hz.trans_le (H.high _ B.last_mem))
  exact ⟨_,_,D.legal (H.interior D.unit hh) (Or.inl (H.no_drop D.unit hh))⟩
end Radial

namespace Straight
theorem of_ric (D : B.Straight) (H : B.Ric T 1) : ∃ A,Legal B A :=
  ⟨_,D.legal (H.interior D.unit D.unit) (Or.inl (H.no_drop D.unit D.unit))⟩
end Straight
end Seed
end PL01.Family.PG.Transfer
