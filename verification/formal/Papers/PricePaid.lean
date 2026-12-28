import Papers.PriceLaw
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}


def exitCost (B : Seed p ℓ β L) (T : ℝ → ℝ) :=
  (1-B.S B.z)*(T B.z/B.U T B.z)
def blend (B : Seed p ℓ β L) (T : ℝ → ℝ) :=
  (L+B.S B.z*B.exitCost T)/(L+B.exitCost T)

namespace Radial
variable (D : B.Radial)
include D
lemma paid (H : B.Interior T c) :
    (B.flow L).tail (B.book T c L) B.z = T B.z/B.U T B.z := by
  have hv : (B.flow L).K B.z*B.S B.z=1 := (B.ks L).trans D.flux
  have he := (H.room _ B.last_mem).hu
  change (B.flow L).K B.z-(B.flow L).K B.z*B.coin T B.z=_
  rw [coin]
  field_simp
  rw [U]
  linear_combination T B.z*hv

lemma split (H : B.Interior T (B.blend T)) :
    B.blend T*(B.flow L).mass (B.book T (B.blend T) L) L (B.S B.z) B.z=
    L+B.S B.z*(1-B.S B.z)*(B.flow L).tail (B.book T (B.blend T) L) B.z := by
  have e := H.room B.z B.last_mem
  have he : 0≤B.exitCost T := mul_nonneg (sub_nonneg.mpr D.unit.le)
    (div_nonneg e.pos e.hu.le)
  rw [Modes.mass,D.paid H,blend]
  change (L+B.S B.z*B.exitCost T)/(L+B.exitCost T)*(L+B.exitCost T)=_
  rw [div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg B.lp he).ne']
  rw [exitCost]
  ring

theorem legal (H : B.Interior T (B.blend T))
    (Hb : (∀ t∈B.arcSet,B.drop T (B.blend T) t=0) ∨
      B.integral T L≤L-B.exitCost T) :
    Legal B (B.book T (B.blend T) L) (B.blend T) := by
  have e := H.room _ B.last_mem
  refine ⟨e.strict B.s_pos (B.run.hz.trans_le e.high) B.lp,D.split H,
    fun t ht => H.signs B.lp ht (D.positive ht),H.regular L,?_⟩
  rcases Hb with h|h
  · exact Or.inl (Interior.tail (B:=B) L h)
  refine Or.inr ⟨((H.room _ B.first_mem).ratio_end D.pos B.lp).2,H.cap L ?_⟩
  rw [D.paid H]
  exact h
end Radial

namespace Straight
variable (D : B.Straight)
include D
theorem legal (H : B.Interior T 1)
    (Hb : (∀ t∈B.arcSet,B.drop T 1 t=0) ∨ B.integral T B.initial≤B.initial) :
    Legal B (B.book T 1 B.initial) := by
  have e := (H.room _ B.last_mem).ratio_end B.s_pos (kpos (B:=B))
  refine ⟨e.1.le,e.2,H.mass _ D.zero,
    fun t ht => H.signs kpos (Ioc_subset_Icc_self ht) (B.run.strict _ ht).1,
    H.regular _,?_⟩
  rcases Hb with h|h
  · exact Or.inl (Interior.tail (B:=B) _ h)
  exact Or.inr (H.cap _ h)
end Straight
end Seed
end PL01.Family.PG.Transfer
