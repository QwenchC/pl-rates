import Papers.PollenSeeds
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Haven
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ξ ω R ν p r b : ℝ} {F : Smooth E} {f : Haven E q ε ξ ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

lemma reduce (hr : 0 ≤ r) (h : ∀ n ≥ k, allowance ν n ≤ ENNReal.ofReal (ξ^2/7))
    (h' : ENNReal.ofReal (baseCost q ε ξ) ≤
      (ENNReal.ofReal r+4*allowance ν (k+1))+3*allowance ν k) :
    1-ε*(q.cost+30*ξ)-2*ξ^2 ≤ r := by
  have ht := h'.trans (add_le_add (add_le_add le_rfl (mul_le_mul_right (h (k+1) (by omega)) 4))
    (mul_le_mul_right (h k le_rfl) 3))
  rw [←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_ofNat 3,←ENNReal.ofReal_mul (by norm_num),
    ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_add hr (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
  unfold baseCost ModelAt.price at ht
  linarith only [ht]

end PL01.Family.Coin.Trails.Arc.Shield.Haven
