import Papers.WashSeeds
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

open Arena
lemma precision (hd : 0 < δ) (he : 0 < ε) (hr : 0 < R) :
    ∃ ν, Precision δ ε R ν := by
  let z := ModelAt.size δ R
  have hz : 0 < z := by unfold z ModelAt.size; positivity
  let ν := min (min (1/100) (ε/(2*(R+100)))) (ε^2/(δ*(6*z)))
  have h₁ : ν ≤ min (1/100) (ε/(2*(R+100))) := min_le_left _ _
  have h₂ : ν ≤ ε^2/(δ*(6*z)) := min_le_right _ _
  refine ⟨ν,⟨by unfold ν;positivity,h₁.trans (min_le_left _ _),?_⟩,?_⟩
  · linarith only [(le_div_iff₀ (by positivity : 0<2*(R+100))).mp
      (h₁.trans (min_le_right _ _))]
  · change δ*(6*ν*z) ≤ ε^2
    linarith only [(le_div_iff₀ (by positivity : 0<δ*(6*z))).mp h₂]

lemma dimension (he : 0 < ε) (hν : 0 < ν) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ n ≥ k, allowance ν n ≤ ENNReal.ofReal (ε^2/7) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((18/ν^2)/(ε^2/7))
  refine ⟨m+1,by omega,?_⟩
  intro n hn
  have hn' : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [allowance,←ENNReal.ofReal_mul (by positivity),←div_eq_mul_one_div]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity),mul_comm,←div_le_iff₀ (by positivity)]
  linarith

lemma reduce (hr : 0 ≤ r) (h : ∀ n ≥ k, allowance ν n ≤ ENNReal.ofReal (ε^2/7))
    (h' : ENNReal.ofReal (baseCost q ε) ≤
      (ENNReal.ofReal r+4*allowance ν (k+1))+3*allowance ν k) :
    1-ε*q.cost-32*ε^2 ≤ r := by
  have ht := h'.trans (add_le_add (add_le_add le_rfl (mul_le_mul_right (h (k+1) (by omega)) 4))
    (mul_le_mul_right (h k le_rfl) 3))
  rw [←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_ofNat 3,←ENNReal.ofReal_mul (by norm_num),
    ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_add hr (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
  unfold baseCost ModelAt.price at ht
  linarith only [ht]

end PL01.Family.Coin.Trails.Arc.Shield
