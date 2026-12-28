import Papers.FixedPoint
import Papers.FixedDecay
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

theorem endpoint (h : Supports F) (hL : Listed F x D₀ n k e)
    (hr : 0 < r) (hu : r ≤ 1) (hβ : β ∈ Icc (0:ℝ) 1)
    (hk : 1/2^k ≤ r) (hc : 0 ≤ c) (he : e ∈ Icc (0:ℝ) (c*r^β)) :
    ‖negGrad F (x+D₀)-negGrad F x‖ ≤ (4*‖D₀‖+√(2*c))*r^(β*power n) := by
  obtain ⟨j,hj,h₁,h₂⟩ := choose_mark hr hu hβ hk
  apply le_trans (pointwise h he.1 hL hj)
  linarith only [mul_le_mul_of_nonneg_right (ratio_decay hr h₂ n) (norm_nonneg D₀),
    root_decay hr hu hβ.1 hc h₁ he.2 n]

theorem probe_endpoint (h : Supports F) (hr : 0 < r) (hu : r ≤ 1)
    (hβ : β ∈ Icc (0:ℝ) 1) (hk : 1/2^k ≤ r) (hc : 0 ≤ c) (he : e ∈ Icc (0:ℝ) (c*r^β))
    (hp : ∀ j<k, ∃ (α : ℝ) (y w z P U A B R Z : E),
      Probe F n e α (mark n (j+1)) D₀ x y w z P U A B R Z) :
    ‖negGrad F (x+D₀)-negGrad F x‖ ≤ (4*‖D₀‖+√(2*charge n c))*r^(β*power n) := by
  apply endpoint h (e:=charge n e) _ hr hu hβ hk (by unfold charge;positivity)
  · have := he.1
    refine ⟨by unfold charge;positivity,?_⟩
    unfold charge
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he.2 (by positivity)
  intro j hj
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hj⟩ := hp j hj
  exact hj.keep

end Coin.Fixed
end PL01.Family
