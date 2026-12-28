import Papers.CoreSlope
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

namespace Core
open Finset
variable {N m : ℕ} {G H T : ℕ → E} {M D' : Table} {w h : ℕ → ℝ} {σ s v : ℝ}

variable {y : ℝ → Shape N}
namespace Path
variable (Pth : Path N k b y)
include Pth

lemma rate_diff (i : ℕ) :
    DifferentiableAt ℝ (fun t => testCost N k b t (damp (y t)) (serve (y t)) (spike i i)) 0 := by
  let M := spike i i
  have hg : DifferentiableAt ℝ (fun t => gaps N k (damp (y t)) (serve (y t)) M) 0 :=
    (show DifferentiableAt ℝ (fun x : Shape N => gaps N k (damp x) (serve x) M) (y 0)
      by rw [Pth.zero];exact (reg_gap _ _ _).differentiableAt (by norm_num)).comp _ Pth.smooth
  have hd : DifferentiableAt ℝ (fun t => debit (serve (y t)) M k) 0 :=
    (show DifferentiableAt ℝ (fun x : Shape N => debit (serve x) M k) (y 0)
      by rw [Pth.zero];exact (reg_debit _ _ _).differentiableAt (by norm_num)).comp _ Pth.smooth
  have hw := Pth.sum_diff
  change DifferentiableAt ℝ (fun t => testCost N k b t (damp (y t)) (serve (y t)) M) 0
  unfold testCost
  fun_prop

lemma slope_diff : DifferentiableAt ℝ (fun t => slope N k b t (y t)) 0 := by
  apply DifferentiableAt.fun_sum
  intro i _
  exact (Pth.rate_diff i).div (differentiableAt_const _ |>.add (Pth.damp_diff i))
    (add_pos_of_pos_of_nonneg (weight_pos N i) (sqrt_nonneg _)).ne'

lemma price_diff : DifferentiableAt ℝ (fun t => price N k b t (y t)) 0 := by
  have := Pth.sum_diff
  have := Pth.slope_diff
  unfold price
  fun_prop

lemma price_bound :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      price N k b t (y t) ≤ price N k b 0 0+C*t := by
  obtain ⟨C,hc,h⟩ := Pth.price_diff.isBigO_sub.exists_pos
  refine ⟨C,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,h.bound.filter_mono nhdsWithin_le_nhds] with t ht hv
  simp only [Real.norm_eq_abs,sub_zero,abs_of_pos (mem_Ioi.mp ht),Pth.zero] at hv
  linarith only [(abs_le.mp hv).2]

end Path

end Core

end Coin.Fixed
end PL01.Family
