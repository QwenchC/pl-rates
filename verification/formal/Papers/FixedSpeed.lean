import Papers.FixedEnvelope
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

variable {N : ℕ} {G H M T S : ℕ → E}

def speed (N : ℕ) := high N * rise N^N

omit [CompleteSpace E] in
lemma sub_place (A : Table) (G H : ℕ → E) (i : ℕ) :
    place A G i-place A H i = place A (fun j => G j-H j) i := by
  simp only [place,←Finset.sum_sub_distrib,smul_sub]

omit [CompleteSpace E] in
lemma norm_bump (G : ℕ → E) (k : ℕ) (h : ‖G l‖ ≤ high N) (t : ℝ) (i : ℕ) :
    ‖bump k l t G i‖ ≤ |t| *high N := by
  unfold bump
  split
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [norm_zero]
  exact mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans h)

lemma sensitivity (h : l<k) (hk : k ≤ N) (ha : |t| ≤ 1) (hc : calm F N) (hi : i ≤ N) :
    ‖gradients F (vary N k l t) i-gradients F (ideal N) i‖ ≤ |t| *speed N := by
  let A := vary N k l t
  let G := gradients F A
  let H := gradients F (ideal N)
  have hp : 0 ≤ high N := by linarith only [high_lo N]
  have hl : ‖G l‖ ≤ high N := (sizes (varied N k l ha) hc (h.le.trans hk)).2
  have hv : ‖G i-H i‖ ≤ |t| *high N*rise N^i := by
    apply chain (v:=fun j => ‖G j-H j‖) (by positivity) _ hi
    intro j hj c hc' hu
    have hs := norm_place (G:=fun j => G j-H j) (narrow N) hj hc' hu
    rw [←sub_place] at hs
    apply le_trans (neg_lip F (site F A j) (site F (ideal N) j))
    rw [played,played]
    change ‖place (vary N k l t) G j-place (ideal N) H j‖ ≤ _
    rw [variation h,add_comm,add_sub_assoc]
    exact (norm_add_le _ _).trans (add_le_add (norm_bump G k hl t j) hs)
  rw [speed,←mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (rise_lo N) hi) (by positivity))

lemma cross_change (h : l<k) (hk : k ≤ N) (ha : |t| ≤ 1) (hc : calm F N) :
    |⟪gradients F (vary N k l t) k,gradients F (vary N k l t) l⟫-
     ⟪gradients F (ideal N) k,gradients F (ideal N) l⟫| ≤ |t| *(2*speed N*high N) := by
  let G := gradients F (vary N k l t)
  let H := gradients F (ideal N)
  have hh := h.le.trans hk
  have he : ⟪G k,G l⟫-⟪H k,H l⟫=⟪G k-H k,G l⟫+⟪H k,G l-H l⟫ := by
    rw [inner_sub_left,inner_sub_right];ring
  rw [he]
  have h₁ := (abs_real_inner_le_norm (G k-H k) (G l)).trans
    (mul_le_mul (sensitivity h hk ha hc hk) (sizes (varied N k l ha) hc hh).2
      (norm_nonneg _) ((norm_nonneg _).trans (sensitivity h hk ha hc hk)))
  have h₂ := (abs_real_inner_le_norm (H k) (G l-H l)).trans
    (mul_le_mul (sizes (narrow N) hc hk).2 (sensitivity h hk ha hc hh)
      (norm_nonneg _) ((norm_nonneg _).trans (sizes (narrow N) hc hk).2))
  linarith only [abs_add_le ⟪G k-H k,G l⟫ ⟪H k,G l-H l⟫,h₁,h₂]

end Coin.Fixed
end PL01.Family
