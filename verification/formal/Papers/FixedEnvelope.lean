import Papers.FixedSize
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

lemma chain {v : ℕ → ℝ} (ha : 0 ≤ a)
    (h : ∀ i ≤ N, ∀ c : ℝ, 0 ≤ c → (∀ j < i, v j ≤ c) → v i ≤ a+(N:ℝ)*width N*c)
    (hi : i ≤ N) : v i ≤ a*rise N^i := by
  have hs := rise_lo N
  have hn := width_pos N
  have h0 : 0 < rise N := by linarith only [hs]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simpa using h 0 hi 0 le_rfl (by simp)
    | succ i =>
      have he := h (i+1) hi (a*rise N^i) (by positivity) (fun j hj =>
        (ih j hj (by omega)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs
          (Nat.le_of_lt_succ hj)) ha))
      rw [pow_succ]
      have ht : a ≤ a*rise N^i := le_mul_of_one_le_right ha (one_le_pow₀ hs)
      unfold rise at he ht ⊢
      linarith only [he,ht]

omit [CompleteSpace E] in
lemma norm_place {A : Table} (h : Narrow N A) (hi : i ≤ N) (hc : 0 ≤ c)
    (hu : ∀ j < i, ‖G j‖ ≤ c) : ‖place A G i‖ ≤ (N:ℝ)*width N*c := by
  unfold place
  apply le_trans (norm_sum_le _ _)
  have hv : ∀ j ∈ Finset.range i, ‖A i j • G j‖ ≤ width N*c := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h i hi j hj') (hu j hj') (norm_nonneg _) (width_pos N).le
  refine (Finset.sum_le_sum hv).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (mul_nonneg (width_pos N).le hc)

def calm (F : Smooth E) (N : ℕ) := ‖negGrad F 0‖ ≤ 2*weight N

lemma sizes {A : Table} (h : Narrow N A) (hm : calm F N) (hi : i ≤ N) :
    ‖site F A i‖ ≤ high N ∧ ‖gradients F A i‖ ≤ high N := by
  let v := fun j => max ‖site F A j‖ ‖gradients F A j‖
  have hh := width_pos N
  have hv : v i ≤ 2*width N*rise N^i := by
    apply chain (by positivity) _ hi
    intro j hj c hc hu
    have hs := norm_place (G:=gradients F A) h hj hc (fun l hl =>
      (le_max_right _ _).trans (hu l hl))
    rw [←played] at hs
    have hg := norm_sub_le_norm_sub_add_norm_sub (negGrad F (site F A j)) (negGrad F 0) 0
    have ha := neg_lip F (site F A j) 0
    rw [sub_zero] at ha
    rw [sub_zero,sub_zero] at hg
    unfold v gradients
    unfold calm at hm
    exact max_le (by linarith only [hh,hs]) (by linarith only [ha,hg,hs,hm,weight_width N])
  exact max_le_iff.mp (hv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (rise_lo N) hi) (by positivity)))

end Coin.Fixed
end PL01.Family
