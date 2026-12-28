import Papers.SlateArcScalar
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

lemma arc_tail_est (hm : 2*m≤ n) (hn : 0< n) (k : ℕ) :
    |Real.arctan ((m:ℝ)/n)-(∑ i∈range k,arcTerm m n i)|≤(1/4:ℝ)^k*2 := by
  have h := (hasSum_nat_add_iff' k).mpr (arcSum hm hn)
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).mul_left
    ((1/4:ℝ)^k)
  rw [← Real.norm_eq_abs]
  apply le_trans _ (show (1/4:ℝ)^k*(1-1/4)⁻¹≤(1/4:ℝ)^k*2 from
    mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  apply h.norm_le_of_bounded g
  intro i
  rw [arcTerm,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    norm_pow,Real.norm_natCast]
  refine (div_le_self (by positivity)
    (by exact_mod_cast Nat.le_add_left 1 (2*(i+k)))).trans ?_
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (half_bound hm hn) _)
  rw [pow_succ,pow_mul,show ((1:ℝ)/2)^2=1/4 by norm_num,pow_add,mul_comm (((1:ℝ)/4)^i)]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

def cAt (s m n : ℕ) := (approx s m n 96).toNat
lemma arc_approx (hm : 2*m≤ n) (hn : 0< n) (hs : s≤radix 192) :
    |(s:ℝ)*Real.arctan ((m:ℝ)/n)-approx s m n 96|≤98 := by
  have hl := arc_tail_est hm hn 96
  have he : (s:ℝ)≤(2:ℝ)^192 := by exact_mod_cast hs
  have ht := mul_le_mul he hl (abs_nonneg _) (by positivity)
  rw [show (2:ℝ)^192*((1/4)^96*2)=2 by norm_num,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s),
    ← abs_mul,mul_sub] at ht
  have h := approx_error s m 96 hn
  norm_num only [Nat.cast_ofNat] at h
  exact (abs_sub_le _ _ _).trans (le_trans (add_le_add ht h) (by norm_num))

lemma arc_fixed (hm : 2*m≤ n) (hn : 0< n) (hs : s≤radix 192) :
    |(s:ℝ)*Real.arctan ((m:ℝ)/n)-cAt s m n|≤98 := by
  have h := arc_approx hm hn hs
  by_cases h' : 0≤approx s m n 96
  · have he : (cAt s m n:ℝ)=(approx s m n 96:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h'
    rwa [he]
  have hh : (approx s m n 96:ℝ)≤0 := by exact_mod_cast le_of_not_ge h'
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s)
    (Real.arctan_nonneg.mpr (by positivity : (0:ℝ)≤(m:ℝ)/n))
  rw [cAt,Int.toNat_of_nonpos (le_of_not_ge h'),Nat.cast_zero,sub_zero,abs_of_nonneg hp]
  linarith [le_abs_self ((s:ℝ)*Real.arctan ((m:ℝ)/n)-approx s m n 96)]

end PL01.Family.TwoQuery.Slate
