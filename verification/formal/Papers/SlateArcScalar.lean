import Papers.SlatePower
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

def arcTerm (m n i : ℕ) : ℝ :=
  (-1:ℝ)^i*((m:ℝ)/n)^(2*i+1)/(↑(2*i+1:ℕ):ℝ)
def bitTerm (s m n i : ℕ) := s*m^(2*i+1)/(n^(2*i+1)*(2*i+1))
def approx (s m n : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => approx s m n i+(-1:ℤ)^i*(bitTerm s m n i:ℤ)

lemma bit_error (u v : ℕ) (hv : 0<v) : |(u:ℝ)/v-((u/v:ℕ):ℝ)|≤1 := by
  apply abs_le.mpr
  have h : (0:ℝ)<v := by exact_mod_cast hv
  have h₀ : ((u/v:ℕ):ℝ)≤(u:ℝ)/v :=
    (le_div_iff₀ h).mpr (by exact_mod_cast Nat.div_mul_le_self u v)
  have h₁ : (u:ℝ)/v≤((u/v:ℕ):ℝ)+1 :=
    (div_le_iff₀ h).mpr (by simpa only [Nat.cast_add,Nat.cast_one] using cast_upper u v hv)
  constructor <;> linarith

lemma term_error (s m i : ℕ) (hn : 0< n) :
    |(s:ℝ)*arcTerm m n i-(-1:ℝ)^i*bitTerm s m n i|≤1 := by
  have h := bit_error (s*m^(2*i+1)) (n^(2*i+1)*(2*i+1)) (by positivity)
  have he : (s:ℝ)*arcTerm m n i=(-1:ℝ)^i*
      (((s*m^(2*i+1):ℕ):ℝ)/((n^(2*i+1)*(2*i+1):ℕ):ℝ)) := by
    unfold arcTerm
    push_cast
    rw [div_pow];field_simp
  rw [he,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact h

lemma approx_error (s m k : ℕ) (hn : 0< n) :
    |(s:ℝ)*(∑ i∈range k,arcTerm m n i)-approx s m n k|≤k := by
  induction k with
  | zero => simp [approx]
  | succ k ih =>
    rw [sum_range_succ,mul_add,approx,Int.cast_add,add_sub_add_comm,Int.cast_mul,
      Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.cast_succ]
    exact (abs_add_le ..).trans (add_le_add ih (term_error _ _ _ hn))

lemma half_bound (hm : 2*m≤ n) (hn : 0< n) : ‖(m:ℝ)/n‖≤1/2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast hm
lemma arcSum (hm : 2*m≤ n) (hn : 0< n) :
    HasSum (arcTerm m n) (Real.arctan ((m:ℝ)/n)) :=
  Real.hasSum_arctan ((half_bound hm hn).trans_lt (by norm_num))

end PL01.Family.TwoQuery.Slate
