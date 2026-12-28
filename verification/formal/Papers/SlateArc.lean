import Papers.SlateSeries
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

lemma phi_real (q : ℕ) (t : ℝ) : phi q (t:ℂ)=
    ((∑' n,(-t)^n/(↑(2*(n+q)+1:ℕ):ℝ):ℝ):ℂ) := by
  simp only [phi,term,Complex.ofReal_tsum,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_natCast]
lemma phi0 (q : ℕ) : phi q 0=1/(↑(2*q+1:ℕ):ℂ) := by
  rw [phi_step q (by norm_num : ‖(0:ℂ)‖<1),zero_mul,sub_zero]
lemma arc (h : ‖f‖<1) : Complex.arctan f=f*phi 0 (f^2) := by
  have hq : ‖f^2‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  have he := (phi_sum 0 hq).mul_left f
  have e : (fun n => f*term 0 n (f^2))=
      fun n => (-1:ℂ)^n*f^(2*n+1)/(↑(2*n+1:ℕ):ℂ) := by
    funext n
    rw [term,add_zero,pow_succ f (2*n),pow_mul,neg_pow]
    ring
  rw [e] at he
  exact (Complex.hasSum_arctan h).unique he
lemma arc_tail (h : ‖f‖<1) : Complex.arctan f=f-f^3*phi 1 (f^2) := by
  rw [arc h,phi_step 0 (by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) h (by decide))]
  norm_num; ring
lemma arctan_real (t : ℝ) (h : |t|<1) :
    Real.arctan t=t-t^3*(∑' n,(-(t^2))^n/(↑(2*(n+1)+1:ℕ):ℝ)) := by
  have ht : ‖(t:ℂ)‖<1 := by simpa using h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_arctan,arc_tail ht,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow,← Complex.ofReal_pow t 2,phi_real]

end PL01.Family.TwoQuery.Slate
