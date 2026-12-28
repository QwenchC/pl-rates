import Papers.SlateAxis
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

def term (q n : ℕ) (f : ℂ) := (-f)^n/(↑(2*(n+q)+1:ℕ):ℂ)
def phi (q : ℕ) (f : ℂ) := ∑' n,term q n f
def series (f : ℂ) (q : ℕ) : ℕ → ℂ
  | 0 => 0
  | n+1 => 1/(↑(2*q+1:ℕ):ℂ)-f*series f (q+1) n

lemma term_le (q n : ℕ) (f : ℂ) : ‖term q n f‖≤‖f‖^n := by
  rw [term,norm_div,norm_pow,norm_neg,Complex.norm_natCast]
  exact div_le_self (by positivity) (by exact_mod_cast (Nat.le_add_left 1 (2*(n+q))))
lemma phi_sum (q : ℕ) (h : ‖f‖<1) : HasSum (fun n => term q n f) (phi q f) :=
  (Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) h)
    (fun n => term_le q n f)).hasSum
lemma phi_small (q : ℕ) (h : ‖f‖≤1/2) : ‖phi q f‖≤2 := by
  refine (HasSum.norm_le_of_bounded (phi_sum q (lt_of_le_of_lt h (by norm_num)))
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
    (fun n => (term_le _ _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h _))).trans ?_
  norm_num
lemma phi_step (q : ℕ) (h : ‖f‖<1) :
    phi q f=1/(↑(2*q+1:ℕ):ℂ)-f*phi (q+1) f := by
  have h1 := (hasSum_nat_add_iff' 1).mpr (phi_sum q h)
  have h2 := (phi_sum (q+1) h).mul_left (-f)
  have he : (fun i => term q (i+1) f)=(fun i => -f*term (q+1) i f) := by
    funext i
    simp only [term,show i+1+q=i+(q+1) by omega,pow_succ']
    ring
  rw [he] at h1
  have hh := h1.unique h2
  rw [sum_range_one,term,pow_zero,zero_add] at hh
  rw [neg_mul] at hh
  linear_combination hh
lemma phi_error (q n : ℕ) (h : ‖f‖≤1/2) :
    ‖phi q f-series f q n‖≤2*‖f‖^n := by
  induction n generalizing q with
  | zero => simpa [series] using phi_small q h
  | succ n ih =>
    rw [series,phi_step q (lt_of_le_of_lt h (by norm_num)),
      sub_sub_sub_cancel_left,← mul_sub,norm_mul,norm_sub_rev,pow_succ,mul_comm ‖f‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih _) (norm_nonneg _)
lemma phi_diff (q : ℕ) (h : ‖f‖<1) : DifferentiableAt ℂ (phi q) f := by
  obtain ⟨r,hr,hr'⟩ := exists_between h
  have ho : IsOpen {x : ℂ | ‖x‖<r} := isOpen_lt continuous_norm continuous_const
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F:=term q) (summable_geometric_of_lt_one ((norm_nonneg _).trans hr.le) hr')
    (fun n => by unfold term;fun_prop) ho (fun n x hx =>
      (term_le _ _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hx) _))).differentiableAt (ho.mem_nhds hr)

end PL01.Family.TwoQuery.Slate
