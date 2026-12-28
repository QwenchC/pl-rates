import Papers.SineWeight
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Sphere
variable {x y a b : E} {d n k m : ℕ} {e t u z : ℝ}

open intervalIntegral

def beta (k n : ℕ) := ∫ t in (0:ℝ)..π, sin t^k*cos t^n

lemma beta_one (k : ℕ) : beta k 1=0 := by
  have hd (t : ℝ) : HasDerivAt (fun z => sin z^(k+1)) (((k:ℝ)+1)*(sin t^k*cos t^1)) t := by
    convert (hasDerivAt_sin t).pow (k+1) using 1
    all_goals try rfl
    simp [mul_assoc]
  have he := integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=π) (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t => ((k:ℝ)+1)*(sin t^k*cos t^1))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,← beta,sin_pi,sin_zero,sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

lemma beta_diff (k n : ℕ) (t : ℝ) :
    HasDerivAt (fun z => sin z^(k+1)*cos z^(n+1))
      (((k:ℝ)+n+2)*(sin t^k*cos t^(n+2))-((n:ℝ)+1)*(sin t^k*cos t^n)) t := by
  convert ((hasDerivAt_sin t).pow (k+1)).mul ((hasDerivAt_cos t).pow (n+1)) using 1
  all_goals try rfl
  simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linear_combination ((n:ℝ)+1)*(sin t^k*cos t^n)*(Real.sin_sq_add_cos_sq t)

lemma beta_next (k n : ℕ) :
    ((k:ℝ)+n+2)*beta k (n+2)=((n:ℝ)+1)*beta k n := by
  have hi (j : ℕ) (a : ℝ) : IntervalIntegrable (fun t => a*(sin t^k*cos t^j)) volume 0 π :=
    (by fun_prop : Continuous (fun t => a*(sin t^k*cos t^j))).intervalIntegrable _ _
  have he := integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=π) (fun t _ => beta_diff k n t)
    ((hi _ _).sub (hi _ _))
  rw [integral_sub (hi _ _) (hi _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    sin_pi,sin_zero,zero_pow (Nat.succ_ne_zero _),zero_mul,zero_mul,sub_self] at he
  exact sub_eq_zero.mp he

end Sphere

end PL01.Family.Relative.OneQuery.Haar
