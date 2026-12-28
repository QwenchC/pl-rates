import Papers.CedarObserve
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

def Grid.upward (A : Grid) (X : Jet) : Bool :=
  X.ok && decide ((3:ℤ)*A.rest X<A.atInt X 1)
def Grid.downward (A : Grid) (X : Jet) : Bool :=
  X.ok && decide (A.atInt X 1< -(3:ℤ)*A.rest X)

namespace Patch.Tested
variable {D : Patch A} {F : System} {e : Expr} (H : D.Tested F) (h : (D.obs e).ok=true)
include H h

lemma derivAt (hs : |s|<1) :
    HasDerivAt (D.val F e) (deriv (D.cfun F e) (s:ℂ)).re s := by
  have hd := H.hol h (z:=s) (by simpa using hs)
  apply hd.hasDerivAt.real_of_complex.congr_of_eventuallyEq
  filter_upwards [((isOpen_lt continuous_abs continuous_const).mem_nhds hs :
    {v : ℝ | |v|<1}∈𝓝 s)] with x hx
  rw [H.real_obs h (le_of_lt hx),Complex.ofReal_re]
lemma slope (hs : |s|≤1/2) :
    |(A.unit:ℝ)*deriv (D.val F e) s-(A.atInt (D.obs e) 1:ℝ)|≤3*(A.rest (D.obs e):ℝ) := by
  have hv : ‖(s:ℂ)‖≤1/2 := by simpa using hs
  have hd := (Complex.abs_re_le_norm _).trans (H.derivative h hv)
  rw [(H.derivAt h (by linarith : |s|<1)).deriv]
  simpa only [Complex.sub_re,Complex.intCast_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero] using hd
omit h in
lemma up (hc : A.upward (D.obs e)=true) (hs : |s|≤1/2) : 0<deriv (D.val F e) s := by
  simp only [Grid.upward,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hb : 3*(A.rest (D.obs e):ℝ)<A.atInt (D.obs e) 1 := by exact_mod_cast hc.2
  have hl := abs_le.mp (H.slope hc.1 hs)
  exact pos_of_mul_pos_right (by linarith : 0<(A.unit:ℝ)*deriv (D.val F e) s) A.up_real.le
omit h in
lemma down (hc : A.downward (D.obs e)=true) (hs : |s|≤1/2) : deriv (D.val F e) s<0 := by
  simp only [Grid.downward,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hb : (A.atInt (D.obs e) 1:ℝ)< -3*(A.rest (D.obs e):ℝ) := by exact_mod_cast hc.2
  have hl := abs_le.mp (H.slope hc.1 hs)
  exact neg_of_mul_neg_right (by linarith : (A.unit:ℝ)*deriv (D.val F e) s<0) A.up_real.le
end Patch.Tested

end PL01.Family.TwoQuery.Slate
