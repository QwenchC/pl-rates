import Papers.WillowSecond
open Finset Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

namespace Patch.Tested
variable (H : D.Tested F) (h : (D.obs e).ok=true)
include H h
lemma twice (hs : |s|<1) :
    deriv (deriv (D.val F e)) s=(deriv (deriv (D.cfun F e)) (s:ℂ)).re := by
  have hd := (complex_analytic_at (f:=D.cfun F e) (fun _ hu => H.hol h hu) (z:=s) (by simpa using hs)).deriv.differentiableAt
  have hh := hd.hasDerivAt.real_of_complex
  apply HasDerivAt.deriv
  apply hh.congr_of_eventuallyEq
  filter_upwards [((isOpen_lt continuous_abs continuous_const).mem_nhds hs :
    {v : ℝ | |v|<1}∈𝓝 s)] with x hx
  exact (H.derivAt h hx).deriv

lemma second (hd : 2≤A.d) (hs : |s|≤1/2) :
    |(A.unit:ℝ)*deriv (deriv (D.val F e)) s-2*(A.atInt (D.obs e) 2:ℝ)|≤
      25*(A.rest₂ (D.obs e):ℝ) := by
  have hv : ‖(s:ℂ)‖≤1/2 := by simpa using hs
  have ht := curvature_bound (f:=D.cfun F e) (fun _ hu => H.hol h hu) (A.unit:ℂ) (A.atInt (D.obs e) 0:ℂ)
    (A.atInt (D.obs e) 1:ℂ) (A.atInt (D.obs e) 2:ℂ) (B:=A.rest₂ (D.obs e)) (by
      intro z hz
      have hu := (H.small_correction hz).trans (by norm_num : (1:ℝ)/8≤1)
      let V := inst H.size hz hu 0 0
      exact Encloses.quadratic hd (e.link D.hints (V.input D) h).1 V.atPoint.dom) hv
  have hu := (Complex.abs_re_le_norm _).trans ht
  rw [H.twice h (by linarith)]
  simpa only [Complex.sub_re,Complex.intCast_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,Complex.intCast_im,show (2:ℂ).re=2 by norm_num,
    zero_mul,mul_zero,sub_zero] using hu
end Patch.Tested

end PL01.Family.TwoQuery.Slate
