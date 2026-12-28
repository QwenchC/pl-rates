import Papers.GroveDisk
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
open Filter Metric Complex
open scoped Topology
variable {M : ℂ → ℂ} {u : ℝ → ℝ}
namespace Disk
variable (H : Disk A z X M u)
include H

lemma slope (hk : weight2 A< size A) :
    deriv (difference A z X M) 0=
      A.unit*deriv M 0-dropVal A (2*A.d) (coeffInt X) z 0 := by
  have h := ((H.analytic 0 (by simp)).hasDerivAt.const_mul (A.unit:ℂ)).sub
    (value_deriv H.room hk (coeffInt X) z)
  exact h.deriv
lemma taylor (hk : weight2 A< size A) (t : ℂ) (ht : ‖t‖≤1) :
    ‖(A.unit:ℂ)*(M t-M 0-t*deriv M 0)-t^2*dropVal A (weight2 A) (coeffInt X) z t‖≤
      3*X.err*‖t‖^2 := by
  have h := second_order H.delta H.enclose ht
  rw [H.slope hk,difference,difference,value_decomp H.room hk _ _ t] at h
  convert h using 2
  ring

theorem convex_bound (h : upward A X=true) {t : ℝ} (ht : |t|≤1) :
    0≤u t-u 0-t*deriv u 0 := by
  have hn : ‖(t:ℂ)‖≤1 := by simpa using ht
  have hg := h
  simp only [upward,Bool.and_eq_true,decide_eq_true_eq] at hg
  have hs := (Complex.abs_re_le_norm _).trans (H.taylor hg.2.1 t hn)
  have hb := H.field.positive (show Context A z (t:ℂ) from ⟨H.room,H.hz,hn⟩) h
  rw [H.onReal _ ht,show M 0=(u 0:ℂ) by simpa using H.onReal 0 (by simp),
    ← Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
  simp only [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hs
  rw [H.at_zero.deriv]
  apply nonneg_of_mul_nonneg_right _ A.up_real
  nlinarith only [mul_le_mul_of_nonneg_right hb.le (sq_nonneg t), (abs_le.mp hs).1]

lemma minimum (h : upward A X=true) (hd : HasDerivAt u 0 0) {t : ℝ} (ht : |t|≤1) :
    u 0≤u t := by
  have he := H.convex_bound h ht
  rwa [hd.deriv,mul_zero,sub_zero,sub_nonneg] at he
end Disk

end PL01.Family.TwoQuery.Slate.Plane
