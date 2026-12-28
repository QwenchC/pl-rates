import Papers.TaylorSign
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

def delta (x : ℝ) := sin x-x*cos x
def approx (n : ℕ) (x : ℝ) := ts n x-x*tc n x

lemma delta_der (x : ℝ) : HasDerivAt delta (x*sin x) x := by
  convert (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x)) using 1 <;> try rfl
  ring
lemma approx_der (n : ℕ) (x : ℝ) : HasDerivAt (approx (n+1)) (x*ts n x) x := by
  convert (ts_der (n+1) x).sub ((hasDerivAt_id' x).mul (tc_der n x)) using 1 <;> try rfl
  ring

lemma delta_mono (hx : 0<x) (ht : x<π) : 0<delta x := by
  have h : StrictMonoOn delta (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun u _ => (delta_der u).continuousAt.continuousWithinAt)
    intro u hu
    rw [interior_Icc] at hu
    rw [(delta_der u).deriv]
    exact mul_pos hu.1 (sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans ht))
  simpa only [delta,sin_zero,zero_mul,sub_zero] using
    h (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx

lemma delta_band (hx : 0≤x) : approx 6 x ≤ delta x ∧ delta x ≤ approx 5 x := by
  have hl := increasing (g:=fun u => delta u-approx 6 u) (g':=fun u => u*sin u-u*ts 5 u) hx
    (fun u _ => (delta_der u).fun_sub (approx_der 5 u))
    (fun _ hu => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (sin_odd (by norm_num) hu.1) hu.1))
  have hh := increasing (g:=fun u => approx 5 u-delta u) (g':=fun u => u*ts 4 u-u*sin u) hx
    (fun u _ => (approx_der 4 u).fun_sub (delta_der u))
    (fun _ hu => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (sin_even (by norm_num) hu.1) hu.1))
  rw [show delta 0=0 by simp [delta],show approx 6 0=0 by simp [approx,ts_zero],sub_self] at hl
  rw [show delta 0=0 by simp [delta],show approx 5 0=0 by simp [approx,ts_zero],sub_self] at hh
  exact ⟨sub_nonneg.mp hl,sub_nonneg.mp hh⟩

lemma sinc_incr (hx : 0<x) (hy : x≤y) :
    (ts 6 x-sin x)/x ≤ (ts 6 y-sin y)/y := by
  apply increasing (g:=fun u => (ts 6 u-sin u)/u)
    (g':=fun u => ((tc 6 u-cos u)*u-(ts 6 u-sin u)*1)/u^2) hy
  · exact fun u hu => ((ts_der _ u).fun_sub (hasDerivAt_sin u)).div
      (hasDerivAt_id' u) (hx.trans_le hu.1).ne'
  intro u hu
  apply div_nonneg _ (sq_nonneg _)
  have h1 := (delta_band (hx.le.trans hu.1)).1
  unfold delta approx at h1
  linarith only [h1]

end PL01.Family.Relative.Threshold
