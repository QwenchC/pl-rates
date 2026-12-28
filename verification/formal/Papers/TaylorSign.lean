import Papers.TaylorPair
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

lemma signs (n : ℕ) (hx : 0≤x) :
    0≤(-1:ℝ)^n*(tc n x-cos x) ∧ 0≤(-1:ℝ)^n*(ts n x-sin x) := by
  induction n generalizing x with
  | zero => simpa only [tc,ts,pow_zero,one_mul,sub_nonneg] using And.intro (cos_le_one x) (sin_le hx)
  | succ n ih =>
    have hc (x : ℝ) (hx : 0≤x) : 0≤(-1:ℝ)^(n+1)*(tc (n+1) x-cos x) := by
      have hv := increasing (g:=fun u => (-1:ℝ)^(n+1)*(tc (n+1) u-cos u))
        (g':=fun u => (-1:ℝ)^(n+1)*(-ts n u- -sin u)) hx
        (fun u _ => ((tc_der n u).fun_sub (hasDerivAt_cos u)).const_mul _)
        (fun u hu => by rw [pow_succ];linarith only [(ih hu.1).2])
      simpa only [tc_zero,cos_zero,sub_self,mul_zero] using hv
    refine ⟨hc x hx,?_⟩
    have hv := increasing (g:=fun u => (-1:ℝ)^(n+1)*(ts (n+1) u-sin u))
      (g':=fun u => (-1:ℝ)^(n+1)*(tc (n+1) u-cos u)) hx
      (fun u _ => ((ts_der _ u).fun_sub (hasDerivAt_sin u)).const_mul _) (fun u hu => hc u hu.1)
    simpa only [ts_zero,sin_zero,sub_self,mul_zero] using hv

lemma cos_even {n : ℕ} (hn : (-1:ℝ)^n=1) (hx : 0≤x) : cos x≤tc n x := by
  simpa only [hn,one_mul,sub_nonneg] using (signs n hx).1
lemma cos_odd {n : ℕ} (hn : (-1:ℝ)^n= -1) (hx : 0≤x) : tc n x≤cos x := by
  simpa only [hn,neg_one_mul,neg_sub,sub_nonneg] using (signs n hx).1
lemma sin_even {n : ℕ} (hn : (-1:ℝ)^n=1) (hx : 0≤x) : sin x≤ts n x := by
  simpa only [hn,one_mul,sub_nonneg] using (signs n hx).2
lemma sin_odd {n : ℕ} (hn : (-1:ℝ)^n= -1) (hx : 0≤x) : ts n x ≤ sin x := by
  simpa only [hn,neg_one_mul,neg_sub,sub_nonneg] using (signs n hx).2

end PL01.Family.Relative.Threshold
