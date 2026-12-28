import Papers.ApproachOne
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral

open ScalePath
variable {p ℓ : ℝ}

variable {ts : ℕ → Sample e} (hs : Tendsto (fun n => 1-(ts n).p) atTop (𝓝 0))
include hs

lemma ref_zero : Tendsto (fun n => (ts n).O.ref) atTop (𝓝 0) := by
  have hv : Tendsto (fun n => (ts n).O.C.z) atTop (𝓝 0) := by
    have h := hs.div_const (sin (arccos e))
    rw [zero_div] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => (ts n).offset_small.1) (fun n => (ts n).offset_small.2)
  simpa only [Orbit.ref,arctan_zero,Function.comp_def] using (continuous_arctan.tendsto 0).comp hv

lemma mom_lim (s : ℝ → ℝ) (hc : Continuous s) (hz : s 0=0) (j : Sample e → ℝ)
    (herr : ∀ T : Sample e,
      |j T-(s (arccos e-T.O.ref)-s T.O.ref)| ≤ 8*lam T.κ') :
    Tendsto (fun n => j (ts n)) atTop (𝓝 (s (arccos e))) := by
  have hx := ref_zero hs
  have hy : Tendsto (fun n => arccos e-(ts n).O.ref) atTop (𝓝 (arccos e)) := by
    simpa using hx.const_sub (arccos e)
  have he := ((hc.tendsto _).comp hy).sub ((hc.tendsto _).comp hx)
  rw [hz,sub_zero] at he
  have h1 := he.sub (hs.const_mul 8)
  have h2 := he.add (hs.const_mul 8)
  rw [mul_zero,sub_zero] at h1
  rw [mul_zero,add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
  all_goals
    intro n
    have hh := abs_le.mp ((herr (ts n)).trans (mul_le_mul_of_nonneg_left
      (ts n).lam_bound.2 (by norm_num)))
    simp only [Function.comp_apply]
    linarith only [hh.1,hh.2]

lemma axial_lim : Tendsto (fun n => (ts n).O.axial) atTop (𝓝 (ns (arccos e))) := by
  apply mom_lim hs ns (by unfold ns;fun_prop) (by simp [ns]) (fun T => T.O.axial)
  intro T
  have h := T.arc.num_error
  unfold Orbit.axial Orbit.outAng
  rw [T.angle]
  exact h
lemma normal_lim : Tendsto (fun n => (ts n).O.normalizer) atTop (𝓝 (ds (arccos e))) := by
  apply mom_lim hs ds (by unfold ds;fun_prop) (by simp [ds]) (fun T => T.O.normalizer)
  intro T
  have h := T.arc.den_error
  unfold Orbit.normalizer Orbit.outAng
  rw [T.angle]
  exact h
lemma c_lim : Tendsto (fun n => (ts n).O.c) atTop (𝓝 (C (arccos e))) := by
  have hn : 0<ds (arccos e) := div_pos (sq_pos_of_pos (ts 0).arc.H.s) two_pos
  have hc : ns (arccos e)/ds (arccos e)=C (arccos e) := by
    rw [ns,ds,C,mul_comm (cos _),div_div_div_cancel_right₀ two_ne_zero]
  rw [← hc]
  exact ((axial_lim hs).div (normal_lim hs) hn.ne').congr
    (fun n => ((ts n).O.ratio_D (ts n).pos).symm)

end PL01.Family.Relative.Threshold
