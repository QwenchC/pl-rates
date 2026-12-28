import Family.Differential
/-! The critical stepsize increases strictly with the angle parameter. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {z v : ℝ}

lemma rho_der (κ : Param) (hz : 0 < z) : HasDerivAt (rho κ) (rho' κ z) z := by
  have hr := radius_pos κ (root κ z)
  have hb := κ.bpos
  have hd := (radius_der κ z).div ((radius_der κ _).comp z (root_der κ hz)) hr.ne'
  convert hd using 1 <;> try rfl
  rw [rho',mul_assoc,sigma,← radial_id κ (Fv_pos κ hz.le),rho,ratio]
  have hv := Fv_pos κ hz.le
  simp only [Function.comp_apply]
  field_simp

lemma Mtau_der (κ : Param) (hz : 0 < z) :
    HasDerivAt (fun y => M (tau κ y)) (M (tau κ z) *
      ((root κ z+κ.m*z)/den κ z (root κ z)*(κ.m+(-Fz κ z (root κ z)/Fv κ z (root κ z))))) z := by
  have hn := κ.npos
  have hv := Fv_pos κ hz.le
  have h := ((root_der κ hz).add ((hasDerivAt_id' z).const_mul κ.m)).div_const κ.n
  convert (Mder _).comp z h using 1 <;> try rfl
  simp only [Pi.add_apply]
  rw [← target_sq]
  unfold tau target
  field_simp
  ring

lemma critK_der (κ : Param) (hz : 0 < z) :
    HasDerivAt (critK κ) (κ.m*critical' κ z) z := by
  have hm := Mpos z
  have hv := Fv_pos κ hz.le
  have h := critical_id κ hv
  have hg : κ.m*critical' κ z = critK κ z *
      (Xcrit κ z (root κ z)*weight κ z (root κ z) +
      (root κ z+κ.m*z)/den κ z (root κ z)*(κ.m+(-Fz κ z (root κ z)/Fv κ z (root κ z)))-
      z/(1+z^2)) := by
    rw [h,critical',sigma]
    ring
  rw [hg]
  convert (((rho_der κ hz).const_mul κ.n).mul (Mtau_der κ hz)).div
    (Mder z) hm.ne' using 1 <;> try rfl
  simp only [critK,rho',sigma,Pi.mul_apply]
  field_simp

lemma convexD_der (hm : κ.m=0) (hz : 0 < z) :
    HasDerivAt (fun x => convexD κ x (root κ x)) (critical' κ z) z := by
  have ha := κ.ha
  have hv := Fv_pos κ hz.le
  have hr := root_der κ hz
  have hZ := ((hasDerivAt_id' z).pow 2).const_add 1
  have hV := (hr.pow 2).const_add 1
  have hn : 1+(root κ^2) z ≠ 0 := by simp only [Pi.pow_apply];positivity
  have h1 := (((hasDerivAt_const z (1:ℝ)).div hZ (by simp only [Pi.pow_apply];positivity)).sub
    ((hasDerivAt_const z (1:ℝ)).div hV hn)).div_const (2*κ.a)
  have h2 := ((((hasDerivAt_id' z).mul hr).sub_const 1).div hV hn)
  convert h1.add h2 using 1 <;> try rfl
  rw [critical',← critical_eq,hm,zero_mul,add_zero,one_mul,sigma,← convex_id hm hv]
  simp only [dz,dv,Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring

lemma critical_der (κ : Param) (hz : 0 < z) :
    HasDerivAt (critical κ) (critical' κ z) z := by
  unfold critical
  by_cases hm : κ.m=0
  · simp only [ite_eq_left hm]
    exact convexD_der hm hz
  simp only [ite_eq_right hm]
  simpa only [mul_div_cancel_left₀ _ hm] using ((critK_der κ hz).sub_const 1).div_const κ.m

theorem critical_mono (κ : Param) : StrictMonoOn (critical κ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (critical_cont κ) ?_
  intro z hz
  rw [interior_Ici,mem_Ioi] at hz
  rw [(critical_der κ hz).deriv]
  exact critical'_pos κ hz.le

lemma critical_lt (κ : Param) (hz : 0 ≤ z) : critical κ z < boundary κ := by
  have h : z < z+1 := by linarith
  refine (critical_mono κ hz (hz.trans h.le) h).trans_le ?_
  apply ge_of_tendsto (critical_limit κ)
  filter_upwards [eventually_ge_atTop (z+1)] with x hx
  exact (critical_mono κ).monotoneOn (hz.trans h.le) (hz.trans (h.le.trans hx)) hx

theorem solve_critical (κ : Param) {d : ℝ} (hd : critical κ 0 ≤ d)
    (hd' : d < boundary κ) : ∃! z : ℝ, 0 ≤ z ∧ critical κ z = d := by
  obtain ⟨y,hy,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((critical_limit κ).eventually_const_lt hd')).exists
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hy
    ((critical_cont κ).mono Icc_subset_Ici_self) ⟨hd,h.le⟩
  refine ⟨v,⟨hv.1,hv'⟩,?_⟩
  rintro z ⟨hz,he⟩
  exact (critical_mono κ).injOn hz hv.1 (he.trans hv'.symm)

#print axioms solve_critical
end PL01.Family
