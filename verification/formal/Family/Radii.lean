import Family.Root
/-! The radial factor and the critical-step parametrization. d denotes h-1. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family

def radius (κ : Param) (z : ℝ) := √(κ.b+z^2)
def ratio (κ : Param) (z v : ℝ) := radius κ z / radius κ v
def rho (κ : Param) (z : ℝ) := ratio κ z (root κ z)
def tau (κ : Param) (z : ℝ) := target κ z (root κ z)
def critK (κ : Param) (z : ℝ) := κ.n*rho κ z*M (tau κ z)/M z
def convexD (κ : Param) (z v : ℝ) :=
  (1/(1+z^2)-1/(1+v^2))/(2*κ.a)+(z*v-1)/(1+v^2)
def critical (κ : Param) (z : ℝ) := if κ.m=0 then convexD κ z (root κ z)
  else (critK κ z-1)/κ.m

variable {κ : Param} {z v : ℝ}

lemma root_angle (κ : Param) (hz : 0 ≤ z) :
    angle κ z (root κ z) = arctan (tau κ z) := by
  by_cases hm : κ.m=0
  · simp [angle_convex hm,tau,target,Param.n,hm]
  have h := root_eq κ hz
  rw [F,ite_eq_right hm,div_eq_zero_iff] at h
  exact sub_eq_zero.mp (h.resolve_right hm)

lemma tau_gt (κ : Param) (hz : 0 ≤ z) : z < tau κ z := by
  have h := angle_mono κ z (root_gt κ hz)
  rw [angle_start,root_angle κ hz] at h
  exact arctan_strictMono.lt_iff_lt.mp h

lemma tau_pos (κ : Param) (hz : 0 ≤ z) : 0 < tau κ z := hz.trans_lt (tau_gt κ hz)

lemma target_mul (κ : Param) (z v : ℝ) :
    κ.n*target κ z v=v+κ.m*z := mul_div_cancel₀ _ κ.npos.ne'

lemma radius_pos (κ : Param) (z : ℝ) : 0 < radius κ z :=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg (κ.bpos) (sq_nonneg z))
lemma radius_sq (κ : Param) (z : ℝ) : radius κ z ^ 2 = κ.b+z^2 :=
  sq_sqrt (add_nonneg (κ.bpos).le (sq_nonneg z))
lemma radius_der (κ : Param) (z : ℝ) :
    HasDerivAt (radius κ) (radius κ z*(z/(κ.b+z^2))) z := by
  have hr := radius_pos κ z
  have hb := κ.bpos
  have h := (((hasDerivAt_id' z).pow 2).const_add (κ.b)).sqrt (by simp only [Pi.pow_apply];positivity)
  convert h using 1 <;> try rfl
  change radius κ z*(z/(κ.b+z^2)) = (↑(2:ℕ)*z^(2-1)*1)/(2*radius κ z)
  rw [← radius_sq κ]
  norm_num
  field_simp

lemma ratio_pos (κ : Param) (z v : ℝ) : 0 < ratio κ z v :=
  div_pos (radius_pos κ _) (radius_pos κ _)
lemma ratio_lt (κ : Param) (hz : 0 ≤ z) (hv : z < v) : ratio κ z v < 1 := by
  rw [ratio,div_lt_one (radius_pos κ _)]
  apply (sq_lt_sq₀ (radius_pos κ _).le (radius_pos κ _).le).mp
  rw [radius_sq κ,radius_sq κ]
  exact add_lt_add_right ((sq_lt_sq₀ hz (hz.trans_lt hv).le).mpr hv) _

lemma ratio_sq (κ : Param) (z v : ℝ) : ratio κ z v ^ 2 = (κ.b+z^2)/(κ.b+v^2) := by
  rw [ratio,div_pow,radius_sq κ,radius_sq κ]
lemma ratio_circle (κ : Param) (z v : ℝ) :
    κ.A+κ.a*z^2 = (κ.A+κ.a*v^2)*(ratio κ z v)^2 := by
  have hb := κ.bpos
  have hf : κ.a*κ.b=κ.A := κ.brel
  rw [ratio_sq κ,← hf]
  field_simp

lemma ratio_der (κ : Param) (z v : ℝ) : HasDerivAt (ratio κ z)
    (-(ratio κ z v)*(v/(κ.b+v^2))) v := by
  have hr := radius_pos κ v
  have hb := κ.bpos
  convert (hasDerivAt_const v (radius κ z)).div (radius_der κ v) hr.ne' using 1 <;> try rfl
  unfold ratio
  field_simp
  ring

lemma rho_pos (κ : Param) (z : ℝ) : 0 < rho κ z := ratio_pos κ _ _
lemma rho_lt (κ : Param) (hz : 0 ≤ z) : rho κ z < 1 := ratio_lt κ hz (root_gt κ hz)

lemma rho_cont (κ : Param) : ContinuousOn (rho κ) (Ici 0) := by
  have hc : Continuous (radius κ) := by unfold radius;fun_prop
  exact hc.continuousOn.div (hc.comp_continuousOn (root_cont κ))
    (fun z _ => (radius_pos κ _).ne')

lemma ratio_convex (hm : κ.m=0) (z v : ℝ) :
    ratio κ z v = M z/M v := by
  simp only [ratio,radius,M,(Param.zero_m hm).1]
lemma rho_convex (hm : κ.m=0) (z : ℝ) :
    rho κ z=M z/M (root κ z) := ratio_convex hm _ _
lemma tau_convex (hm : κ.m=0) (z : ℝ) : tau κ z=root κ z := by
  simp [tau,target,Param.n,hm]

lemma tau_cont (κ : Param) : ContinuousOn (tau κ) (Ici 0) :=
  ((root_cont κ).add (continuousOn_const.mul continuousOn_id)).div_const _

lemma critK_pos (κ : Param) (z : ℝ) : 0 < critK κ z :=
  div_pos (mul_pos (mul_pos κ.npos (rho_pos κ z)) (Mpos _)) (Mpos _)

lemma critical_cont (κ : Param) : ContinuousOn (critical κ) (Ici 0) := by
  have hf := rho_cont κ
  have hg := root_cont κ
  have ht := tau_cont κ
  have hm : Continuous M := by unfold M;fun_prop
  unfold critical
  by_cases h : κ.m=0
  · simp only [ite_eq_left h,convexD]
    have := κ.ha
    fun_prop (disch:=(intros;positivity))
  simp only [ite_eq_right h,critK]
  exact (((continuousOn_const.mul hf).mul (hm.comp_continuousOn ht) |>.div
    hm.continuousOn (fun _ _ => (Mpos _).ne')).sub continuousOn_const).div_const _

lemma critical_eq (κ : Param) (z : ℝ) : 1+κ.m*critical κ z=critK κ z := by
  by_cases hm : κ.m=0
  · rw [hm,zero_mul,add_zero,critK,rho_convex hm,tau_convex hm,Param.n,hm]
    have := Mpos z
    have := Mpos (root κ z)
    field_simp
    ring
  rw [critical,ite_eq_right hm,mul_div_cancel₀ _ hm,add_sub_cancel]

lemma critical_mul (κ : Param) (z : ℝ) :
    (1+κ.m*critical κ z)*M z = κ.n*rho κ z*M (tau κ z) := by
  rw [critical_eq,critK,div_mul_cancel₀ _ (Mpos _).ne']
lemma critical_pattern (κ : Param) (hz : 0 ≤ z)
    (hd : 0 ≤ critical κ z) (hd' : critical κ z ≤ 1) :
    Nonempty (Pattern κ (critical κ z) (rho κ z)) := by
  have ha := κ.ha
  have hM := Mpos (tau κ z)
  have hm := Mpos z
  have hv := Mpos (root κ z)
  refine ⟨⟨ha,hd,hd',z,root κ z,rho κ z,rho κ z,0,hz,root_gt κ hz,rho_pos κ z,
    rho_lt κ hz,ratio_circle κ _ _,?_,rho_pos κ z,le_rfl,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [root_angle κ hz];exact arctan_lt_pi_div_two _
  · ring
  · ring
  · ring
  · rw [critical_mul,root_angle κ hz,cos_arctan]
    change κ.n*rho κ z*M (tau κ z)*(1/M (tau κ z)) = _
    field_simp
    unfold Param.n
    ring
  · rw [critical_mul,root_angle κ hz,sin_arctan]
    change κ.n*rho κ z*M (tau κ z)*(tau κ z/M (tau κ z)) = _
    field_simp
    unfold tau
    linear_combination rho κ z * target_mul κ z (root κ z)
  · intro h
    rw [critical,ite_eq_left h,rho_convex h,cos_arctan,sin_arctan,convexD]
    change -(1-(M z/M (root κ z))^2)/(2*κ.a*M z) + _ =
      -(M z/M (root κ z))*(1/M (root κ z))+z*(M z/M (root κ z))*(root κ z/M (root κ z))
    rw [← Msq z,← Msq (root κ z)]
    field_simp
    ring
  · intro h
    have hh := root_eq κ hz
    rw [F,ite_eq_left h,sub_eq_zero] at hh
    rw [rho_convex h,sin_arctan,cos_arctan,mul_div_assoc,hh]
    change _ = M z/M (root κ z)*(root κ z/M (root κ z))+z*(M z/M (root κ z))*(1/M (root κ z))
    rw [← Msq (root κ z)]
    field_simp

end PL01.Family
